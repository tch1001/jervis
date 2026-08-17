//! `jervisd`: the headless coordination and reachability process run on every device.
//!
//! Boot order keeps the security boundary closed: private paths and identity, peer trust,
//! encrypted transport, router, then the local socket. No interface or model runtime is
//! required, which keeps the same binary useful on servers and embedded Linux.

use anyhow::Result;
use clap::Parser;
use jervis_proto::new_id;
use jervisd::agents::AgentRegistry;
use jervisd::audit::AuditLog;
use jervisd::bus;
use jervisd::config::{Config, Paths};
use jervisd::idempotency::IdempotencyLedger;
use jervisd::identity;
use jervisd::mesh;
use jervisd::notifications::NotificationHub;
use jervisd::peers::PeerBook;
use jervisd::registry::Registry;
use jervisd::router::{Router, RouterParts};
use jervisd::sessions::SessionManager;
use jervisd::store::Store;
use tracing_subscriber::layer::SubscriberExt;
use tracing_subscriber::util::SubscriberInitExt;

#[derive(Debug, Parser)]
#[command(name = "jervisd", version, about = "Jervis device and agent daemon")]
struct Cli {
    /// Override the human-readable device name for this run.
    #[arg(long)]
    name: Option<String>,

    /// Print this device's stable public id and exit.
    #[arg(long)]
    print_id: bool,

    /// Run only the local bus, without binding an iroh endpoint.
    #[arg(long)]
    no_mesh: bool,
}

#[tokio::main]
async fn main() -> Result<()> {
    let cli = Cli::parse();
    let paths = Paths::new();
    paths.ensure()?;

    tracing_subscriber::registry()
        .with(
            tracing_subscriber::EnvFilter::try_from_env("JERVIS_LOG")
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("info")),
        )
        .with(tracing_subscriber::fmt::layer().with_writer(std::io::stderr))
        .init();

    let secret_key = identity::load_or_create(&paths.identity())?;
    let node_id = secret_key.public().to_string();
    if cli.print_id {
        println!("{node_id}");
        return Ok(());
    }

    let mut config = Config::load_or_create(&paths.config())?;
    if let Some(name) = cli.name {
        config.name = name;
    }
    if cli.no_mesh {
        config.mesh = false;
    }

    let peers = PeerBook::load(&paths.peers())?;
    let mut mesh = mesh::build(&config, secret_key, peers.clone()).await?;
    let store = Store::open(&paths.store_dir())?;
    let registry = Registry::new();
    let router = Router::new(RouterParts {
        node_id: node_id.clone(),
        node_name: config.name.clone(),
        store: store.clone(),
        peers: peers.clone(),
        mesh: mesh.mesh.clone(),
        registry,
        sessions: SessionManager::new(config.commands.clone()),
        notifications: NotificationHub::new(),
        audit: AuditLog::open(&paths.audit_log())?,
        idempotency: IdempotencyLedger::open(&paths.idempotency_ledger())?,
        timeout: config.call_timeout(),
        agents: AgentRegistry::new(config.agent_ttl()),
    });
    store.upsert_device(
        router.device(),
        format!("daemon-start:{node_id}:{}", new_id()),
    )?;
    mesh.serve(router.clone(), peers);

    let socket = paths.socket();
    tracing::info!(
        node = %node_id,
        name = %config.name,
        socket = %socket.display(),
        mesh = config.mesh,
        "jervis daemon ready"
    );
    let result = tokio::select! {
        result = bus::serve(&socket, router) => result,
        _ = tokio::signal::ctrl_c() => {
            tracing::info!("shutting down");
            Ok(())
        }
    };

    mesh.shutdown().await;
    if socket.exists() {
        let _ = std::fs::remove_file(&socket);
    }
    result
}
