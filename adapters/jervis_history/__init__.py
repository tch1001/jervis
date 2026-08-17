"""Normalize local coding-agent histories for Jervis consumers.

The adapters are deliberately Python-standard-library-only.  They can run beside the
small daemon on machines where no Python package manager or agent SDK is installed.
"""

from .discovery import discover_sessions, read_session
from .model import Message, Session

__all__ = ["Message", "Session", "discover_sessions", "read_session"]
