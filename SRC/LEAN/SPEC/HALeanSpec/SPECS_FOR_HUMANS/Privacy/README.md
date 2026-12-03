# Privacy

HALean keeps information where it belongs.

## Proved here (PRIMARY specs)

Nothing yet.

## Not proved (open obligations)

- **Nothing is proved about privacy.** The engine (`Engine.step`) is a pure function and does no input or output by construction, but the executables' main loops and the Python bridge are not verified. The bridge receives every state change from Home Assistant over its WebSocket API (with the user's access token) and sends back service calls and events; it logs to standard output. A spec that no data goes anywhere except to the configured Home Assistant would have to cover the bridge, which is Python.
