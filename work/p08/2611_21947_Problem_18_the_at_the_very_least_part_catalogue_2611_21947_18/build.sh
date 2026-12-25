cd "$(dirname "$0")"
{ echo "import Mathlib"; echo; echo "namespace Swarm"; echo; cat head.lean; sed '1,/^namespace Swarm/d;/^end Swarm/,$d' core.lean; cat geo.lean; } > draft.lean
