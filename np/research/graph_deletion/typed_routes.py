"""Type-check GD02 compositions whose other primitives already have Lean models."""

from np.formal.generate_cover_routes import NODES, PRIMITIVES
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.routing import approved_fallback


TARGETS = {
    "feedback-vertex-set": ("DeletionSatSource.fanProblem .forest", "DeletionSatSource.fanReduction .forest"),
    "odd-cycle-transversal": ("DeletionSatSource.fanProblem .oddCycle", "DeletionSatSource.fanReduction .oddCycle"),
    "directed-feedback-arc-set": ("DeletionSatSource.portProblem", "DeletionSatSource.portReduction"),
}
NAMESPACE = "RegisteredDeletionRoutes"


def compile_routes(registry, catalogue):
    adapters = {
        "GD02-" + target: ("3sat", target, "threecnf_to_deletion", {"target_id": target}, proof)
        for target, (_, proof) in TARGETS.items()
    }
    nodes = NODES | {target: f"({problem})" for target, (problem, _) in TARGETS.items()}
    primitives = PRIMITIVES | adapters
    validate_primitives(registry, primitives)
    lines = [
        "import DeletionSatSource",
        "import NPFormal.ExactCover.RegisteredExactCoverRoutes",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        f"namespace NPFormal.{NAMESPACE}",
        "open ReductionRoute NumericRoutes TypedGraphRoutes",
        "",
    ]
    proved = []
    declarations = []
    for route in catalogue["routes"]:
        steps = set(route["steps"])
        if not steps.intersection(adapters) or not steps <= primitives.keys():
            continue
        assert approved_fallback(route, registry), route["id"]
        name, code = exact_declaration(route, nodes, primitives)
        declarations.extend(f"NPFormal.{NAMESPACE}.{name}{suffix}" for suffix in ("", "_factor", "_witnesses"))
        lines.extend(code)
        proved.append(route["id"])
    assert proved and len(set(declarations)) == len(declarations)
    lines.extend([f"end NPFormal.{NAMESPACE}", ""])
    return "\n".join(lines), declarations, proved
