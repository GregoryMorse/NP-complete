"""Replay registered graph-to-CNF compilers against both ordinary witness maps."""

from np.formal.check_csp_routes import check_profiles
from np.registry import build_reduction, registry


ONE_HOT_FORBIDDEN = (
    ("sat", "direct", "forbidden", "GraphMapOneHotReduction.reduction", "GraphMapOneHotCosts.parameters"),
    ("sat", "compact", "forbidden", "GraphMapCompactCNF.compactSAT", "GraphMapCompactCNF.parameters"),
    ("3sat", "compact", "forbidden", "GraphMapCompactCNF.compactThree", "GraphMapCompactCNF.parameters"),
)

BINARY = tuple(
    (target, "binary", relation, reduction, "BinaryPlanSizes.parameters")
    for relation in ("forbidden", "supports")
    for target, reduction in (("sat", "BinaryPlanCompiler.reduction"), ("3sat", "BinaryPlanCompiler.three"))
)

ONE_HOT_SUPPORTS = tuple(
    (target, domain, "supports", reduction, "GraphMapOneHotSupportSizes.parameters")
    for target, domain, reduction in (
        ("sat", "direct", "GraphMapOneHotSupports.reduction"),
        ("sat", "compact", "GraphMapOneHotSupports.reduction"),
        ("3sat", "compact", "GraphMapOneHotSupportSizes.three"),
    )
)

VARIANTS = ONE_HOT_FORBIDDEN + BINARY + ONE_HOT_SUPPORTS

FORBIDDEN_CASES = (
    (False, 2, 1, 4, 25), (True, 2, 1, 4, 3), (True, 2, 3, 4, 9),
    (False, 1, 0, 4, 0), (False, 1, 0, 5, 0),
)

BINARY_CASES = (
    (True, 2, 1, 3, 1), (True, 2, 1, 4, 241), (False, 2, 1, 4, 18),
    (True, 2, 3, 4, 9), (False, 1, 0, 5, 0), (True, 2, 1, 5, 4),
    (True, 2, 1, 9, 1), (True, 2, 1, 17, 1),
)

SUPPORT_CASES = BINARY_CASES + ((True, 2, 1, 6, 127),)

REPLAYS = (
    ("GraphMapOneHotFixtures.lean", "graph_map_cnf_cross_language", ONE_HOT_FORBIDDEN, FORBIDDEN_CASES),
    ("BinaryGraphFixtures.lean", "graph_map_binary_cnf_cross_language", BINARY, BINARY_CASES),
    ("OneHotSupportFixtures.lean", "graph_map_support_cnf_cross_language", ONE_HOT_SUPPORTS, SUPPORT_CASES),
)


def check_adapters(modes, audited):
    entries = {entry["id"]: entry for entry in registry()["implementations"]}
    verified = {}
    for mode in modes:
        for target, domain, relation, reduction, sizes in VARIANTS:
            identifier = f"GM07-{mode}-{target}-{domain}-{relation}"
            row = entries[identifier]
            reduction, sizes = f"NPFormal.{reduction}", f"NPFormal.{sizes}"
            assert reduction in audited and sizes in audited
            assert (row["source"], row["target"], row["counting"], row["function"]) == (
                mode, target, "bijective", "graph_map_to_cnf")
            assert row["options"] == dict(width_three=target == "3sat", domain_encoding=domain,
                                          relation_encoding=relation)
            verified[identifier] = dict(witnesses=reduction, sizes=sizes)
    assert set(verified) == {identifier for identifier in entries if identifier.startswith("GM07-")}
    return verified


def check(output, modes, boundaries, graph, variants, extra):
    def cases(mode):
        yield from boundaries(mode)
        for args in extra:
            yield graph(mode, *args)

    adapters = []
    for source in modes:
        for target, domain, relation, _, _ in variants:
            identifier = f"GM07-{source}-{target}-{domain}-{relation}"
            adapters.append(dict(id=identifier, source=source, steps=[identifier]))
    stats = check_profiles(output, adapters, cases, build=build_reduction)
    stats["primitives"] = stats.pop("routes")
    return stats
