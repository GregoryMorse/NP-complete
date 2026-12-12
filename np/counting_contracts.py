"""Whitelisted source-computable uniform fibers; no sample-count inference."""

from math import factorial, prod


def factor_contract(entry):
    if entry.get("counting") == "bijective":
        return dict(kind="constant", value=1)
    if entry.get("counting") != "constant_factor":
        return None
    if (entry.get("function") == "cycle_to_cnf"
            and entry.get("count_factor_kind") == "hamiltonian_orbit"
            and entry.get("source") in ("directed-hamiltonian-cycle", "undirected-hamiltonian-cycle")
            and entry.get("target") in ("sat", "3sat")
            and "count_factor" not in entry):
        options = entry.get("options", {})
        rooted = options.get("root", True)
        directed = entry["source"] == "directed-hamiltonian-cycle"
        orientation = options.get("canonical_orientation", True)
        formula = ("1 if n_v<2 else n_v" if directed else
                   "1 if n_v<3 else 2" if rooted else "1 if n_v<3 else 2*n_v")
        if (type(rooted) is bool and type(orientation) is bool
                and not (rooted and (directed or orientation))
                and not (not directed and orientation)
                and entry.get("count_factor_formula") == formula):
            return dict(kind="hamiltonian_orbit", directed=directed, rooted=rooted)
        return None
    if (
        entry.get("function") == "csp_to_compact_map"
        and entry.get("count_factor_kind") == "factorial_clique_order"
        and entry.get("count_factor_formula") == "factorial(k_clique)"
        and entry.get("source") in ("finite-csp", "binary-csp")
        and entry.get("target")
        in (
            "graph-homomorphism",
            "subgraph-isomorphism",
            "induced-subgraph-isomorphism",
        )
        and "count_factor" not in entry
    ):
        return dict(kind="factorial_clique_order", expression="factorial(k_clique)")
    if (
        entry.get("function") == "threecnf_to_deletion"
        and entry.get("source") == "3sat"
        and entry.get("target") == "directed-feedback-arc-set"
        and entry.get("options") == dict(target_id="directed-feedback-arc-set", arc_division=True)
        and entry.get("options", {}).get("arc_division") is True
        and entry.get("count_factor_kind") == "arc_deletion_unused_variables"
        and entry.get("count_factor_formula") == "1 if z>0 else 2**A"
        and "count_factor" not in entry
    ):
        return dict(kind="arc_deletion_unused_variables")
    if "count_factor_kind" in entry:
        return None
    value = entry.get("count_factor")
    return (
        dict(kind="constant", value=value) if type(value) is int and value > 0 else None
    )


def evaluate_contract(contract, parameters):
    if contract is None:
        raise ValueError("no certified uniform fiber contract")
    if contract.get("kind") == "constant" and set(contract) == {"kind", "value"}:
        value = contract["value"]
        if type(value) is int and value > 0:
            return value
    if contract == dict(
        kind="factorial_clique_order", expression="factorial(k_clique)"
    ):
        k = parameters.get("k_clique")
        if type(k) is int and k >= 0:
            return factorial(k)
    if contract == dict(kind="arc_deletion_unused_variables"):
        unused, empty = parameters.get("A"), parameters.get("z")
        if type(unused) is int and unused >= 0 and type(empty) is int and empty in (0, 1):
            return 1 if empty else 1 << unused
    if (contract.get("kind") == "hamiltonian_orbit"
            and set(contract) == {"kind", "directed", "rooted"}
            and type(contract["directed"]) is bool and type(contract["rooted"]) is bool):
        n = parameters.get("n_v")
        if (type(n) is int and n >= 0
                and parameters.get("directed") is contract["directed"]):
            if n < (2 if contract["directed"] else 3):
                return 1
            return (1 if contract["rooted"] else n) * (1 if contract["directed"] else 2)
    raise ValueError("invalid uniform fiber program or source parameters")


def registry_factor(entry, source):
    contract = factor_contract(entry)
    parameters = source.parameters
    if contract is not None and contract["kind"] == "hamiltonian_orbit":
        from .graphs import Graph
        if not isinstance(source, Graph):
            raise ValueError("Hamiltonian orbit fiber requires a graph source")
    if contract is not None and contract["kind"] == "factorial_clique_order":
        from .families.csp import FiniteCSP

        if not isinstance(source, FiniteCSP):
            raise ValueError("clique fiber requires a finite CSP source")
        false = any(not d for d in source.domains) or any(
            not rows for _, rows in source.tables
        )
        active = sum(
            len(rows) != prod(len(source.domains[v]) for v in scope)
            for scope, rows in source.tables
        )
        parameters = {"k_clique": 1 if false else len(source.domains) + active}
    if contract is not None and contract["kind"] == "arc_deletion_unused_variables":
        from .encodings.deletion_sizes import incoming_statistics
        from .model import CNF

        if not isinstance(source, CNF) or not source.is_3cnf:
            raise ValueError("arc deletion fiber requires a width-three CNF source")
        parameters = incoming_statistics(source)
    return evaluate_contract(contract, parameters)


def factor_program(entries):
    return [dict(variant=e["id"], contract=factor_contract(e)) for e in entries]


def factor_fields(entries):
    program = factor_program(entries)
    if any(row["contract"] is None for row in program):
        raise ValueError("unproved stage factor")
    if all(row["contract"]["kind"] == "constant" for row in program):
        return dict(count_factor=prod(row["contract"]["value"] for row in program))
    return dict(count_factor_program=program)


def validate_factor_fields(record, entries):
    expected = factor_fields(entries)
    return (
        (
            record.get("count_factor_program") == expected["count_factor_program"]
            and "count_factor" not in record
        )
        if "count_factor_program" in expected
        else (
            record.get("count_factor") == expected["count_factor"]
            and "count_factor_program" not in record
        )
    )


def evaluated_route_factor(record, snapshots):
    if "count_factor_program" not in record:
        value = record.get("count_factor")
        if type(value) is not int or value < 1:
            raise ValueError("invalid static route fiber")
        return value
    program = record["count_factor_program"]
    if len(program) != len(snapshots):
        raise ValueError("factor program/stage mismatch")
    result = 1
    for row, stage in zip(program, snapshots):
        if row["variant"] != stage["variant"]:
            raise ValueError("factor stage identity mismatch")
        parameters = stage["source_parameters"]
        if (
            row["contract"] is not None
            and row["contract"]["kind"] == "factorial_clique_order"
        ):
            parameters = {"k_clique": stage["target_parameters"]["n_G"]}
        elif row["contract"] == dict(kind="arc_deletion_unused_variables"):
            parameters = stage["source_shape_statistics"]
        result *= evaluate_contract(row["contract"], parameters)
    return result
