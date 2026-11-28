"""Require nonvacuous parsimony evidence and strict count-changing controls."""

from np.lab import oracle_models, models, count
from np.registry import registry, build_reduction
from np.verify import audit_witnesses
from .fixtures import cases


def audit_registered_examples(data=None):
    data = registry() if data is None else data
    fixtures = cases()
    records = []
    for entry in data["implementations"]:
        identifier = entry["id"]
        case = fixtures[entry["positive_fixture"]]
        if case.problem != entry["source"] or case.expected_count < 1:
            raise AssertionError(
                ("positive fixture must have source witnesses", identifier)
            )
        source = list(oracle_models(case.instance))
        if (
            len(source) != case.expected_count
            or count(case.instance) != case.expected_count
        ):
            raise AssertionError(("fixture count mismatch", case.id))
        reduction = build_reduction(identifier, case.instance)
        result = audit_witnesses(reduction, source, models(reduction.target))
        row = dict(
            variant=identifier, positive_fixture=case.id, positive=result.to_dict()
        )
        if entry["counting"] != "bijective":
            strict = fixtures[entry["strict_fixture"]]
            if strict.problem != entry["source"] or strict.expected_count < 1:
                raise AssertionError(("strict fixture must be satisfiable", identifier))
            witness_source = list(oracle_models(strict.instance))
            if len(witness_source) != strict.expected_count:
                raise AssertionError(("strict fixture count", identifier))
            changed = build_reduction(identifier, strict.instance)
            control = audit_witnesses(changed, witness_source, models(changed.target))
            if control.target_count <= control.source_count:
                raise AssertionError(
                    (
                        "nonparsimonious algorithm needs strict count increase",
                        identifier,
                        control,
                    )
                )
            exact = build_reduction(entry["exact_comparison"], strict.instance)
            reference = audit_witnesses(exact, witness_source, models(exact.target))
            if (
                exact.counting != "bijective"
                or reference.source_count != reference.target_count
            ):
                raise AssertionError(
                    ("exact comparison must preserve the same source count", identifier)
                )
            row.update(
                strict_fixture=strict.id,
                strict=control.to_dict(),
                exact_comparison=entry["exact_comparison"],
                exact=reference.to_dict(),
                target_relation_changed=exact.target_id != changed.target_id,
            )
        records.append(row)
    return dict(
        schema_version=1,
        successful=True,
        primitive_variants=len(records),
        positive_cases=len(records),
        strict_count_increase_cases=sum("strict" in r for r in records),
        records=records,
        scope="Complete finite native target enumeration and independent source oracles on named fixtures; not an unrestricted proof.",
    )
