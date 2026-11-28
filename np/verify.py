"""Finite witness-fiber audits; counts alone would not validate a decoder."""

from collections import Counter
from dataclasses import asdict, dataclass

from .oracles import brute_models
from .reductions import Reduction


@dataclass(frozen=True)
class Audit:
    reduction_id: str
    source_count: int
    target_count: int
    minimum_fiber: int
    maximum_fiber: int

    def to_dict(self) -> dict:
        return asdict(self)


def audit(reduction: Reduction, *, max_variables: int = 18) -> Audit:
    """Exhaust every source and target assignment, within an explicit cap."""
    if max(reduction.source.nvars, reduction.target.nvars) > max_variables:
        raise ValueError("truth-table audit exceeds its declared variable cap")
    return audit_witnesses(reduction, brute_models(reduction.source), brute_models(reduction.target))


def audit_witnesses(reduction: Reduction, source_witnesses, target_witnesses) -> Audit:
    """Audit complete finite enumerations supplied by independent domain solvers."""
    def require(condition: bool, message: str) -> None:
        # Keep verification active even when the interpreter is run with -O.
        if not condition:
            raise AssertionError(message)

    require(reduction.target.size == reduction.predicted_size, "exact size map failed")
    from .formulas import entry_for_reduction, evaluate_formula, formula_spec, predict_parameters
    entry = entry_for_reduction(reduction)
    if entry is not None:
        require(reduction.target.parameters == predict_parameters(entry,reduction.source),
                "independent parameter predictor failed")
        require(reduction.target.parameters == evaluate_formula(formula_spec(entry),entry,reduction.source),
                "recorded symbolic parameter formula failed")
    original_list, target_list = list(source_witnesses), list(target_witnesses)
    originals, targets = set(original_list), set(target_list)
    require(len(original_list) == len(originals), "source enumerator produced duplicates")
    require(len(target_list) == len(targets), "target enumerator produced duplicates")
    require(all(reduction.source.accepts(w) for w in originals), "invalid source witness")
    require(all(reduction.target.accepts(w) for w in targets), "invalid target witness")
    fibers = Counter(reduction.decode(witness) for witness in targets)
    require(set(fibers) == originals, "decoder must be valid and surjective")
    require(bool(originals) == bool(targets), "decision equivalence failed")
    if reduction.counting in ('bijective','constant_factor'):
        from .reductions import count_factor,recover_count
        factor=count_factor(reduction)
        require(all(count == factor for count in fibers.values()), "incorrect uniform extension factor")
        require(recover_count(reduction,len(targets))==len(originals),'count recovery failed')
        require(reduction.encode is not None, "bijection requires an encoder")
        for source in originals:
            target = reduction.encode(source)
            require(target in targets, "encoder produced an invalid target")
            require(reduction.decode(target) == source, "decode(encode(source)) failed")
        if reduction.counting=='bijective':
            for target in targets:
                require(reduction.encode(reduction.decode(target)) == target, "encode(decode(target)) failed")
    if reduction.encode_tagged is not None or reduction.decode_tagged is not None:
        from .reductions import count_factor, encode_with_tag, decode_with_tag
        require(reduction.counting in ('bijective', 'constant_factor'), 'tagged codec needs a count contract')
        require(reduction.encode_tagged is not None and reduction.decode_tagged is not None,
                'tagged codec must supply both directions')
        for source in originals:
            for tag in range(count_factor(reduction)):
                target = encode_with_tag(reduction, source, tag)
                require(target in targets, 'tagged encoder escaped the target inventory')
                require(decode_with_tag(reduction, target) == (source, tag),
                        'tagged source/product inverse failed')
        for target in targets:
            source, tag = decode_with_tag(reduction, target)
            require(reduction.decode(target) == source, 'ordinary and tagged decoders disagree')
            require(encode_with_tag(reduction, source, tag) == target,
                    'tagged target inverse failed')
    return Audit(reduction.id, len(originals), len(targets),
                 min(fibers.values(), default=0), max(fibers.values(), default=0))
