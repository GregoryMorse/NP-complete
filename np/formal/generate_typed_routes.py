"""Shared generator for registry-matched exact route proofs."""

from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.routing import approved_fallback


def compile_exact(data, routes, nodes, primitives, *, namespace, location, imports, views, setup=(), fixture_imports=()):
    validate_primitives(data, primitives)
    module = [*('import ' + name for name in imports), 'set_option autoImplicit false',
              'set_option warningAsError true', '', f'namespace NPFormal.{namespace}',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    calls, names, identifiers = [], [], []
    for row in routes:
        assert approved_fallback(row, data), row['id']
        name, lines = exact_declaration(row, nodes, primitives)
        assert name not in names
        names.append(name)
        identifiers.append(row['id'])
        module.extend(lines)
        source = views(row['source'], source=True)
        target = views(row['target'], source=False)
        calls.append(f'  probes "{row["id"]}" {name} {name}_factor {source} {target}')
    module += [f'end NPFormal.{namespace}', '']
    runner = [
        f'import NPFormal.{location}', 'import NPFormal.Testing.CSPRouteProbes',
        *('import ' + name for name in fixture_imports),
        f'open Lean NPFormal NPFormal.{namespace} NPFormal.CSPRouteProbes',
        'def main : IO Unit := do', *setup, *calls, '',
    ]
    return '\n'.join(module), '\n'.join(runner), names, identifiers
