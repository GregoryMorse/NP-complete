"""Closed size vector for the registered normalized-coloring SAT verifier."""

from np.families.coloring import Coloring


def closed_sizes(p: Coloring, *, width_three: bool) -> tuple[int,int,int,int]:
    vertices = p.graph.nvertices
    edges = len(p.graph.edges)
    pairs = vertices*(vertices-1)//2
    palette = min(vertices,p.colors)
    if not vertices:
        return 0,0,0,0
    if not palette or (palette<vertices and edges==pairs):
        return 0,1,0,0

    width = max(1,(palette-1).bit_length())
    domain_gates = domain_rows = 0
    if palette < 1 << width:
        domain_gates = vertices*(width-1)
        domain_rows = vertices*(width-(palette-1).bit_count())

    later = vertices-1
    add_cells = later*(width+1)
    xor_gates = edges*width+pairs*(width+1)
    or_gates = edges+later+pairs
    or_inputs = (edges+later)*width+pairs*(width+1)
    guard_occurrences = vertices*(vertices+1)//2-1
    split = 0
    if width_three:
        split = ((edges+later)*max(width-2,0)+pairs*max(width-1,0)
                 +max(vertices-2,0)*max(vertices-3,0)//2)

    units = 1+width+edges
    variables = vertices*width+1+domain_gates+3*add_cells+xor_gates+or_gates+split
    clauses = units+3*domain_gates+domain_rows+10*add_cells+4*xor_gates+or_gates+or_inputs+later+3*split
    literals = units+7*domain_gates+2*domain_rows+30*add_cells+12*xor_gates+or_gates+3*or_inputs+guard_occurrences+6*split
    actual_width = 2 if vertices==1 else 3 if width_three else max(vertices,width+2)
    return variables,clauses,literals,actual_width
