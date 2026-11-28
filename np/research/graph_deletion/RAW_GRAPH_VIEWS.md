# Checked raw deletion graph views

The Lean proofs cover the graph-only fan recognizer for feedback vertex set and odd cycle transversal, the bidirected recognizer for directed feedback vertex set, and the port recognizer for directed feedback arc set. They work on raw graph labels and preserve ordinary deletion masks. [Fan parser](DeletionFanParser.lean) · [Bidirected view](DeletionBidirectedView.lean) · [Port parser](DeletionPortParser.lean)

## Undirected fans

The parser chooses core vertices from the adjacency, including the smaller-label representative when a leaf and its satellite can be exchanged. It builds the base edge list and satellite groups from the raw graph. Before accepting, it checks that the proposed labels are bijective and that the named edge list agrees with the raw graph in both directions. The relabeling transports cycles, bipartite colorings, and the number of deleted vertices. [Shape checker and mask codecs](DeletionFanRaw.lean) · [Relabeling](DeletionGraphRelabel.lean)

The budget guard has three cases. A missed base edge can cost more than the budget on its own. A clique partition can certify that the budget is too small. At equality, each one-satellite internal edge needs a protecting clique. Lean proves that, whenever the guard accepts, graph deletion and the base cover test accept the same raw masks at the given budget. The raw mask keeps all optional deletions in the slack case. With a checked tight partition, a second codec moves between raw masks and core covers and reconstructs every satellite bit as false. [Budget guard](DeletionCoverGuard.lean) · [Tight witness codec](DeletionFanRaw.lean)

## Bidirected graphs

Every retained arc in a checked bidirected graph gives a retained two-cycle. Covering one unordered copy of each arc pair leaves no retained arc. The Lean witness maps are the identity on ordinary vertex masks, with the same signed bound on both sides. [View and witness proof](DeletionBidirectedView.lean)

## Directed ports

The parser finds entry and exit ports from the raw degrees. It recovers pendant pairs from a three-arc return to a known entry. After building the prospective base graph and directional bundles, it checks bijective labels for both raw vertices and raw arc slots and verifies the endpoints of every arc. The two walk maps preserve cycles under arbitrary arc-deletion masks. The same label inventory proof counts deleted slots for both the fan and the port views. [Parser](DeletionPortParser.lean) · [Raw walk and mask proofs](DeletionPortRaw.lean) · [Label inventory](DeletionFiniteLabels.lean)

For a base edge, `c_uv` and `c_vu` count its connectors in each direction. A connector may be a direct arc or a private length-two path. If neither internal arc is deleted, acyclicity requires one entire direction to be cut. Its connectors occupy disjoint arc slots, so the budget pays at least `min(c_uv, c_vu)`. The bound feeds the shared cover guard. At a tight checked partition, the codec keeps the internal masks and reconstructs every auxiliary arc bit as false. [Charge proof](DeletionAsymmetricPorts.lean) · [Tight codec](DeletionPortRaw.lean)

The replay includes path-only bundles, mixed directed widths `1` and `2` protected at equality, relabeled pendant ports, and a loose budget with directional widths `4` and `3`. The latter has 29 accepted masks at budget 2. At budget 3 the checker declines it, and the independent oracle finds eight deletion masks that cut neither internal arc. This exercises the need to use the smaller width. [Audit](../../results/graph-deletion-graph-views-lean.json)

## Replay and scope

Run `python -m np.research.graph_deletion.verify_graph_views` from the repository root. The fan fixtures exercise loose and tight bounds, relabeling, insufficient budget, a thin isolated triangle, missing satellites, and corrupt labels, edges, and clique certificates. The bidirected replay covers every loopless digraph through three vertices, signed bounds from `−1` through the number of vertices, and a larger disconnected case. All three replays compare complete admitted mask sets against the independent raw oracle and the production Python cover view. [Audit](../../results/graph-deletion-graph-views-lean.json)

The remaining parser obligation is arbitrary-input correspondence with the Python discovery code. The reverse CNF compiler has Lean proofs for both tight-cover branches. The fallback graph encodings still need to be connected to the raw graph witnesses. [Plain tight-cover CNF](TIGHT_COVER_CNF.md) · [Functional tables](FUNCTIONAL_TABLE_CNF.md)
