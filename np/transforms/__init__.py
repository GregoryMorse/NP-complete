"""Whitelisted direct constructors, organized by mathematical family."""

from . import numeric
from . import maxsat
from . import domination
from . import steiner
from . import paths
from . import coloring
from . import cuts

CONSTRUCTORS = {
    "sat_to_subset_sum": numeric.sat_to_subset_sum,
    "numeric_to_ilp": numeric.numeric_to_ilp,
    "sum_to_knapsack": numeric.sum_to_knapsack,
    "sum_to_partition": numeric.sum_to_partition,
    "partition_to_sum": numeric.partition_to_sum,
    "sat_to_maxsat": maxsat.sat_to_maxsat,
    "sat_to_dominating": domination.sat_to_dominating,
    "dominating_to_cover": domination.dominating_to_cover,
    "exact_to_steiner": steiner.exact_to_steiner,
    "cycle_to_st_path": paths.cycle_to_st_path,
    "st_path_to_cycle": paths.st_path_to_cycle,
    "cycle_to_directed_path": paths.cycle_to_directed_path,
    "directed_cycle_to_undirected_path": paths.directed_cycle_to_undirected_path,
    "undirected_to_directed_counted": paths.undirected_to_directed_counted,
    "sat_to_coloring": coloring.sat_to_coloring,
    "color_inclusion": coloring.color_inclusion,
    "cut_to_ilp": cuts.cut_to_ilp,
    "sat_to_cut": cuts.sat_to_cut,
}

from . import boolean
from np.encodings.boolean_sizes import FUNCTIONS as BOOLEAN_FUNCTIONS
CONSTRUCTORS.update({name:getattr(boolean,name) for name in BOOLEAN_FUNCTIONS})
from . import constraints
from np.encodings.constraint_sizes import FUNCTIONS as CONSTRAINT_FUNCTIONS
CONSTRUCTORS.update({name:getattr(constraints,name) for name in CONSTRAINT_FUNCTIONS})
from . import graph_maps
from np.encodings.graph_map_sizes import FUNCTIONS as GRAPH_MAP_FUNCTIONS
CONSTRUCTORS.update({name:getattr(graph_maps,name) for name in GRAPH_MAP_FUNCTIONS})

from . import set_matching
from np.encodings.set_matching_sizes import FUNCTIONS as SET_MATCHING_FUNCTIONS
CONSTRUCTORS.update({name:getattr(set_matching,name) for name in SET_MATCHING_FUNCTIONS})

from . import deletions
from np.encodings.deletion_sizes import FUNCTIONS as DELETION_FUNCTIONS
CONSTRUCTORS.update({name:getattr(deletions,name) for name in DELETION_FUNCTIONS})

from . import partitions
from np.encodings.partition_sizes import FUNCTIONS as PARTITION_FUNCTIONS
CONSTRUCTORS.update({name:getattr(partitions,name) for name in PARTITION_FUNCTIONS})

from . import walks
from np.encodings.walk_sizes import FUNCTIONS as WALK_FUNCTIONS
CONSTRUCTORS.update({name:getattr(walks,name) for name in WALK_FUNCTIONS})
