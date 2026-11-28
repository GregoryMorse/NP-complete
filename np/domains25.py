"""Compatibility imports for the former rank-numbered module.

New code belongs in np.families; this file contains no implementations.
"""
from np.model import CNF
from np.graphs import Graph
from np.rubin import HamiltonianPath,paths
from .families.models import *
from .families.dispatch import models,solve,count,brute
