"""Finite gadget synthesis with independently replayed optimality certificates.

Claims are relative to an explicit template. Gurobi is optional; the checker
uses integer arithmetic and the standard library.
"""
from .spec import CNFSpec, clause_universe, fibers, valid
from .relations import BooleanSpec,make_spec

__all__ = ['CNFSpec', 'BooleanSpec', 'make_spec', 'clause_universe', 'fibers', 'valid']
