"""Validate existing literal references before a functional cell allocates IDs."""


def validate(circuit, literals):
    available = circuit.next_variable - 1
    if any(type(lit) is not int or not 1 <= abs(lit) <= available for lit in literals):
        raise ValueError('cell inputs must be existing signed literals')
