"""Shared exact integer encodings and parameter profiles."""

from dataclasses import dataclass


def unsigned(values, width):
    if (
        type(width) is not int
        or width < 1
        or any(type(x) is not int or not 0 <= x < (1 << width) for x in values)
    ):
        raise ValueError("unsigned value outside declared width")


def width(values):
    return max(1, max(values, default=0).bit_length())


@dataclass(frozen=True)
class DomainSize:
    dimensions: tuple


class Profile:
    @property
    def size(self):
        return DomainSize(tuple(sorted(self.parameters.items())))
