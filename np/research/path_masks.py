"""Endpoint-sensitive path closure used in the attachment experiments."""

from dataclasses import replace

from np.rubin import endpoint_masks, path_to_cycle

__all__ = ("endpoint_masks", "reduce_path")


def reduce_path(problem):
    result = path_to_cycle(problem, endpoint_sensitive=True)
    if result.metadata["tiny_case"]:
        return path_to_cycle(problem)
    return replace(result, id="endpoint-masks", metadata=None)
