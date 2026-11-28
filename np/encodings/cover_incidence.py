"""Transpose the stored cover incidences while retaining row identity."""


def indexed_columns(rows):
    columns = {}
    for i, row in enumerate(rows):
        for element in row:
            columns.setdefault(element, []).append(i)
    return columns
