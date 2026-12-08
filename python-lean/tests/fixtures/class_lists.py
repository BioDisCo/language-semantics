"""Class-level lists are intentional: these examples verify shared state."""
# ruff: noqa: RUF012

class Box:
    items = []


class Other:
    items = [[1], [2]]


def share_and_shadow(x, y):
    first = Box()
    second = Box()
    first.items.append(x)
    second.items = [y]
    third = Box()
    return (
        first.items is Box.items and third.items is first.items,
        third.items,
        second.items,
    )


def replace_class_list(x, y):
    first = Box()
    second = Box()
    first.items += [x]
    Box.items = [y]
    second.items.append(x)
    return first.items is Box.items, first.items, second.items


def append_from_class(x):
    Box.items.append(x)
    return Box.items


def nested(x):
    first = Other()
    first.items[0].append(x)
    return Other.items[0], Other.items[1]
