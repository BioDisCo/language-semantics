class Box:
    def __init__(self, items):
        self.items = items

    def append(self, value):
        self.items.append(value)

    def send(self, other, value):
        other.append(value)

    def replace(self, value):
        self.items = [value]


def shared(items, before, after):
    left = Box(items)
    right = Box(items)
    alias = left
    alias.send(right, before)
    left.peer = right
    right.peer = left
    left.replace(after)
    right.items.append(after)
    return left, right


def indexed(x, y):
    row = [x, x]
    matrix = [row, row]
    matrix[0][-1] = y
    copied = row.copy()
    row[0] = y
    return matrix[1][-1] + copied[0]


class Interrupted:
    def __init__(self, items, value):
        items.append(value)
        raise ValueError(value)


def after_error(x):
    items = []
    try:
        Interrupted(items, x)
    except ValueError:
        pass
    return items[0]


def in_place(x, y):
    box = Box([x])
    alias = box.items
    box.items += [y]
    alias += alias
    distinct = box.items + [x]
    box.items = distinct
    return alias, box.items


class Parent:
    def __init__(self, value):
        self.child = Box([value])


def child_result(x, y):
    parent = Parent(x)
    child = parent.child
    child.append(y)
    return parent.child.items[-1]


def mutation_during_iteration(x):
    values = [x]
    alias = values
    for v in values:
        alias.append(v)
        if len(values) >= 3:
            break
    return len(values)


def shared_element(x, y):
    row, spare = [x], []
    original = [row, spare]
    copied = original.copy()
    alias, _other = copied
    alias.append(y)
    return copied is not original and original[0] is alias and original[0][-1] == y
