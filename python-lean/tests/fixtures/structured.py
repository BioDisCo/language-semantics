"""Small source programs shared by CPython comparisons and Lean proofs."""

import operator as op


class Counter:
    increment = 2
    def __init__(self, value=0, /, *, scale=1):
        self.value = value * scale

    def add(self, amount):
        self.value += amount
        return self.value

    def override(self):
        self.increment += Counter.increment
        return self.increment

    def advance(self, amount):
        return self.add(amount)


def search(start, stop, step, limit):
    total = 0
    for i, n in enumerate(reversed(range(start, stop, step)), -2):
        if n <= limit:
            continue
        if i >= 2:
            break
        total += n
    else:
        total += 100
    return total


def nested(n):
    total = 0
    while n > 0:
        n -= 1
        for i in range(3):
            if i == n:
                break
            if n == 4:
                return total
        else:
            total += 10
        if n == 0:
            break
        continue
    else:
        total += 1
    return total


def quotient(a, b):
    return op.add(a // b, a % b)


def shadow(x):
    if x:
        number = 1
    return number


def entries(data):
    result = 0
    for key, value in reversed(data.items()):
        result = result * 10 + value
    return result


def counted(x, delta):
    counter = Counter(x, scale=2)
    counter.advance(delta)
    return counter.value


def bind(a, /, b=2, *, c):
    return a * 100 + b * 10 + c


class Empty:
    pass


class InvalidInitializer:
    def __init__(self):
        return 7


def allocate_twice():
    first = Empty()
    second = Empty()
    return first


def protected(kind, override):
    result = 0
    try:
        if kind == 1:
            raise IndexError(14)
        if kind == 2:
            raise KeyboardInterrupt(15)
        if kind == 3:
            return 3
    except LookupError:
        result = 7
    else:
        result = 9
    finally:
        if override:
            return 11
        result += 1
    return result


def cleanup_loop(n):
    count = 0
    for i in range(n):
        try:
            if i > 0:
                break
            continue
        finally:
            count += 1
    return count


def triple(x, index):
    items = (x, x + 1, x + 2)
    return items[index] + len(items)


class InputError(ValueError):
    pass


def custom_error(x):
    try:
        if x:
            raise InputError(x)
    except ValueError:
        return 2
    return 1
