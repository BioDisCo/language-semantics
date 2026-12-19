"""An ordinary wrapper with a typed exception handler."""

from __future__ import annotations


def checked(receiver: object, arg: int) -> int:
    """Replace only lookup failures."""
    try:
        return native(receiver, arg)
    except LookupError:
        return fallback(receiver, arg)


def native(_receiver: object, arg: int) -> int:
    """Supply the method for Python smoke tests."""
    if arg < 0:
        raise LookupError
    return arg


def fallback(_receiver: object, _arg: int) -> int:
    """Return a sentinel."""
    return 0


class Counter:
    """An example of a fallible call before or after a direct write."""

    value: int

    def replace(self, n: int) -> None:
        """Validate before publishing."""
        x = native(self, n)
        self.value = x

    def publish_first(self, n: int) -> None:
        """Retain the first update if the second one raises."""
        self.value = n
        self.value = native(self, n)


def choose(x: int, y: int, z: int) -> int:
    """Return the first truthy value or the final operand."""
    return x or y or z


def store(items: list[int], key: int, value: int) -> None:
    """Assign to an indexed receiver."""
    items[key] = value


def accumulate(x: int, inputs: list[int]) -> int:
    """A left fold whose result distinguishes the order of the inputs."""
    for increment in inputs:
        x = x + x + increment
    return x


def forward(receiver: object, key: str, **kwargs: int) -> object:
    """Forward a single mapping of keyword arguments."""
    return target(receiver, key, **kwargs)


def target(receiver: object, key: str, **kwargs: int) -> object:
    """Return a supplied value or the receiver."""
    return kwargs.get(key, receiver)


def notify(pieces: tuple[str, str, str], skip: bool) -> None:
    """Forward only the selected tuple field to a fallible sink."""
    _, middle, _ = pieces
    if skip:
        return
    sink(f"value={middle!r}")


def sink(message: str) -> None:
    """Raise an exception that a statement call must preserve."""
    raise ValueError(message)


def scoped(receiver: object, items: list[int]) -> None:
    """Always release the receiver, including on early exits."""
    try:
        for i in items:
            if i < 0:
                break
            native(receiver, i)
    finally:
        native(receiver, 0)


class Batch:
    """Save distinct validated values before replacing the list."""

    values: list[int]

    def extend(self, args: list[int]) -> None:
        pending = list(self.values)
        for arg in args:
            if arg < 0:
                raise ValueError(f"negative: {arg}")
            if arg not in pending:
                pending.append(arg)
        self.values = pending


def merge_options(defaults: dict[str, int], options: dict[str, int]) -> dict[str, int]:
    """Override only the supplied keys."""
    return defaults | options
