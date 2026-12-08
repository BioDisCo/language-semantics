def either(tap):
    return tap(0) or tap(1) or tap(2)


def both(tap):
    return tap(0) and tap(1) and tap(2)


def mixed(tap):
    return (tap(0) or tap(1)) and tap(2)


def truth(tap):
    return bool(tap(0))


def negated(tap):
    return not tap(0)


def conditional(tap):
    return tap(1) if tap(0) else tap(2)


def default_truth(tap):
    return bool()


def guard(tap):
    if tap(0):
        return tap(1)
    return tap(2)
