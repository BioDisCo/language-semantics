def guarded(value, sentinel, callback):
    try:
        saved = value
        if value is sentinel:
            return 7
        return callback(value)
    except Exception:
        return saved
