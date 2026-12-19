from class_lists import Box as ImportedBox


def update_imported(x):
    before = ImportedBox.items
    ImportedBox.items = [x]
    ImportedBox.items.append(x)
    return before, ImportedBox.items
