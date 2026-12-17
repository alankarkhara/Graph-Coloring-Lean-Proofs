"""Exhaustive partial-word check for the original-port three-leaf star.
Port 0 belongs to the center. Consecutive blocks of three belong to leaves.
Digit 0 means free. Digits 1, 2 and 3 are colors.
"""
from collections import Counter
from itertools import product

def accepts(word):
    for center in (1, 2, 3):
        if center == word[0]:
            continue
        for j in (1, 4, 7):
            if len({center, *word[j:j+3]} - {0}) == 3:
                break
        else:
            return True
    return False

def check():
    count = Counter()
    failed = 0
    for word in product(range(4), repeat=10):
        if accepts(word):
            continue
        failed += 1
        fixed = [j for j, color in enumerate(word) if color]
        if all(accepts(word[:j]+(0,)+word[j+1:]) for j in fixed):
            count[len(fixed), bool(word[0])] += 1
    print('partial words', 4**10, 'rejected', failed)
    print('fixed count, center fixed, minimal words')
    for (n, center), number in sorted(count.items()):
        print(n, center, number)
    assert max(n for n, _ in count) == 6
    assert count[6, True] == 0 and count[6, False] == 1296

if __name__ == '__main__':
    check()
