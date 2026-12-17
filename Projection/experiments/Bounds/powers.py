"""Cross-check the integer form of Theorem 8 against the capped recurrence."""
from envelope import envelope, closed

def ceiling_log(base, x):
    j, p = 0, 1
    while p < x:
        p *= base
        j += 1
    return j

def sandwich(b, x, y, constant, d):
    # It suffices to check the two tight exponents, by monotonicity.
    hi = ceiling_log(b, x**d)
    lo = hi if b**hi == x**d else hi - 1
    assert b**lo <= x**d <= b**hi
    assert y**d <= constant**d * (b+1)**hi
    assert (b+1)**lo <= (constant*y)**d

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for b in range(2, 7):
        for k in range(1, 17):
            n = envelope(b+2, k)
            for d in range(1, 33):
                t = ceiling_log(b, (k-1)**d)
                assert (n-1)**d <= (b+1)**t
                sandwich(b, k, n, (b+1)**4, d)
                for w in range(b*k+2, b*(k+1)+2):
                    assert (w-2)//b == k
                    sandwich(b, w, b*n+2, (b+1)**7, d)
        print(f'q={b+2} K=1..16 d=1..32 widths={16*b} PASS')
    for w in range(3, 53):
        n = envelope(3, w-2)
        assert n == closed(w-2)
        assert 2**(w//2) <= 4*(n+2)
        assert n+2 <= 3*2**(w//2)
    print('q=3 widths=3..52 PASS')
