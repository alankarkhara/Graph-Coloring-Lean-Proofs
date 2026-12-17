"""Recheck every increasing parent array with at most four vertices and five ports."""
import contextlib
from itertools import product
import io
from pathlib import Path
import runpy

def main():
    with contextlib.redirect_stdout(io.StringIO()):
        check = runpy.run_path(str(Path(__file__).with_name('Next')/'primes.py'))['check']
    for q in (3, 4):
        count = words = 0
        for n in range(1, 5):
            for parents in product(*(range(i) for i in range(1, n))):
                for ports in product(range(6), repeat=n):
                    if sum(ports) > 5:
                        continue
                    with contextlib.redirect_stdout(io.StringIO()):
                        check(q, list(parents), list(ports))
                    count += 1
                    words += (q+1)**sum(ports)
        print(f'q={q} instances={count} partial_words={words} PASS')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
