"""Check literal equality of the game and both statements before Lean compilation."""
from pathlib import Path
import sys

challenge, fc = (Path(p).read_text() for p in sys.argv[1:])
for start in ['def Wins :', 'theorem rota_basis_conjecture.variants.prime_add_one ',
              'theorem rota_basis_conjecture.variants.online_prime_add_one ']:
    if challenge.count(start) != 1 or fc.count(start) != 1:
        raise ValueError(f'Expected one occurrence of {start}')
    def block(s):
        return s[s.index(start):].split('\n\n', 1)[0]
    if block(fc) != block(challenge):
        raise ValueError(f'Unexpected statement difference in {start}')
    print(block(fc))
