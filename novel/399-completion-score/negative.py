"""Negative controls. Each falsified input must be rejected."""
from pathlib import Path
from tempfile import TemporaryDirectory
from verify import audit, ROOT, require
import io
from contextlib import redirect_stdout

def reject(label, candidate, override=None):
    with TemporaryDirectory() as d:
        path=Path(d)/'bad.cert'
        path.write_text(candidate)
        try:
            with redirect_stdout(io.StringIO()):
                audit(False,path,override)
        except (ValueError,StopIteration):
            print('rejected',label)
            return
        raise RuntimeError('accepted '+label)
s=(ROOT/'new.cert').read_text()
reject('collapsed edge',s.replace('S 1 0','S 1 1',1))
reject('negative weight',s.replace('56978931','-56978931',1))
reject('pair tilt above one',s.replace('W 1000000000','W 1000000001',1))
reject('invalid vertex inequality',s.replace('56978931','1000000000',1))
reject('missing subtree',s[:80].rsplit('\n',1)[0]+'\n')
reject('larger exponential base with unchanged certificate',s,1162586)
