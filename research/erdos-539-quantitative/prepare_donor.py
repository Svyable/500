"""Extract unchanged licensed Kitamura sections; build PFR from its own current
source at the matching Lean/Mathlib pin instead of porting the old bundle."""
from pathlib import Path
import hashlib,sys
base=Path(__file__).resolve().parent
p=Path(sys.argv[1])
data=p.read_bytes()
if hashlib.sha256(data).hexdigest()!='0755659a6a1965c97cce72cabb385faca7941e5a0292017694d45eb7a6eb704f':
    raise RuntimeError('unexpected donor source')
s=data.decode()
a=s.index('/- BEGIN Erdos539PositiveDiff')
b=s.index('/- BEGIN PFR.Mathlib.LinearAlgebra.Dimension.Finrank')
header="""/-
Geometry and finite DRC modules by Kenta Kitamura, Apache-2.0.
Extracted from public standalone bundle at 78e0a02a462321e110c182b58e48dbbb8280ad4b.
Only imports adapted for Mathlib 4.36.
-/
module
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

"""
(base/'KitaGeometry.lean').write_text(header+s[a:b])
header="""/-
Prime-factor and dimension-projection modules by Kenta Kitamura, Apache-2.0.
Extracted at 78e0a02a462321e110c182b58e48dbbb8280ad4b.
Use the matching upstream PFR library rather than the September bundle's
compatibility copies. Only import wrappers adapted.
-/
module
public import PFR.WeakPFR
public import KitaGeometry
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Tactic

open scoped Pointwise

"""
body=s[s.index('/- BEGIN Erdos539Factorization'):s.index('/- BEGIN Erdos539Asymptotic')]
(base/'KitaBridge.lean').write_text(header+body)
