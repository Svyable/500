"""Compatibility patch for ThVerg's Apache-2.0 proof, not a new unrestricted proof.

Run from a clean FC 41fb62036c6ef73383f2ab65df0fb7d22b9bf81e checkout after building
the 104 module. Place ThVerg/erdos-98-101-102-104-588-655-lean at commit
00f18792b3c6700af903d51ef5d4102b4d655fd7 in ../donor. Use this script from
the same directory as Bounds.lean and Subquadratic.lean in Svyable/500.

The two original order instances disagree in Lean 4.35. Keep the lifted
order explicit by abstracting the fibre type before building its rank map.
The transfer changes only its donor import.

    python3 /path/to/novel/erdos104/compat435.py
    export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD"
    lean -DwarningAsError=true -o Bounds.olean Bounds.lean
    lean -o Port104.olean Port104.lean
    lean -DwarningAsError=true Transfer104.lean

The external source has deprecation and style warnings on this toolchain.
Check both OMA.solution and Erdos104.gp_subquadratic for standard axioms.
"""
from pathlib import Path
s=Path('../donor/Proofs/Erdos104.lean').read_text()
a='abbrev ow i:b F i≃c6 (y F i):=by letI:=P.Q i;exact (qk _ rfl).symm.toEquiv'
b='''private def ranked (α : Type) [Fintype α] (ord : LinearOrder α) : α ≃ Fin (Fintype.card α) := by
  letI := ord
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv
private theorem ranked_lt (α : Type) [Fintype α] (ord : LinearOrder α) (x y : α) :
    (ranked α ord x).val < (ranked α ord y).val ↔ @LT.lt α ord.toLT x y := by
  letI := ord
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt
abbrev ow i:b F i≃c6 (y F i):=ranked _ (P.Q i)'''
c=' rw[w _ e];letI:=P.Q<|lb g;change P.ow _ ⟨f,e⟩<P.ow _ ⟨g,rfl⟩↔(⟨f,e⟩:b F<|lb g)<⟨g,rfl⟩;exact (qk (b F<|lb g) rfl).symm.lt_iff_lt'
d=' rw[w _ e];exact ranked_lt _ (P.Q (lb g)) ⟨f,e⟩ ⟨g,rfl⟩'
assert s.count(a)==s.count(c)==1
Path('Port104.lean').write_text(s.replace(a,b).replace(c,d)+'\n#print axioms OMA.solution\n')

src = Path(__file__).resolve().parent
Path("Bounds.lean").write_text((src / "Bounds.lean").read_text())
Path("Transfer104.lean").write_text(
    (src / "Subquadratic.lean").read_text().replace("import Proofs.Erdos104", "import Port104")
)
