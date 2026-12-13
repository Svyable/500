import Layer0

namespace ThreeMarks
open DP

/-- The indices and the signed sums must both agree with the specification. -/
def roots : List (Node 0) := [
  n0_0,n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n0_7,
  n0_8,n0_9,n0_10,n0_11,n0_12,n0_13,n0_14,n0_15]

def labels (n : Node 0) : Triple × Triple := (tr n.d.u, tr n.d.v)

theorem sixteen : Sixteen := by
  have coverage : roots.map labels = samples := by decide +kernel
  have totals : roots.all (fun n => decide (n.value = target (labels n).1 (labels n).2)) :=
    by decide +kernel
  intro t ht
  rw [← coverage] at ht
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
  have h := of_decide_eq_true (List.all_eq_true.mp totals n hn)
  exact (start n.d.A n.d.u n.d.v).symm.trans (n.ok.trans h)

theorem count : Count := to_count sixteen

end ThreeMarks
#print axioms ThreeMarks.sixteen
#print axioms ThreeMarks.count
