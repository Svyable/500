import Target
import Close
namespace Stitch
open List

theorem unbounded : Unbounded := by
  intro K
  let b := K+1
  let d := width b
  let h := 1000*tower (d+2) (budget K)+1
  refine ⟨h,Nat.succ_pos _,?_⟩
  intro t ht
  let q := 2*t-1
  let m := size b q
  have dt : 0<d := by unfold d width;omega
  have tt : 0<t := Nat.lt_of_lt_of_le (Nat.succ_pos _) ht
  have q1 : q+1=t+t := by unfold q;omega
  have mm : m=d*t+d*t := by unfold m size;rw [q1,Nat.mul_add]
  have sx : d*t=m/2 := by omega
  have big : 1000*tower (d+2) (budget K)<m := by
    have := Nat.mul_le_mul_right t dt
    unfold h at ht;omega
  have orig : (flat b q).a+(flat b q).b+1=2*m-1 := by
    change m-1+(m-1)+1=2*m-1;omega
  have old := plain (initial b q)
  rw [orig] at old
  refine ⟨old,repair b q t (by unfold q;omega),?_⟩
  intro f g
  apply Nat.lt_of_not_ge;intro few
  have bd (i) (v : i≤2*m) : f i≤2*m := Nat.le_of_lt_succ (mem_range.mp
    (g.2.1.mem_iff.mp (mem_map.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le v),rfl⟩)))
  have avoid : ¬(d ≤ f (2*m) ∧ f (2*m)+d ≤ m ∨ m+d ≤ f (2*m) ∧ f (2*m)+d ≤ 2*m) := by
    intro c
    exact Nat.not_le_of_lt (Nat.lt_succ_of_le few) (far b q _ _ g c)
  obtain ⟨W,R,u⟩ := scale dt bd few big
  change Grace (2*m) ((d*t,2*m)::graph (flat b q)) f at g
  rw [sx] at g
  apply crash (geometry b q) u g
  change f (2*m)<d ∨ 2*m<f (2*m)+d ∨ m<f (2*m)+d ∧ f (2*m)<m+d
  omega

#print axioms unbounded
end Stitch
