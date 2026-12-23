import Normalized
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace Collision718
abbrev R := ZMod 516243

/-- Exactly the words in the two prime factors of 718, including the empty word. -/
inductive Forced : R → Prop
| one : Forced 1
| two {x} : Forced x → Forced ((2:ℕ) * x)
| large {x} : Forced x → Forced ((359:ℕ) * x)

private def InTable (x : R) := x.val ∈ H

private theorem acts {d : R} (hd : Forced d) :
    IsUnit d ∧ ∀ x, InTable x → InTable (d*x) := by
  induction hd with
  | one => exact ⟨isUnit_one,fun x h => by rwa [one_mul]⟩
  | @two d _ ih =>
    refine ⟨((ZMod.isUnit_iff_coprime 2 516243).mpr (by decide)).mul ih.1,?_⟩
    intro x hx
    have h := List.all_eq_true.mp closed.2.2 _ (ih.2 x hx)
    simp only [Bool.and_eq_true] at h
    unfold InTable
    rw [mul_assoc,ZMod.val_mul,ZMod.val_natCast]
    exact List.contains_iff_mem.mp h.1
  | @large d _ ih =>
    refine ⟨((ZMod.isUnit_iff_coprime 359 516243).mpr (by decide)).mul ih.1,?_⟩
    intro x hx
    have h := List.all_eq_true.mp closed.2.2 _ (ih.2 x hx)
    simp only [Bool.and_eq_true] at h
    unfold InTable
    rw [mul_assoc,ZMod.val_mul,ZMod.val_natCast]
    exact List.contains_iff_mem.mp h.2

private theorem divide {x d : R} (hx : Forced x) (hd : Forced d) :
    ∃ y, InTable y ∧ x = d*y := by
  classical
  have h1 : InTable 1 := by
    unfold InTable
    rw [ZMod.val_one_eq_one_mod]
    exact List.contains_iff_mem.mp closed.2.1
  have h : InTable x := by simpa using (acts hx).2 1 h1
  let f : {x // InTable x} → {x // InTable x} := fun x => ⟨d*x.val,(acts hd).2 _ x.property⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext ((acts hd).1.mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp inj) ⟨x,h⟩
  exact ⟨y.val,y.property,(congrArg Subtype.val hy).symm⟩

theorem noCollision {a b c d : R} (ha : Forced a) (hb : Forced b)
    (hc : Forced c) (hd : Forced d) (ne : a ≠ b)
    (eq : a-b = c-d) : a = c ∧ b = d := by
  obtain ⟨u,hu,rfl⟩ := divide ha hd
  obtain ⟨v,hv,rfl⟩ := divide hb hd
  obtain ⟨w,hw,rfl⟩ := divide hc hd
  have e : u-v = w-1 := (acts hd).1.mul_left_cancel (by rw [mul_sub,mul_sub,mul_one]; exact eq)
  have v1 : v = 1 := by
    by_contra other
    have nv : v.val ≠ 1 := fun h => other (ZMod.val_injective 516243 (h.trans (by decide)))
    have uv : u.val ≠ v.val := fun h => ne (congrArg (d * ·) (ZMod.val_injective 516243 h))
    apply normalized _ _ _ hu hv hw uv nv
    have t : ((↑(u.val+516244-v.val) : R)) = w := by
      have lt := v.val_lt
      rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      rw [show ((516244:ℕ) : R) = 1 by decide]
      rw [show u + 1 - v = (u-v)+1 by abel,e,sub_add_cancel]
    exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val t)
  subst v
  rw [mul_one] at eq ⊢
  exact ⟨sub_left_inj.mp eq,rfl⟩

#print axioms noCollision
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
theorem notPrimePower : ¬ ∃ p k : ℕ, p.Prime ∧ p^k = 718 := by
  rintro ⟨p,k,hp,h⟩
  have p2 : Nat.Prime 2 := by decide
  have p359 : Nat.Prime 359 := by decide
  have e := (Nat.prime_dvd_prime_iff_eq p2 hp).mp
    (p2.dvd_of_dvd_pow (by rw [h]; decide : 2 ∣ p^k))
  have f := (Nat.prime_dvd_prime_iff_eq p359 hp).mp
    (p359.dvd_of_dvd_pow (by rw [h]; decide : 359 ∣ p^k))
  omega

#print axioms notPrimePower
end Collision718
