import Arbitrary
import Insert
namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 4000000

/-- Use the first 2p blocks. Pair descending even block numbers
with ascending odd block numbers, numbering blocks from one. -/
def slot (p u : Nat) :=
  if u<2*p then (if u%2=0 then 2*p-u-1 else u-1) else u

def back (p u : Nat) := u<2*p ∧ u%2=1
instance (p u : Nat) : Decidable (back p u) := by unfold back; infer_instance

/-- The join recovers a deleted weight, possibly from a different pair.
For odd u in [1,2p), this is |2p+1-2u|-1. -/
def recovered (p u : Nat) := if u≤p then 2*(p-u) else 2*(u-p-1)

def socket (p u : Nat) := if back p u then recovered p u else slot p u

theorem slotLt {p K u} (h : 2*p≤K) (hu : u<K) : slot p u<K := by
  unfold slot
  repeat' split
  all_goals omega

theorem slotInj {p u v} (e : slot p u=slot p v) : u=v := by
  unfold slot at e
  repeat' split at e
  all_goals omega

theorem socketLt {p K u} (h : 2*p≤K) (hu : u<K) : socket p u<K := by
  unfold socket
  split
  · rename_i b
    unfold back at b
    unfold recovered; split <;> omega
  exact slotLt h hu

theorem socketInj {p u v} (e : socket p u=socket p v) : u=v := by
  unfold socket at e
  split at e <;> split at e
  · unfold back at *
    unfold recovered at e
    repeat' split at e
    all_goals omega
  · unfold back at *
    unfold slot recovered at e
    repeat' split at e
    all_goals omega
  · unfold back at *
    unfold slot recovered at e
    repeat' split at e
    all_goals omega
  exact slotInj e

/-- The physical tip distance selects the weight in that socket. -/
theorem tips {K n c r g} (s : c+1+g 0=r+n) (hn : 0<n) {p u : Nat}
    (b : back p u) (h : 2*p≤K) :
    gap (blocks K n c r g (2*p-u) n) (blocks K n c r g (u-1) n) =
    wt (blocks K n c r g (recovered p u)) 0 := by
  rw [first s]
  unfold back at b
  by_cases le : u≤p
  · have t : (2*p-u)*n=(u-1)*n+(recovered p u+1)*n := by
      rw [← Nat.add_mul]; congr 1; unfold recovered; split <;> omega
    have d : (K-1-(u-1))*n=(K-1-(2*p-u))*n+(recovered p u+1)*n := by
      rw [← Nat.add_mul]; congr 1; unfold recovered; split <;> omega
    simp only [blocks,show n≠0 by omega,↓reduceIte,idx,gap]
    split <;> omega
  have t : (u-1)*n=(2*p-u)*n+(recovered p u+1)*n := by
    rw [← Nat.add_mul]; congr 1; unfold recovered; split <;> omega
  have d : (K-1-(2*p-u))*n=(K-1-(u-1))*n+(recovered p u+1)*n := by
    rw [← Nat.add_mul]; congr 1; unfold recovered; split <;> omega
  simp only [blocks,show n≠0 by omega,↓reduceIte,idx,gap]
  split <;> omega

def Legs (a p k n : Nat) := a :: (List.replicate p (2*n) ++ List.replicate k n)

theorem size (a p k n) : (Legs a p k n).sum = a+(2*p+k)*n := by
  simp only [Legs,List.sum_cons,List.sum_append,List.sum_replicate_nat,Nat.add_mul]
  rw [← Nat.mul_assoc, Nat.mul_comm p 2]

theorem starts {l t i : Nat} {xs : List Nat} (pi : 0<i) (hi : i≤t*l) :
    begins (List.replicate t l ++ xs) i = true ↔ (i-1)%l=0 := by
  induction t generalizing i with
  | zero => simp at hi; omega
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,begins]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
    · rw [Nat.succ_mul] at hi
      rw [ih (by omega) (by omega), Nat.mod_eq_sub_mod (show i-1≥l by omega),
        show i-l-1=i-1-l by omega]

theorem past {l t i : Nat} {xs : List Nat} (gt : t*l<i) :
    begins (List.replicate t l ++ xs) i = begins xs (i-t*l) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,begins,Nat.succ_mul]
    rw [Nat.succ_mul] at gt
    rw [ite_eq_right (by omega),ih (by omega),show i-l-t*l=i-(t*l+l) by omega]

theorem startsSlot {a p k n u d : Nat} (hu : u<2*p+k) (hd : d<n) :
    begins (Legs a p k n) (a+1+u*n+d) = true ↔ d=0 ∧ ¬back p u := by
  have eq : a+1+u*n+d-a=u*n+d+1 := by omega
  simp only [Legs,begins,show ¬a+1+u*n+d≤a by omega,↓reduceIte,eq]
  have mul : p*(2*n)=2*p*n := by rw [← Nat.mul_assoc,Nat.mul_comm p]
  by_cases l : u<2*p
  · have h := apart (n:=n) l
    rw [starts (by omega) (by omega),Nat.add_sub_cancel]
    have e : u*n+d=(u%2*n+d)+2*n*(u/2) := by
      have t := congrArg (· * n) (Nat.mod_add_div u 2)
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (u/2) n,← Nat.mul_assoc] at t
      omega
    have b : u%2*n=0 ∧ u%2=0 ∨ u%2*n=n ∧ u%2=1 := by
      by_cases t : u%2=0
      · simp [t]
      · simp [show u%2=1 by omega]
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    unfold back; omega
  · have h := Nat.mul_le_mul_right n (show 2*p≤u by omega)
    have t := apart (n:=n) hu
    rw [Nat.add_mul] at t
    rw [past (by omega),← List.append_nil (List.replicate k n),starts (by omega) (by omega)]
    have e : u*n+d+1-p*(2*n)-1=d+n*(u-2*p) := by
      rw [Nat.mul_comm n,Nat.sub_mul]; omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    unfold back; omega
