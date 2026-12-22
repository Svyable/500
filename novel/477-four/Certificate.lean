import Orbit
namespace Four
abbrev Rule := Nat → Nat → Bool

structure Ticket where
  left : Array Int
  right : Array Int
  cap : Int
  allow : Rule

namespace Ticket
def x (t : Ticket) (i : Nat) := t.left[i]?.getD 0
def y (t : Ticket) (i : Nat) := t.right[i]?.getD 0

def check (t : Ticket) (n : Nat) : Bool :=
  let pay := t.y
  let ask := t.x
  let ok := t.allow
  decide (0 ≤ t.cap) && decide (total (labels n) pay + 2*t.cap < total (labels n) ask) &&
  (labels n).all fun i =>
    decide (0 ≤ pay i) && decide (ask i ≤ t.cap) &&
    (2*i > n || !(ok i (2*i)) || decide (ask i ≤ pay (2*i))) &&
    (labels (i-1)).all fun k =>
      i+k > n || !(ok k (i+k)) ||
      ((!(ok i (i-k)) || decide (ask i + ask k ≤ pay (i-k) + pay (i+k))) &&
      (labels (i-1)).all fun j =>
        j == k || [i-j,i+j].all fun a =>
          a > n || a == i+k || !(ok i a) ||
          [j-k,j+k].all fun b =>
            b == 0 || b > n || b == i+k || b == a || !(ok j b) ||
            decide (ask i + ask j + ask k ≤ pay a + pay b + pay (i+k)))

variable {n : Nat} {u : Seq}
set_option maxHeartbeats 2000000 in
theorem reject (t : Ticket) (checked : t.check n = true) (h : Chain n u)
    (s : Short n u) (legal : ∀ i ∈ labels n, 0 < u i → t.allow i (u i) = true) :
    False := by
  let q := fun i => if u i = 0 then t.cap else t.y (u i)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq] at checked
  obtain ⟨⟨cap,strict⟩,all⟩ := checked
  have pos (i) (a : i ∈ labels n) := (all i a).1.1.1
  have payable (i) (a : i ∈ labels n) (d : w u i ≠ i) :
      u i ≠ 0 ∧ q i = t.y (u i) ∧ t.allow i (u i) = true := by
    have z : u i ≠ 0 := fun e => d (by simp [w,gap,e])
    exact ⟨z,by simp [q,z],legal i a (Nat.pos_of_ne_zero z)⟩
  have top : total (labels n) t.x ≤ total (labels n) q := by
    refine aggregate h.toTree _ _ ?_ ?_ ?_ (fun i a ne => False.elim (ne (s i a)))
    · intro i a e
      by_cases z : u i = 0
      · simpa [q,z] using (all i a).1.1.2
      have b := h.bound _ a
      have r : 2*i = u i := by unfold w gap at e;omega
      have l := legal i a (Nat.pos_of_ne_zero z)
      have p := (all i a).1.2
      rw [r] at p
      simp [l,Nat.not_lt.mpr b] at p
      simpa [q,z] using p
    · intro i a k c l e g
      obtain ⟨ni,qi,pi⟩ := payable i a (by omega)
      obtain ⟨nk,qk,pk⟩ := payable k c (by omega)
      have ueq := h.thin i a k c ni
      have v := h.bound k c
      have k0 := mem.mp c
      have p := (all i a).2 k (mem.mpr (by omega))
      unfold w gap at e g
      have ck : i+k = u k := by omega
      have ci : i-k = u i := by omega
      rw [ck,ci] at p
      rw [qi,qk]
      exact (p.resolve_left (by simp [pk,Nat.not_lt.mpr v])).1.resolve_left (by simp [pi])
    · intro i a j b k c l m ne e d g
      obtain ⟨ni,qi,pi⟩ := payable i a (by omega)
      obtain ⟨nj,qj,pj⟩ := payable j b (by omega)
      obtain ⟨nk,qk,pk⟩ := payable k c (by omega)
      have vi := h.bound i a
      have vj := h.bound j b
      have vk := h.bound k c
      have ij : u j ≠ u i := fun eq => (Nat.ne_of_lt l) (h.thin j b i a nj eq)
      have ik : u i ≠ u k := fun eq => (Nat.ne_of_lt m) (h.thin i a k c ni eq).symm
      have jk : u j ≠ u k := fun eq => ne (h.thin j b k c nj eq)
      have k0 := mem.mp c
      have j0 := mem.mp b
      unfold w gap at e d g
      have ck : i+k = u k := by omega
      have p := (all i a).2 k (mem.mpr (by omega))
      rw [ck] at p
      have r := (p.resolve_left (by simp [pk,Nat.not_lt.mpr vk])).2 j (mem.mpr (by omega))
      have r' := r.resolve_left ne (u i) (by simp;omega)
      have r'' := r'.resolve_left (by simp [Nat.not_lt.mpr vi,ik,pi]) (u j) (by simp;omega)
      rw [qi,qj,qk]
      exact r''.resolve_left (by simp [nj,Nat.not_lt.mpr vj,jk,ij,pj])
  obtain ⟨a,b,hroot⟩ := h.root
  -- Pay exactly the root children, without charging a dummy vertex twice.
  let free := [a,b].filter fun i => u i == 0
  have out (i) (m : i ∈ labels n) (ne : i ∉ free) : u i ≠ 0 :=
    fun z => ne (by simp [free,z,hroot i m z])
  have pay := budget h.toTree free out
    (fun i m ne j v _ => h.thin i m j v (out i m ne)) t.y t.cap cap pos q
    (fun i _ f => by have z := (List.mem_filter.mp f).2; simp at z; simp [q,z])
    (fun i m ne => by simp [q,out i m ne])
  have len : free.length ≤ 2 := List.length_filter_le ..
  have a' := Int.mul_le_mul_of_nonneg_left (show (free.length:Int) ≤ 2 by omega) cap
  rw [Int.mul_comm t.cap 2] at a'
  omega
end Ticket
end Four
