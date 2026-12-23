import Grow
namespace Grow
open Eight
variable {n : Nat} {G : Graph n} {s : State} {p : Nat → V n} {c : Bool}

structure Clean (G : Graph n) : Prop where
  four : ¬ Cycle G 4
  eight : ¬ Cycle G 8
  sixteen : ¬ Cycle G 16

def Blocked (cap : Nat) (s : State) : Prop :=
  ∀ {n} {G : Graph n} {p : Nat → V n} {c}, n ≤ cap → Clean G → Realizes G s p c → False

inductive Tree where
  | sealed (cap : Nat) (s : State) (proof : Blocked cap s)
  | stop (w : List Nat)
  | split (i a d : Nat) (children : List Tree)

def val (l : List Nat) (i : Nat) := l.getD i 0

def close (s : State) (l : List Nat) : Bool :=
  decide l.Nodup && l.all (fun i => i < 128) &&
  if l.length == 5 then
    (List.range 4).all (fun i => edge s (val l 0) (val l (i+1)))
  else
    (l.length == 4 || l.length == 8 || l.length == 16) &&
    (List.range l.length).all (fun i => edge s (val l i) (val l ((i+1)%l.length)))

def check (cap : Nat) : Nat → State → Tree → Bool
  | 0, _, _ => false
  | _+1, s, .sealed k t _ =>
    cap == k && s.even == t.even && s.odd == t.odd && s.mask == t.mask
  | _+1, s, .stop l => close s l
  | f+1, s, .split i a d cs =>
    let b := other i
    let k := size s b
    decide (Old s i) &&
    (List.range k).all (fun t =>
      let j := 2*t+b
      j == a || j == d || check cap f (link s i j) (cs.getD t (.stop []))) &&
    (decide (cap ≤ k) || check cap f (link (grow s b) i (fresh s b)) (cs.getD k (.stop [])))

theorem star {x a b c d : V n} (a' : G.E x a) (b' : G.E x b) (c' : G.E x c) (d' : G.E x d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  obtain ⟨i,h⟩ := G.cover (G.symm a') b' ab
  obtain ⟨j,k⟩ := G.cover (G.symm a') c' ac
  obtain ⟨l,t⟩ := G.cover (G.symm a') d' ad
  have ij : i ≠ j := fun e => bc (h.symm.trans (e.symm ▸ k))
  have il : i ≠ l := fun e => bd (h.symm.trans (e.symm ▸ t))
  have jl : j ≠ l := fun e => cd (k.symm.trans (e.symm ▸ t))
  omega

theorem closed (r : Realizes G s p c) (no : Clean G) (l) (h : close s l = true) : False := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have eq (i) (hi : i < l.length) : val l i = l[i] := by
    simp [val,List.getD,List.getElem?_eq_getElem hi]
  have small (i) (hi : i < l.length) : val l i < 128 := by
    rw [eq i hi];exact h.1.2 _ (List.getElem_mem hi)
  have diff (i j) (ij : i < j) (hj : j < l.length)
      (a : Old s (val l i)) (b : Old s (val l j)) : p (val l i) ≠ p (val l j) := by
    intro e
    have d := r.inj _ _ a b e
    have hi : i < l.length := by omega
    rw [eq i hi,eq j hj] at d
    exact List.pairwise_iff_getElem.mp h.1.1 i j hi hj ij d
  have t := h.2
  split at t
  next len =>
    have len : l.length = 5 := eq_of_beq len
    have e (i) (hi : i < 4) := r.adj _ _ (small (i+1) (by omega))
      (List.all_eq_true.mp t i (List.mem_range.mpr hi))
    have a := e 0 (by decide)
    have b := e 1 (by decide)
    have d := e 2 (by decide)
    have f := e 3 (by decide)
    exact star a.2.2 b.2.2 d.2.2 f.2.2
      (diff 1 2 (by decide) (by omega) a.2.1 b.2.1)
      (diff 1 3 (by decide) (by omega) a.2.1 d.2.1)
      (diff 1 4 (by decide) (by omega) a.2.1 f.2.1)
      (diff 2 3 (by decide) (by omega) b.2.1 d.2.1)
      (diff 2 4 (by decide) (by omega) b.2.1 f.2.1)
      (diff 3 4 (by decide) (by omega) d.2.1 f.2.1)
  next =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at t
    have pos : 0 < l.length := by omega
    have e (i) (hi : i < l.length) :=
      r.adj _ _ (small _ (Nat.mod_lt (i+1) pos)) (t.2 i hi)
    have cy : Cycle G l.length := by
      refine ⟨fun i => p (val l (i%l.length)), by simp,?_,?_⟩
      · intro i hi
        dsimp only;rw [Nat.mod_eq_of_lt hi];exact (e i hi).2.2
      intro i j ij hj
      have hi : i < l.length := by omega
      dsimp only;rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
      exact diff i j ij hj (e i hi).1 (e j hj).1
    rcases t.1 with (k|k)|k
    · rw [k] at cy;exact no.four cy
    · rw [k] at cy;exact no.eight cy
    · rw [k] at cy;exact no.sixteen cy

theorem sound (no : Clean G) {cap : Nat} (le : n ≤ cap) (lim : cap ≤ 50)
    (r : Realizes G s p c) (f : Nat) (tree : Tree) (h : check cap f s tree = true) : False := by
  induction f generalizing s p tree with
  | zero => contradiction
  | succ f ih =>
    cases tree with
    | sealed k t d =>
      simp only [check,Bool.and_eq_true,beq_iff_eq] at h
      have eq : s = t := by cases s; cases t; simp_all
      rw [eq] at r
      exact d (Nat.le_trans le (Nat.le_of_eq h.1.1.1)) no r
    | stop l => exact closed r no l h
    | split i a d cs =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
        Bool.or_eq_true,beq_iff_eq] at h
      rcases neighbour r (Nat.le_trans le lim) h.1.1 a d with ⟨j,oj,par,ja,jd,R⟩|⟨lt,q,R⟩
      · unfold Old at oj
        rw [par] at oj
        have t := h.1.2 (j/2) oj
        rw [show 2*(j/2)+other i=j by omega] at t
        exact ih R _ (t.resolve_left (by simp [ja,jd]))
      exact ih R _ (h.2.resolve_left (by omega))
theorem certify {k : Nat} (lim : k ≤ 50) (s : State) (f : Nat) (tree : Tree)
    (ok : check k f s tree = true) : Blocked k s :=
  fun le no r => sound no le lim r f tree ok
end Grow
