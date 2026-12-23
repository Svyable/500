import Base
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace K21

def Outside (F : List Nat) (z : Nat) := z < 2097152 ∧ z ∉ F

def Covers (g : Nat → Nat) (F : List Nat) (i : Nat) :=
  ∃ z, Outside F z ∧ g z = i

def Exact (g : Nat → Nat) (F : List Nat) :=
  (∀ x, Outside F x → g x < 4567) ∧
  ∀ x y, Outside F x → Outside F y → g x = g y → x = y

theorem packing {F : List Nat} (nd : F.Nodup) (lt : ∀ z ∈ F, z < 2097152)
    {g : Nat → Nat} (cov : ∀ i < 4567, Covers g F i) :
    F.length ≤ 2092585 ∧ (F.length = 2092585 → Exact g F) := by
  classical
  have h : ∀ i, ∃ z, i < 4567 → Outside F z ∧ g z = i := by
    intro i
    by_cases hi : i < 4567
    · obtain ⟨z,hz⟩ := cov i hi
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  let f := fun i => Classical.choose (h i)
  have hf : ∀ i, i < 4567 → Outside F (f i) ∧ g (f i) = i :=
    fun i => Classical.choose_spec (h i)
  let L := F ++ (List.range 4567).map f
  have dn : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd,nodup_map_on List.nodup_range ?_,?_⟩
    · intro a ha b hb e
      exact (hf a (List.mem_range.mp ha)).2.symm.trans
        ((congrArg g e).trans (hf b (List.mem_range.mp hb)).2)
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact fun e => (hf i (List.mem_range.mp hi)).1.2 (e ▸ ha)
  have sub : L ⊆ List.range 2097152 := by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with hh|hh
    · exact lt a hh
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
      exact (hf i (List.mem_range.mp hi)).1.1
  have len : L.length = F.length + 4567 := by simp only [L,List.length_append,List.length_map,List.length_range]
  have le := dn.length_le_of_subset sub
  rw [List.length_range] at le
  refine ⟨by omega, ?_⟩
  intro eq
  have full : ∀ x, Outside F x → g x < 4567 ∧ f (g x) = x := by
    intro x hx
    have mem : x ∈ L := by
      apply Classical.byContradiction
      intro hn
      have dn' := List.nodup_cons.mpr (And.intro hn dn)
      have sub' : x :: L ⊆ List.range 2097152 := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hh
        · exact List.mem_range.mpr hx.1
        · exact sub hh
      have hle := dn'.length_le_of_subset sub'
      rw [List.length_cons,List.length_range] at hle
      omega
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_left hx.2)
    rw [(hf i (List.mem_range.mp hi)).2]
    exact ⟨List.mem_range.mp hi,rfl⟩
  refine ⟨fun x hx => (full x hx).1,?_⟩
  intro x y hx hy e
  exact (full x hx).2.symm.trans ((congrArg f e).trans (full y hy).2)

structure Path where
  src : Nat
  dst : Nat
  mid : List Nat

def Path.ok (p : Path) (g : Nat → Nat) (i : Nat) : Bool :=
  decide (p.src < 2097152) && (g p.src == i) && (p.dst != 0) && chainB p.src p.mid p.dst

structure Row where
  a : Path
  b : Path
  c : Path
  d : Path
  e : Path

def Row.ok (r : Row) (g : Nat → Nat) (i : Nat) : Bool :=
  r.a.ok g i && r.b.ok g i && r.c.ok g i && r.d.ok g i && r.e.ok g i &&
  disjB r.a.dst r.b.dst && disjB r.a.dst r.c.dst && disjB r.a.dst r.d.dst &&
  disjB r.a.dst r.e.dst && disjB r.b.dst r.c.dst && disjB r.b.dst r.d.dst &&
  disjB r.b.dst r.e.dst && disjB r.c.dst r.d.dst && disjB r.c.dst r.e.dst && disjB r.d.dst r.e.dst

theorem row_sound {g : Nat → Nat} {i : Nat} {r : Row} {F : List Nat}
    (sh : Shifted F) (no : No5 F) (h : r.ok g i = true) : Covers g F i := by
  apply Classical.byContradiction
  intro hn
  have get : ∀ p : Path, p.ok g i = true → p.dst ∈ F ∧ p.dst ≠ 0 := by
    intro p hp
    simp only [Path.ok,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hp
    refine ⟨chainB_mem hp.2 sh ?_,hp.1.2⟩
    exact Classical.byContradiction fun h' => hn ⟨p.src,⟨hp.1.1.1,h'⟩,hp.1.1.2⟩
  simp only [Row.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,ab⟩,ac⟩,ad⟩,ae⟩,bc⟩,bd⟩,be⟩,cd⟩,ce⟩,de⟩ := h
  exact no _ _ _ _ _ (get _ a).1 (get _ b).1 (get _ c).1 (get _ d).1 (get _ e).1
    (disj_of_disjB ab) (disj_of_disjB ac) (disj_of_disjB ad) (disj_of_disjB ae)
    (disj_of_disjB bc) (disj_of_disjB bd) (disj_of_disjB be)
    (disj_of_disjB cd) (disj_of_disjB ce) (disj_of_disjB de)
    (ne_of_disj (disj_of_disjB ab) (get _ a).2)
    (ne_of_disj (disj_of_disjB ac) (get _ a).2)
    (ne_of_disj (disj_of_disjB ad) (get _ a).2)
    (ne_of_disj (disj_of_disjB ae) (get _ a).2)
    (ne_of_disj (disj_of_disjB bc) (get _ b).2)
    (ne_of_disj (disj_of_disjB bd) (get _ b).2)
    (ne_of_disj (disj_of_disjB be) (get _ b).2)
    (ne_of_disj (disj_of_disjB cd) (get _ c).2)
    (ne_of_disj (disj_of_disjB ce) (get _ c).2)
    (ne_of_disj (disj_of_disjB de) (get _ d).2)

def check (g : Nat → Nat) : Nat → List Row → Bool
  | _, [] => true
  | i, r :: rs => r.ok g i && check g (i+1) rs

theorem check_sound {g : Nat → Nat} {F : List Nat} (sh : Shifted F) (no : No5 F)
    (rs : List Row) (i : Nat) (h : check g i rs = true) :
    ∀ j, i ≤ j → j < i + rs.length → Covers g F j := by
  induction rs generalizing i with
  | nil => simp; intros; omega
  | cons r rs ih =>
    simp only [check,Bool.and_eq_true] at h
    intro j hj hj'
    rw [List.length_cons] at hj'
    by_cases e : j = i
    · subst j; exact row_sound sh no h.1
    · exact ih (i+1) h.2 j (by omega) (by omega)
end K21

namespace K21
def Minimal (x : Nat) := (x == 1 || x == 3 || x == 25 || x == 120)
def Banned (F : List Nat) := ∀ x, Minimal x = true → x ∉ F
def thin (g : Nat → Nat) : Nat → List Path → Bool
  | _, [] => true
  | i, p :: ps =>
    (g p.src == i) && decide (p.src < 2097152) &&
    decide (pcFast p.src + pcFast (p.src &&& 7) < 5) &&
    Minimal p.dst && chainB p.src p.mid p.dst && thin g (i+1) ps

def Small (g : Nat → Nat) (F : List Nat) (i : Nat) :=
  ∃ z, Outside F z ∧ g z = i ∧ wt z < 5

theorem thin_sound {g : Nat → Nat} {F : List Nat} (sh : Shifted F) (ban : Banned F)
    (rs : List Path) (i : Nat) (h : thin g i rs = true) :
    ∀ j, i ≤ j → j < i + rs.length → Small g F j := by
  induction rs generalizing i with
  | nil => simp; intros; omega
  | cons p ps ih =>
    simp only [thin,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hg,hl⟩,hw⟩,hm⟩,hc⟩,ht⟩ := h
    intro j hj hj'
    rw [List.length_cons] at hj'
    by_cases e : j = i
    · subst j
      refine ⟨p.src,⟨hl,fun hp => ban _ hm (chainB_mem hc sh hp)⟩,hg,?_⟩
      rw [pcFast_eq_pc hl, pcFast_eq_pc (Nat.lt_of_le_of_lt (Nat.and_le_left ..) hl)] at hw
      exact hw
    · exact ih (i+1) ht j (by omega) (by omega)

theorem forbid {F : List Nat} (sh : Shifted F) (no : No5 F) (r : Row)
    (ok : r.ok (fun _ => 0) 0 = true)
    (ha : r.a.src ∈ F) (hb : r.b.src ∈ F) (hc : r.c.src ∈ F)
    (hd : r.d.src ∈ F) (he : r.e.src ∈ F) : False := by
  let g := fun z => if z ∈ F then 0 else 1
  have h : r.ok g 0 = true := by
    simpa only [Row.ok,Path.ok,g,ite_eq_left ha,ite_eq_left hb,ite_eq_left hc,ite_eq_left hd,ite_eq_left he] using ok
  obtain ⟨z,hz,heq⟩ := row_sound sh no h
  simp [g,hz.2] at heq
end K21
