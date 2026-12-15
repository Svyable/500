/-!
# Singleton parity obstruction for mixed heavy-support multiplicities
No cyclicity or uniform complementarity. Every doubled support cancels
from even degree-zero, degree-one and degree-two incidence counts.
-/
namespace Atlas399.SingletonParity

abbrev Row (ι : Type) := ι → Bool

def cnt {α : Type} (L : List α) (p : α → Bool) : Nat :=
  (L.filter p).length

theorem cnt_split {α : Type} (L : List α) (p : α → Bool) :
    cnt L p + cnt L (fun a => !p a) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a <;> simp [cnt,h] at * <;> omega

theorem cnt_append {α : Type} (L M : List α) (p : α → Bool) :
    cnt (L ++ M) p = cnt L p + cnt M p := by
  simp [cnt,List.filter_append]

theorem cnt_filter {α : Type} (L : List α) (p q : α → Bool) :
    cnt (L.filter p) q = cnt L (fun a => q a && p a) := by
  simp [cnt,List.filter_filter]

def P1 {ι : Type} (L : List (Row ι)) : Prop :=
  L.length % 2 = 0 ∧ ∀ i, cnt L (fun w => w i) % 2 = 0

def P2 {ι : Type} (L : List (Row ι)) : Prop :=
  P1 L ∧ ∀ i j, cnt L (fun w => w i && w j) % 2 = 0

/-- Two distinct rows cannot have even incidence in every coordinate. -/
theorem two_not_p1 {ι : Type} {a b : Row ι} (h : a ≠ b) :
    ¬ P1 [a,b] := by
  intro hp
  apply h
  funext i
  have hc := hp.2 i
  cases ha : a i <;> cases hb : b i <;>
    simp [cnt,ha,hb] at hc <;> simp [ha,hb] at *

/-- Nonempty distinct rows of even size and even first moments number at least four. -/
theorem p1_min {ι : Type} (L : List (Row ι)) (hn : L.Nodup)
    (hp : P1 L) (hne : L ≠ []) : 4 ≤ L.length := by
  have hl := hp.1
  cases L with
  | nil => contradiction
  | cons a L =>
    cases L with
    | nil => simp at hl
    | cons b L =>
      cases L with
      | nil =>
        have hab : a ≠ b := by
          intro e
          subst b
          simp at hn
        exact False.elim (two_not_p1 hab hp)
      | cons c L =>
        simp only [List.length_cons] at hl ⊢
        omega

/-- A coordinate slice of a degree-two even incidence family has degree-one parity. -/
theorem slice_true {ι : Type} (L : List (Row ι)) (hp : P2 L) (i : ι) :
    P1 (L.filter fun w => w i) := by
  constructor
  · exact hp.1.2 i
  · intro j
    rw [cnt_filter]
    exact hp.2 j i

theorem slice_false {ι : Type} (L : List (Row ι)) (hp : P2 L) (i : ι) :
    P1 (L.filter fun w => !w i) := by
  constructor
  · have h := cnt_split L (fun w => w i)
    have h1 := hp.1.1
    have h2 := hp.1.2 i
    change cnt L (fun w => !w i) % 2 = 0
    omega
  · intro j
    have h := cnt_split (L.filter fun w => w j) (fun w => w i)
    rw [cnt_filter,cnt_filter] at h
    have h1 := hp.1.2 j
    have h2 := hp.2 i j
    rw [cnt_filter]
    have he : cnt L (fun w => w j && !w i) = cnt L (fun w => !w i && w j) := by
      congr 1
      funext w
      cases w i <;> cases w j <;> rfl
    rw [he]
    change cnt L (fun w => w i && w j) + cnt L (fun w => !w i && w j) =
      cnt L (fun w => w j) at h
    omega

/-- Distinct nonempty degree-two parity families contain at least eight rows.
This is the elementary degree-two Boolean parity minimum-distance argument. -/
theorem p2_min {ι : Type} (L : List (Row ι)) (hn : L.Nodup)
    (hp : P2 L) (hne : L ≠ []) : 8 ≤ L.length := by
  classical
  have h4 := p1_min L hn hp.1 hne
  obtain ⟨a,b,hab,ha,hb⟩ : ∃ a b, a ≠ b ∧ a ∈ L ∧ b ∈ L := by
    cases L with
    | nil => simp at h4
    | cons a L =>
      cases L with
      | nil => simp at h4
      | cons b L =>
        refine ⟨a,b,?_,by simp,by simp⟩
        intro e
        subst b
        simp at hn
  have hi : ∃ i, a i ≠ b i := by
    apply Classical.byContradiction
    intro h
    apply hab
    funext i
    apply Classical.byContradiction
    intro he
    exact h ⟨i,he⟩
  obtain ⟨i,hi⟩ := hi
  have hpos : (L.filter fun w => w i) ≠ [] := by
    intro h
    cases ha' : a i <;> cases hb' : b i
    · simp [ha',hb'] at hi
    · have hm : b ∈ L.filter (fun w => w i) := List.mem_filter.mpr ⟨hb,hb'⟩
      rw [h] at hm
      contradiction
    · have hm : a ∈ L.filter (fun w => w i) := List.mem_filter.mpr ⟨ha,ha'⟩
      rw [h] at hm
      contradiction
    · simp [ha',hb'] at hi
  have hneg : (L.filter fun w => !w i) ≠ [] := by
    intro h
    cases ha' : a i <;> cases hb' : b i
    · simp [ha',hb'] at hi
    · have hm : a ∈ L.filter (fun w => !w i) :=
        List.mem_filter.mpr ⟨ha,by simp [ha']⟩
      rw [h] at hm
      contradiction
    · have hm : b ∈ L.filter (fun w => !w i) :=
        List.mem_filter.mpr ⟨hb,by simp [hb']⟩
      rw [h] at hm
      contradiction
    · simp [ha',hb'] at hi
  have h1 := p1_min _ (List.filter_sublist.nodup hn) (slice_true L hp i) hpos
  have h2 := p1_min _ (List.filter_sublist.nodup hn) (slice_false L hp i) hneg
  have h := cnt_split L (fun w => w i)
  change 4 ≤ cnt L (fun w => w i) at h1
  change 4 ≤ cnt L (fun w => !w i) at h2
  omega

/-- Every actual doubled support cancels from all three degrees of parity. -/
theorem cancel_doubles {ι : Type} (S D : List (Row ι))
    (h : P2 (S ++ D ++ D)) : P2 S := by
  rcases h with ⟨⟨h0,h1⟩,h2⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [List.length_append] at h0
    omega
  · intro i
    have hi := h1 i
    simp only [cnt_append] at hi
    omega
  · intro i j
    have hij := h2 i j
    simp only [cnt_append] at hij
    omega

/-- Global singleton/double gap for any degree-two parity multiset. -/
theorem mixed_gap {ι : Type} (S D : List (Row ι)) (hs : S.Nodup)
    (h : P2 (S ++ D ++ D)) :
    S = [] ∨ 8 ≤ S.length := by
  by_cases he : S = []
  · exact Or.inl he
  · exact Or.inr (p2_min S hs (cancel_doubles S D h) he)

/-- At size 40, 17,18,19 doubled groups are impossible.
Either all 20 groups are doubled, or at most 16 doubled groups. -/
theorem forty_gap {ι : Type} (S D : List (Row ι)) (hs : S.Nodup)
    (h : P2 (S ++ D ++ D)) (hlen : S.length + 2 * D.length = 40) :
    D.length ≤ 16 ∨ (D.length = 20 ∧ S = []) := by
  rcases mixed_gap S D hs h with he | h8
  · right
    refine ⟨?_,he⟩
    rw [he] at hlen
    simp at hlen
    omega
  · left
    omega

section MoreParity
variable {ι : Type}

theorem cnt_map {α β : Type} (L : List α) (f : α → β) (p : β → Bool) :
    cnt (L.map f) p = cnt L (fun a => p (f a)) := by
  simp [cnt,List.filter_map,Function.comp_def]

theorem cnt_xor {α : Type} (L : List α) (p q : α → Bool) :
    cnt L (fun a => p a != q a) + 2 * cnt L (fun a => p a && q a) =
      cnt L p + cnt L q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hp : p a <;> cases hq : q a <;> simp [cnt,hp,hq] at * <;> omega

def even {α : Type} (L : List α) (p : α → Bool) : Prop := cnt L p % 2 = 0

theorem even_xor {α : Type} (L : List α) (p q : α → Bool)
    (hp : even L p) (hq : even L q) : even L (fun a => p a != q a) := by
  have h := cnt_xor L p q
  unfold even at *
  omega

def orth {α : Type} (L : List α) (p q : α → Bool) : Prop :=
  even L (fun a => p a && q a)

theorem orth_xor_left {α : Type} (L : List α) (p q r : α → Bool)
    (hp : orth L p r) (hq : orth L q r) :
    orth L (fun a => p a != q a) r := by
  have he : (fun a => (p a != q a) && r a) = (fun a => (p a && r a) != (q a && r a)) := by
    funext a
    cases p a <;> cases q a <;> cases r a <;> decide
  unfold orth at *
  rw [he]
  exact even_xor L _ _ hp hq

theorem orth_xor_right {α : Type} (L : List α) (p q r : α → Bool)
    (hq : orth L p q) (hr : orth L p r) :
    orth L p (fun a => q a != r a) := by
  have he : (fun a => p a && (q a != r a)) = (fun a => (p a && q a) != (p a && r a)) := by
    funext a
    cases p a <;> cases q a <;> cases r a <;> decide
  unfold orth at *
  rw [he]
  exact even_xor L _ _ hq hr

/-- Project along a binary direction v with pivot j. -/
def project (j : ι) (v w : Row ι) : Row ι := fun i => w i != (w j && v i)

theorem project_parity (L : List (Row ι)) (h : P2 L) (j : ι) (v : Row ι) :
    P2 (L.map (project j v)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa using h.1.1
  · intro i
    rw [cnt_map]
    change cnt L (fun w => w i != (w j && v i)) % 2 = 0
    cases hi : v i
    · simpa [hi] using h.1.2 i
    · simpa [hi,even] using even_xor L (fun w => w i) (fun w => w j)
        (h.1.2 i) (h.1.2 j)
  · intro i k
    rw [cnt_map]
    change orth L (fun w => w i != (w j && v i)) (fun w => w k != (w j && v k))
    have hh (a b : ι) : orth L (fun w => w a) (fun w => w b) := h.2 a b
    cases hi : v i <;> cases hk : v k
    · simpa [hi,hk] using hh i k
    · simpa [hi,hk] using orth_xor_right L (fun w => w i) (fun w => w k) (fun w => w j)
        (hh i k) (hh i j)
    · simpa [hi,hk] using orth_xor_left L (fun w => w i) (fun w => w j) (fun w => w k)
        (hh i k) (hh j k)
    · simpa [hi,hk] using orth_xor_right L (fun w => w i != w j) (fun w => w k) (fun w => w j)
        (orth_xor_left L _ _ _ (hh i k) (hh j k))
        (orth_xor_left L _ _ _ (hh i j) (hh j j))

theorem p2_perm {L M : List (Row ι)} (h : L.Perm M) (hp : P2 L) : P2 M := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← h.length_eq]
    exact hp.1.1
  · intro i
    have hh := (h.filter (fun w => w i)).length_eq
    change cnt L (fun w => w i) = cnt M (fun w => w i) at hh
    rw [← hh]
    exact hp.1.2 i
  · intro i j
    have hh := (h.filter (fun w => w i && w j)).length_eq
    change cnt L (fun w => w i && w j) = cnt M (fun w => w i && w j) at hh
    rw [← hh]
    exact hp.2 i j

theorem p2_cancel_pair (a : Row ι) (L : List (Row ι)) (h : P2 (a :: a :: L)) : P2 L := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hh := h.1.1
    simp only [List.length_cons] at hh
    omega
  · intro i
    have hh := h.1.2 i
    cases hi : a i <;> simp [cnt,hi] at hh <;> unfold cnt <;> omega
  · intro i j
    have hh := h.2 i j
    cases hi : a i <;> cases hj : a j <;> simp [cnt,hi,hj] at hh <;> unfold cnt <;> omega

theorem partition_perm {α : Type} (L : List α) (p : α → Bool) :
    L.Perm (L.filter p ++ L.filter (fun a => !p a)) := by
  induction L with
  | nil => exact List.Perm.nil
  | cons a L ih =>
    cases h : p a
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons,h,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,List.cons_append]
      exact ih.cons a

theorem repeat_perm {α : Type} [DecidableEq α] (L : List α) (hn : ¬ L.Nodup) :
    ∃ a M, L.Perm (a :: a :: M) := by
  induction L with
  | nil => simp at hn
  | cons a L ih =>
    by_cases ha : a ∈ L
    · exact ⟨a,L.erase a,(List.perm_cons_erase ha).cons a⟩
    · have hL : ¬ L.Nodup := by
        intro h
        exact hn (List.nodup_cons.mpr ⟨ha,h⟩)
      obtain ⟨b,M,hM⟩ := ih hL
      refine ⟨b,a::M,?_⟩
      exact (hM.cons a).trans ((List.Perm.swap b a (b::M)).trans ((List.Perm.swap b a M).cons b))

theorem small_even_counts [DecidableEq (Row ι)] (L : List (Row ι))
    (hlen : L.length ≤ 6) (hp : P2 L) :
    ∀ a, L.count a % 2 = 0 := by
  by_cases hnil : L = []
  · subst L
    intro a
    rfl
  by_cases hn : L.Nodup
  · have h8 := p2_min L hn hp hnil
    omega
  obtain ⟨a,M,hM⟩ := repeat_perm L hn
  have hlen' := hM.length_eq
  simp only [List.length_cons] at hlen'
  have hm : M.length ≤ 6 := by omega
  have hp' := p2_cancel_pair a M (p2_perm hM hp)
  have hind := small_even_counts M hm hp'
  intro b
  rw [hM.count_eq b]
  by_cases he : a = b
  · subst b
    simp only [List.count_cons,beq_self_eq_true,ite_true]
    have := hind a
    omega
  · simp only [List.count_cons,beq_iff_eq,he,ite_false,Nat.add_zero]
    exact hind b
termination_by L.length
decreasing_by
  simp only [List.length_cons] at *
  omega

end MoreParity

section TenGap
variable {ι : Type}

/-- Every nonempty, distinct parity family with at least two rows has a
    coordinate taking both values. -/
theorem split_exists (L : List (Row ι)) (hn : L.Nodup) (hlen : 2 ≤ L.length) :
    ∃ i, (L.filter (fun w => w i)) ≠ [] ∧ (L.filter (fun w => !w i)) ≠ [] := by
  classical
  cases L with
  | nil => simp at hlen
  | cons a T =>
    cases T with
    | nil => simp at hlen
    | cons b T =>
      have hab : a ≠ b := by
        intro he
        subst b
        simp at hn
      have hi : ∃ i, a i ≠ b i := by
        apply Classical.byContradiction
        intro h
        apply hab
        funext i
        apply Classical.byContradiction
        intro he
        exact h ⟨i,he⟩
      obtain ⟨i,hi⟩ := hi
      refine ⟨i,?_,?_⟩
      all_goals
        cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢

theorem list_four {α : Type} (P : List α) (h : P.length = 4) :
    ∃ a b c d, P = [a,b,c,d] := by
  cases P with
  | nil => simp at h
  | cons a P =>
    cases P with
    | nil => simp at h
    | cons b P =>
      cases P with
      | nil => simp at h
      | cons c P =>
        cases P with
        | nil => simp at h
        | cons d P =>
          have he : P = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [List.length_cons] at h
            omega
          subst P
          exact ⟨a,b,c,d,rfl⟩

/-- A four-point even first-moment slice is a binary parallelogram. -/
theorem four_xor (a b c d : Row ι) (hp : P1 [a,b,c,d]) (i : ι) :
    (a i != b i) = (c i != d i) := by
  have h := hp.2 i
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;>
    simp [cnt,ha,hb,hc,hd] at h ⊢

theorem project_equal (j : ι) (v a b : Row ι) (hd : a j ≠ b j)
    (hv : ∀ i, v i = (a i != b i)) : project j v a = project j v b := by
  funext i
  unfold project
  rw [hv i]
  cases ha : a j <;> cases hb : b j <;> cases hc : a i <;> cases he : b i <;>
    simp_all

theorem project_inj_same (j : ι) (v a b : Row ι) (hj : a j = b j)
    (h : project j v a = project j v b) : a = b := by
  funext i
  have he := congrFun h i
  unfold project at he
  rw [hj] at he
  cases ha : a i <;> cases hb : b i <;> cases hc : b j <;> cases hd : v i <;>
    simp [ha,hb,hc,hd] at he ⊢

theorem map_nodup_on {α β : Type} (L : List α) (f : α → β) (hn : L.Nodup)
    (hi : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a T ih =>
    rw [List.map_cons,List.nodup_cons]
    have h := List.nodup_cons.mp hn
    constructor
    · intro he
      obtain ⟨b,hb,heq⟩ := List.mem_map.mp he
      have hba := hi b (by simp [hb]) a (by simp) heq
      exact h.1 (hba ▸ hb)
    · exact ih h.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))

/-- If an even-size distinct family projects to entirely even fibers,
    its two pivot slices have equal cardinality. -/
theorem even_fibers_equal [DecidableEq (Row ι)] (L : List (Row ι)) (hn : L.Nodup)
    (j : ι) (v : Row ι)
    (he : ∀ a, (L.map (project j v)).count a % 2 = 0) :
    (L.filter (fun w => w j)).length = (L.filter (fun w => !w j)).length := by
  let T := L.filter (fun w => w j)
  let F := L.filter (fun w => !w j)
  let A := T.map (project j v)
  let B := F.map (project j v)
  have ha : A.Nodup := by
    apply map_nodup_on T _ (List.filter_sublist.nodup hn)
    intro a ha b hb h
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    exact project_inj_same j v a b (h1.trans h2.symm) h
  have hb : B.Nodup := by
    apply map_nodup_on F _ (List.filter_sublist.nodup hn)
    intro a ha b hb h
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    have h1' : a j = false := by simpa using h1
    have h2' : b j = false := by simpa using h2
    exact project_inj_same j v a b (h1'.trans h2'.symm) h
  have hperm : (L.map (project j v)).Perm (A ++ B) := by
    simpa only [List.map_append] using (partition_perm L (fun w => w j)).map (project j v)
  have hab : A.Perm B := by
    apply List.perm_iff_count.mpr
    intro x
    have hx := he x
    rw [hperm.count_eq x,List.count_append] at hx
    have hA : A.count x ≤ 1 := by rw [ha.count]; split <;> omega
    have hB : B.count x ≤ 1 := by rw [hb.count]; split <;> omega
    omega
  have hl := hab.length_eq
  simpa [A,B,T,F] using hl

/-- Weight ten is also impossible for a distinct degree-two parity family.
A four-point slice supplies two colliding pairs in a projection. The
remaining six projected rows have even multiplicities. The two pivot
slices would therefore have equal size five, violating their parity. -/
theorem p2_not_ten (L : List (Row ι)) (hn : L.Nodup) (hp : P2 L) :
    L.length ≠ 10 := by
  classical
  intro h10
  obtain ⟨i,ht,hf⟩ := split_exists L hn (by omega)
  let T := L.filter (fun w => w i)
  let F := L.filter (fun w => !w i)
  have hT : P1 T := slice_true L hp i
  have hF : P1 F := slice_false L hp i
  have hTn : T.Nodup := List.filter_sublist.nodup hn
  have hFn : F.Nodup := List.filter_sublist.nodup hn
  have hT4 := p1_min T hTn hT ht
  have hF4 := p1_min F hFn hF hf
  have hTe := hT.1
  have hFe := hF.1
  have hsum : T.length + F.length = 10 := (cnt_split L (fun w => w i)).trans h10
  obtain ⟨P,Q,hP4,hQ6,hPn,hP1,hperm⟩ :
      ∃ P Q : List (Row ι), P.length = 4 ∧ Q.length = 6 ∧
        P.Nodup ∧ P1 P ∧ L.Perm (P ++ Q) := by
    by_cases h : T.length = 4
    · exact ⟨T,F,h,by omega,hTn,hT,partition_perm L _⟩
    · exact ⟨F,T,by omega,by omega,hFn,hF,(partition_perm L _).trans List.perm_append_comm⟩
  obtain ⟨a,b,c,d,heq⟩ := list_four P hP4
  subst P
  have hab : a ≠ b := by
    intro h
    subst b
    simp at hPn
  have hj : ∃ j, a j ≠ b j := by
    apply Classical.byContradiction
    intro h
    apply hab
    funext j
    apply Classical.byContradiction
    intro he
    exact h ⟨j,he⟩
  obtain ⟨j,hj⟩ := hj
  let v : Row ι := fun k => a k != b k
  have hv (k : ι) : v k = (c k != d k) := four_xor a b c d hP1 k
  have hcd : c j ≠ d j := by
    intro h
    have h' := hv j
    simp [v,h] at h'
    exact hj h'
  have habp := project_equal j v a b hj (fun _ => rfl)
  have hcdp := project_equal j v c d hcd hv
  have hperm' : (L.map (project j v)).Perm
      (project j v a :: project j v a :: project j v c :: project j v c :: Q.map (project j v)) := by
    simpa only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,← habp,← hcdp]
      using hperm.map (project j v)
  have hp' := p2_perm hperm' (project_parity L hp j v)
  have hQ := p2_cancel_pair _ _ (p2_cancel_pair _ _ hp')
  have hQe := small_even_counts (Q.map (project j v)) (by simp [hQ6]) hQ
  have hL : ∀ x, (L.map (project j v)).count x % 2 = 0 := by
    intro x
    rw [hperm'.count_eq x]
    have he := hQe x
    simp only [List.count_cons]
    omega
  have hEq := even_fibers_equal L hn j v hL
  have hSpl := cnt_split L (fun w => w j)
  have hEven := hp.1.2 j
  change cnt L (fun w => w j) = cnt L (fun w => !w j) at hEq
  omega

theorem forty_gap_refined (S D : List (Row ι)) (hs : S.Nodup)
    (h : P2 (S ++ D ++ D)) (hlen : S.length + 2 * D.length = 40) :
    D.length ≤ 14 ∨ D.length = 16 ∨ (D.length = 20 ∧ S = []) := by
  have hgap := forty_gap S D hs h hlen
  have hnot := p2_not_ten S hs (cancel_doubles S D h)
  rcases hgap with h16 | h20
  · have hne : D.length ≠ 15 := by
      intro hd
      apply hnot
      omega
    by_cases h14 : D.length ≤ 14
    · exact Or.inl h14
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr h20)

end TenGap

section ActualSupport

variable {ι : Type}

/-- The parity hypotheses follow directly from the size-40 heavy moments
    (14 words per coordinate, four per distinct coordinate pair). -/
theorem forty_moments_p2 (L : List (Row ι)) (hsize : L.length = 40)
    (hcol : ∀ i, cnt L (fun w => w i) = 14)
    (hpair : ∀ i j, i ≠ j → cnt L (fun w => w i && w j) = 4) : P2 L := by
  classical
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro i
    rw [hcol]
  · intro i j
    by_cases he : i = j
    · subst j
      have heq : (fun w : Row ι => w i && w i) = (fun w => w i) := by
        funext w
        cases w i <;> rfl
      rw [heq,hcol]
    · rw [hpair i j he]

/-- A concrete heavy-support multiset for size 40 can be supplied in
    any list order. Only the singles need be distinct for this exclusion. -/
theorem forty_actual_moments (L S D : List (Row ι)) (hs : S.Nodup)
    (hperm : L.Perm (S ++ D ++ D)) (hsize : L.length = 40)
    (hcol : ∀ i, cnt L (fun w => w i) = 14)
    (hpair : ∀ i j, i ≠ j → cnt L (fun w => w i && w j) = 4) :
    D.length ≤ 14 ∨ D.length = 16 ∨ (D.length = 20 ∧ S = []) := by
  have hp := p2_perm hperm (forty_moments_p2 L hsize hcol hpair)
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  exact forty_gap_refined S D hs hp (by omega)

end ActualSupport

end Atlas399.SingletonParity

#print axioms Atlas399.SingletonParity.p1_min
#print axioms Atlas399.SingletonParity.p2_min
#print axioms Atlas399.SingletonParity.cancel_doubles
#print axioms Atlas399.SingletonParity.mixed_gap
#print axioms Atlas399.SingletonParity.forty_gap


#print axioms Atlas399.SingletonParity.project_parity
#print axioms Atlas399.SingletonParity.small_even_counts
#print axioms Atlas399.SingletonParity.p2_not_ten
#print axioms Atlas399.SingletonParity.forty_gap_refined

#print axioms Atlas399.SingletonParity.forty_actual_moments
