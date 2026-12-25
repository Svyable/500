import RingCycle

namespace Eight.Ring
variable {t m : Nat} {H : Graph m} {u v : V m}

def openCycle (H : Graph m) (u v : V m) (k : Nat) : Prop :=
  ∃ p : Nat → V m, p 0=p k ∧
    (∀ i, i<k → H.E (p i) (p (i+1)) ∧
      ¬ (p i=u ∧ p (i+1)=v) ∧ ¬ (p i=v ∧ p (i+1)=u)) ∧
    ∀ i j, i<j → j<k → p i≠p j

theorem internal_cycle {p : Nat → R t m} {k : Nat} (ht : 2≤t) (hne : u≠v)
    (h : RCycle H u v p k) (same : ∀ i, i<k → (p i).1=(p (i+1)).1) :
    openCycle H u v k := by
  have const (i : Nat) (hi : i≤k) : (p i).1=(p 0).1 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (same i (by omega)).symm.trans (ih (by omega))
  refine ⟨fun i => (p i).2,congrArg Prod.snd h.closed,?_,?_⟩
  · intro i hi
    exact ⟨(h.adj i hi).1,edge_same ht hne (h.adj i hi) (same i hi)⟩
  · intro i j ij hj eq
    exact h.inj i j ij hj (Prod.ext ((const i (by omega)).trans (const j (by omega)).symm) eq)

theorem cycle_dichotomy {hm : 0<m} {hne : u≠v} {k : Nat}
    (ht : 2≤t) (hk : 3≤k) (cy : Cycle (graph (t:=t) hm H u v hne) k) :
    openCycle H u v k ∨
      ∃ lens : List Nat, lens.length=t ∧ lens.sum=k ∧ ∀ a∈lens, rootLen H u v a := by
  obtain ⟨p,h⟩ := unpack_cycle cy
  by_cases hc : ∃ i, i<k ∧ (p i).1≠(p (i+1)).1
  · exact .inr (exact_cross_sum hk ht hne h hc)
  · apply Or.inl
    apply internal_cycle ht hne h
    intro i hi
    apply Classical.byContradiction
    intro hn
    exact hc ⟨i,hi,hn⟩

/-- The precise forbidden-sumset adapter: one needs the actual rooted
length spectrum, not just its minimum. -/
theorem clear_if_sumset {hm : 0<m} {hne : u≠v} {k : Nat}
    (ht : 2≤t) (hk : 3≤k) (internal : ¬ openCycle H u v k)
    (no : ∀ lens : List Nat, lens.length=t → (∀ a∈lens, rootLen H u v a) → lens.sum≠k) :
    ¬ Cycle (graph (t:=t) hm H u v hne) k := by
  intro cy
  rcases cycle_dichotomy ht hk cy with hc|hc
  · exact internal hc
  · obtain ⟨lens,hlen,hs,hr⟩ := hc
    exact no lens hlen hr hs

theorem sum_min {lens : List Nat} {ell : Nat} (h : ∀ a∈lens, ell≤a) :
    lens.length*ell≤lens.sum := by
  induction lens with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Minimum-root-length specialization, convenient for numeric search cuts. -/
theorem clear_if_min {hm : 0<m} {hne : u≠v} {k ell : Nat}
    (ht : 2≤t) (hk : 3≤k) (internal : ¬ openCycle H u v k)
    (minroot : ∀ a, rootLen H u v a → ell≤a) (gap : k<t*ell) :
    ¬ Cycle (graph (t:=t) hm H u v hne) k := by
  apply clear_if_sumset ht hk internal
  intro lens hlen hr hs
  have h := sum_min (fun a ha => minroot a (hr a ha))
  rw [hlen,hs] at h
  omega

/-- The donor interface is verbatim Grow.order102; to avoid rebuilding
192 shards it is supplied as an explicit theorem parameter. -/
def Order102 : Prop :=
  ∀ {n : Nat} (G : Graph n), 0<n → ¬ Cycle G 4 → ¬ Cycle G 8 →
    ¬ Cycle G 16 → 102≤2*n

theorem order_cut {hm : 0<m} {hne : u≠v} {ell : Nat}
    (ord : Order102) (ht : 2≤t)
    (h4 : ¬ openCycle H u v 4) (h8 : ¬ openCycle H u v 8)
    (h16 : ¬ openCycle H u v 16)
    (minroot : ∀ a, rootLen H u v a → ell≤a) (gap : 16<t*ell) :
    102≤2*(t*m) := by
  exact ord (graph hm H u v hne) (Nat.mul_pos (by omega) hm)
    (clear_if_min ht (by decide) h4 minroot (by omega))
    (clear_if_min ht (by decide) h8 minroot (by omega))
    (clear_if_min ht (by decide) h16 minroot gap)

theorem cut22 {hm : 0<m} {hne : u≠v}
    (ord : Order102) (h4 : ¬ openCycle H u v 4)
    (h8 : ¬ openCycle H u v 8) (h16 : ¬ openCycle H u v 16)
    (minroot : ∀ a, rootLen H u v a → 4≤a) : 22≤2*m := by
  have b := order_cut (t:=5) (hm:=hm) (hne:=hne) ord (by decide) h4 h8 h16 minroot (by decide)
  omega

theorem cut34 {hm : 0<m} {hne : u≠v}
    (ord : Order102) (h4 : ¬ openCycle H u v 4)
    (h8 : ¬ openCycle H u v 8) (h16 : ¬ openCycle H u v 16)
    (minroot : ∀ a, rootLen H u v a → 6≤a) : 34≤2*m := by
  have b := order_cut (t:=3) (hm:=hm) (hne:=hne) ord (by decide) h4 h8 h16 minroot (by decide)
  omega

theorem cut52 {hm : 0<m} {hne : u≠v}
    (ord : Order102) (h4 : ¬ openCycle H u v 4)
    (h8 : ¬ openCycle H u v 8) (h16 : ¬ openCycle H u v 16)
    (minroot : ∀ a, rootLen H u v a → 10≤a) : 52≤2*m := by
  have b := order_cut (t:=2) (hm:=hm) (hne:=hne) ord (by decide) h4 h8 h16 minroot (by decide)
  omega

/-- Odd number of root lengths all congruent to 2 mod 4 excludes every
multiple of four, even if their minimum is small. -/
theorem sum_mod4 {lens : List Nat} (h : ∀ a∈lens, a%4=2) :
    lens.sum%4=(2*lens.length)%4 := by
  induction lens with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem odd_sumset {lens : List Nat} (hl : lens.length%2=1)
    (h : ∀ a∈lens, a%4=2) : lens.sum%4=2 := by
  rw [sum_mod4 h]
  omega

theorem residue_cut34 {hm : 0<m} {hne : u≠v}
    (ord : Order102) (h4 : ¬ openCycle H u v 4)
    (h8 : ¬ openCycle H u v 8) (h16 : ¬ openCycle H u v 16)
    (rootmod : ∀ a, rootLen H u v a → a%4=2) : 34≤2*m := by
  have no (k : Nat) (hk : 3≤k) (hmod : k%4=0) (hi : ¬ openCycle H u v k) :
      ¬ Cycle (graph (t:=3) hm H u v hne) k := by
    apply clear_if_sumset (by decide) hk hi
    intro lens hlen hr hs
    have h := odd_sumset (by rw [hlen] : lens.length%2=1) (fun a ha => rootmod a (hr a ha))
    rw [hs,hmod] at h
    omega
  have b := ord (graph (t:=3) hm H u v hne) (Nat.mul_pos (by decide) hm)
    (no 4 (by decide) (by decide) h4) (no 8 (by decide) (by decide) h8) (no 16 (by decide) (by decide) h16)
  omega


theorem single_copy_eq (i j : Fin 1) : i=j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem closure_root {k : Nat} (hk : 3≤k) (hne : u≠v)
    (hc : Cycle H k) (no : ¬ openCycle H u v k) : rootLen H u v k := by
  obtain ⟨p,hclosed,hadj,hinj⟩ := hc
  have has : ∃ i, i<k ∧ ((p i=u ∧ p (i+1)=v) ∨ (p i=v ∧ p (i+1)=u)) := by
    apply Classical.byContradiction
    intro hn
    apply no
    refine ⟨p,hclosed,?_,hinj⟩
    intro i hi
    exact ⟨hadj i hi,fun h => hn ⟨i,hi,.inl h⟩,fun h => hn ⟨i,hi,.inr h⟩⟩
  let q : Nat → R 1 m := fun i => (0,p i)
  have hq : RCycle H u v q k := by
    refine ⟨?_,?_,?_⟩
    · exact Prod.ext rfl hclosed
    · intro i hi
      refine ⟨hadj i hi,?_⟩
      exact Prod.ext (single_copy_eq _ _) rfl
    · intro i j ij hj eq
      exact hinj i j ij hj (congrArg Prod.snd eq)
  have start {q : Nat → R 1 m} (h : RCycle H u v q k) {i : Nat} (hi : i<k)
      (hv : (q i).2=v) (hu : (q (i+1)).2=u) :
      ∃ r : Nat → R 1 m, RCycle H u v r k ∧ (r 0).2=u ∧ (r (k-1)).2=v := by
    by_cases ht : i+1=k
    · rw [ht,←h.closed] at hu
      rw [show i=k-1 by omega] at hv
      exact ⟨q,h,hu,hv⟩
    let r := rot q k (i+1)
    have r0 : r 0=q (i+1) := by simp [r,rot,show 0<k-(i+1) by omega]
    have rlast : r (k-1)=q i := by
      simp [r,rot,show ¬ k-1<k-(i+1) by omega,show k-1-(k-(i+1))=i by omega]
    exact ⟨r,h.rotate (by omega),by rw [r0];exact hu,by rw [rlast];exact hv⟩
  obtain ⟨i,hi,hit⟩ := has
  have rooted : ∃ r : Nat → R 1 m, RCycle H u v r k ∧ (r 0).2=u ∧ (r (k-1)).2=v := by
    rcases hit with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hj : k-(i+1)<k := by omega
      have eq : k-(k-(i+1))=i+1 := by omega
      have eq' : k-(k-(i+1)+1)=i := by omega
      apply start (hq.reverse hne) hj
      · change p (k-(k-(i+1)))=v
        rwa [eq]
      · change p (k-(k-(i+1)+1))=u
        rwa [eq']
    · exact start hq hi ha hb
  obtain ⟨r,hr,h0,hl⟩ := rooted
  have inj (i j : Nat) (hij : i<j) (hj : j<k) : (r i).2≠(r j).2 :=
    fun eq => hr.inj i j hij hj (Prod.ext (single_copy_eq _ _) eq)
  refine ⟨by omega,fun i => (r i).2,h0,hl,⟨fun i hi => (hr.adj i (by omega)).1,inj⟩,?_⟩
  intro i hi
  constructor
  · intro e
    have i0 : i=0 := by
      by_cases h : i=0
      · exact h
      exact False.elim (inj 0 i (by omega) (by omega) (h0.trans e.1.symm))
    have iend : i+1=k-1 := by
      by_cases h : i+1=k-1
      · exact h
      exact False.elim (inj (i+1) (k-1) (by omega) (by omega) (e.2.trans hl.symm))
    omega
  · intro e
    exact inj i (k-1) (by omega) (by omega) (e.1.trans hl.symm)

theorem small_side_has_power {hm : 0<m} {hne : u≠v} (ord : Order102)
    (small : 2*m<102) (h4 : ¬ openCycle H u v 4)
    (h8 : ¬ openCycle H u v 8) (h16 : ¬ openCycle H u v 16) :
    rootLen H u v 4 ∨ rootLen H u v 8 ∨ rootLen H u v 16 := by
  by_cases a : Cycle H 4
  · exact .inl (closure_root (by decide) hne a h4)
  by_cases b : Cycle H 8
  · exact .inr (.inl (closure_root (by decide) hne b h8))
  by_cases c : Cycle H 16
  · exact .inr (.inr (closure_root (by decide) hne c h16))
  exact False.elim (by have z := ord H hm a b c; omega)


theorem root_even {a : Nat} (uv : H.E u v) (h : rootLen H u v a) : a%2=0 := by
  obtain ⟨ha,p,h0,hl,hp,_⟩ := h
  have par (i : Nat) (hi : i<a) : (p i).1=if i%2=0 then u.1 else !u.1 := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rw [H.side (hp.adj i hi),ih (by omega)]
      split <;> split <;> first | omega | simp
  have hlast := par (a-1) (by omega)
  rw [hl,H.side uv] at hlast
  split at hlast
  · cases h : u.1 <;> simp [h] at hlast
  · omega

theorem root_ge4 {a : Nat} (uv : H.E u v) (h : rootLen H u v a) : 4≤a := by
  have even := root_even uv h
  obtain ⟨ha,p,h0,hl,_,havoid⟩ := h
  have ne : a≠2 := by
    intro eq
    subst a
    have h := (havoid 0 (by decide)).1
    exact h ⟨h0,hl⟩
  omega

theorem root_ge6 {a : Nat} (uv : H.E u v) (no4 : ¬ rootLen H u v 4)
    (h : rootLen H u v a) : 6≤a := by
  have even := root_even uv h
  have lower := root_ge4 uv h
  have ne : a≠4 := fun e => no4 (e ▸ h)
  omega

theorem root_ge10 {a : Nat} (uv : H.E u v) (no4 : ¬ rootLen H u v 4)
    (no6 : ¬ rootLen H u v 6) (no8 : ¬ rootLen H u v 8)
    (h : rootLen H u v a) : 10≤a := by
  have even := root_even uv h
  have lower := root_ge4 uv h
  have ne4 : a≠4 := fun e => no4 (e ▸ h)
  have ne6 : a≠6 := fun e => no6 (e ▸ h)
  have ne8 : a≠8 := fun e => no8 (e ▸ h)
  omega

/-- Actual cut-side embedding. Only nonvirtual edges of the closed side
must survive in the ambient graph. -/
structure OpenEmbedding {n : Nat} (H : Graph m) (u v : V m) (G : Graph n)
    (side : V n → Bool) (b : Bool) where
  emb : V m → V n
  inj : ∀ x y, emb x=emb y → x=y
  stays : ∀ x, side (emb x)=b
  edge : ∀ x y, H.E x y → ¬ (x=u ∧ y=v) → ¬ (x=v ∧ y=u) → G.E (emb x) (emb y)

theorem lift_root {n k : Nat} {G : Graph n} {side : V n → Bool} {b : Bool}
    (e : OpenEmbedding H u v G side b) (h : rootLen H u v k) :
    Cut.Spectrum G side b (e.emb u) (e.emb v) k := by
  obtain ⟨hk,p,h0,hl,hp,ha⟩ := h
  refine ⟨hk,fun i => e.emb (p i),congrArg e.emb h0,congrArg e.emb hl,⟨?_,?_⟩,?_⟩
  · intro i hi
    exact e.edge _ _ (hp.adj i hi) (ha i hi).1 (ha i hi).2
  · intro i j ij hj eq
    exact hp.inj i j ij hj (e.inj _ _ eq)
  · intro i _
    exact e.stays _

theorem lift_open_cycle {n k : Nat} {G : Graph n} {side : V n → Bool} {b : Bool}
    (e : OpenEmbedding H u v G side b) (h : openCycle H u v k) : Cycle G k := by
  obtain ⟨p,hc,ha,hi⟩ := h
  refine ⟨fun i => e.emb (p i),congrArg e.emb hc,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := ha i hi
    exact e.edge _ _ h₁ h₂ h₃
  · intro i j ij hj eq
    exact hi i j ij hj (e.inj _ _ eq)

/-- A genuine two-side closure model in an ambient counterexample of
order at most 110. Both sides must have at least 22 vertices, and one
must contain a virtual root cycle of length 4 or 8. To use this on an
abstract two-edge cut, the side closures and their embeddings must be
supplied (in particular, adjacency/parallel-edge issues cannot be ignored). -/
theorem small_two_cut {n m₁ m₂ : Nat} {G : Graph n} {H₁ : Graph m₁} {H₂ : Graph m₂}
    {u₁ v₁ : V m₁} {u₂ v₂ : V m₂} {side : V n → Bool}
    (ord : Order102) (hm₁ : 0<m₁) (hm₂ : 0<m₂)
    (uv₁ : H₁.E u₁ v₁) (uv₂ : H₂.E u₂ v₂)
    (ne₁ : u₁≠v₁) (ne₂ : u₂≠v₂)
    (L : OpenEmbedding H₁ u₁ v₁ G side false)
    (R : OpenEmbedding H₂ u₂ v₂ G side true)
    (cross₁ : G.E (L.emb v₁) (R.emb u₂)) (cross₂ : G.E (R.emb v₂) (L.emb u₁))
    (size : m₁+m₂=n) (small : 2*n≤110)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) (h32 : ¬ Cycle G 32) :
    22≤2*m₁ ∧ 22≤2*m₂ ∧
      (rootLen H₁ u₁ v₁ 4 ∨ rootLen H₁ u₁ v₁ 8 ∨
        rootLen H₂ u₂ v₂ 4 ∨ rootLen H₂ u₂ v₂ 8) := by
  have L4 : ¬ openCycle H₁ u₁ v₁ 4 := fun h => h4 (lift_open_cycle L h)
  have L8 : ¬ openCycle H₁ u₁ v₁ 8 := fun h => h8 (lift_open_cycle L h)
  have L16 : ¬ openCycle H₁ u₁ v₁ 16 := fun h => h16 (lift_open_cycle L h)
  have R4 : ¬ openCycle H₂ u₂ v₂ 4 := fun h => h4 (lift_open_cycle R h)
  have R8 : ¬ openCycle H₂ u₂ v₂ 8 := fun h => h8 (lift_open_cycle R h)
  have R16 : ¬ openCycle H₂ u₂ v₂ 16 := fun h => h16 (lift_open_cycle R h)
  have lowL := cut22 (hm:=hm₁) (hne:=ne₁) ord L4 L8 L16 (fun _ h => root_ge4 uv₁ h)
  have lowR := cut22 (hm:=hm₂) (hne:=ne₂) ord R4 R8 R16 (fun _ h => root_ge4 uv₂ h)
  refine ⟨lowL,lowR,?_⟩
  obtain hL|hL|hL := small_side_has_power (hm:=hm₁) (hne:=ne₁) ord (by omega) L4 L8 L16
  · exact .inl hL
  · exact .inr (.inl hL)
  obtain hR|hR|hR := small_side_has_power (hm:=hm₂) (hne:=ne₂) ord (by omega) R4 R8 R16
  · exact .inr (.inr (.inl hR))
  · exact .inr (.inr (.inr hR))
  exact False.elim (h32 (Cut.spectrum_sum (lift_root L hL) (lift_root R hR) cross₁ cross₂))


/-- Exact sumset improves the crude minimum tariff: if 4 and 8 are absent
and at least one of 6 and 10 is absent, a two-copy ring is clean. -/
theorem complementary_cut52 {hm : 0<m} {hne : u≠v}
    (ord : Order102) (uv : H.E u v)
    (h4 : ¬ openCycle H u v 4) (h8 : ¬ openCycle H u v 8)
    (h16 : ¬ openCycle H u v 16)
    (no4 : ¬ rootLen H u v 4) (no8 : ¬ rootLen H u v 8)
    (missing : ¬ rootLen H u v 6 ∨ ¬ rootLen H u v 10) : 52≤2*m := by
  have min6 : ∀ a, rootLen H u v a → 6≤a := fun _ h => root_ge6 uv no4 h
  have h16ring : ¬ Cycle (graph (t:=2) hm H u v hne) 16 := by
    apply clear_if_sumset (by decide) (by decide) h16
    intro l len hr sum
    cases l with
    | nil => simp at len
    | cons a l =>
      cases l with
      | nil => simp at len
      | cons b tail =>
        cases tail with
        | cons c tail => simp at len
        | nil =>
          have ha := hr a (by simp)
          have hb := hr b (by simp)
          have ea := root_even uv ha
          have eb := root_even uv hb
          have la := min6 a ha
          have lb := min6 b hb
          have na : a≠8 := fun e => no8 (e ▸ ha)
          have nb : b≠8 := fun e => no8 (e ▸ hb)
          simp at sum
          rcases missing with no6|no10
          · have na' : a≠6 := fun e => no6 (e ▸ ha)
            have nb' : b≠6 := fun e => no6 (e ▸ hb)
            omega
          · have na' : a≠10 := fun e => no10 (e ▸ ha)
            have nb' : b≠10 := fun e => no10 (e ▸ hb)
            omega
  have b := ord (graph (t:=2) hm H u v hne) (Nat.mul_pos (by decide) hm)
    (clear_if_min (by decide) (by decide) h4 min6 (by decide))
    (clear_if_min (by decide) (by decide) h8 min6 (by decide))
    h16ring
  omega

theorem small_side_complementary_roots {hm : 0<m} {hne : u≠v}
    (ord : Order102) (uv : H.E u v)
    (h4 : ¬ openCycle H u v 4) (h8 : ¬ openCycle H u v 8)
    (h16 : ¬ openCycle H u v 16)
    (small : 2*m<52) (no4 : ¬ rootLen H u v 4) (no8 : ¬ rootLen H u v 8) :
    rootLen H u v 6 ∧ rootLen H u v 10 := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have b := complementary_cut52 (hm:=hm) (hne:=hne) ord uv h4 h8 h16 no4 no8 (.inl hn)
    omega
  · apply Classical.byContradiction
    intro hn
    have b := complementary_cut52 (hm:=hm) (hne:=hne) ord uv h4 h8 h16 no4 no8 (.inr hn)
    omega

end Eight.Ring

#print axioms Eight.Ring.internal_cycle
#print axioms Eight.Ring.cycle_dichotomy
#print axioms Eight.Ring.clear_if_sumset
#print axioms Eight.Ring.order_cut
#print axioms Eight.Ring.cut22
#print axioms Eight.Ring.cut34
#print axioms Eight.Ring.cut52
#print axioms Eight.Ring.odd_sumset
#print axioms Eight.Ring.residue_cut34
#print axioms Eight.Ring.closure_root
#print axioms Eight.Ring.small_side_has_power
#print axioms Eight.Ring.root_even
#print axioms Eight.Ring.root_ge4
#print axioms Eight.Ring.root_ge6
#print axioms Eight.Ring.root_ge10
#print axioms Eight.Ring.lift_root
#print axioms Eight.Ring.lift_open_cycle
#print axioms Eight.Ring.small_two_cut
#print axioms Eight.Ring.complementary_cut52
#print axioms Eight.Ring.small_side_complementary_roots
