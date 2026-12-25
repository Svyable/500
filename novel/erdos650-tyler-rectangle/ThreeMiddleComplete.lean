import ThreeMiddleSharpReplay
import WindowSymmetryActualReplay

/-! # Complete three-middle deficient-profile cut

A full row always hits the half-open middle band. Three middle marks carry at most
two distinct multi-middle steps. Every other row has a centered triple, apart from
the unique aligned N row. At that aligned boundary the mark 2N cannot be used by a
centered triple. This discharges the entire 16-label profile with three middle marks. -/
namespace Tyler650.ThreeMiddle
open Finset Tyler650.WindowSymmetry

noncomputable def middlePool (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Finset ℤ :=
  (pool S k L).filter fun y => (N:ℤ)<y ∧ y≤2*(N:ℤ)

noncomputable def leftPool (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Finset ℤ :=
  (pool S k L).filter fun y => y≤(N:ℤ)

noncomputable def rightPool (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Finset ℤ :=
  (pool S k L).filter fun y => 2*(N:ℤ)<y

def MultiMiddle (S : Finset ℕ) (N d : ℕ) (k L : ℤ) : Prop :=
  ∃ a∈middlePool S N k L, ∃ b∈middlePool S N k L,
    a<b ∧ a∈row d k L ∧ b∈row d k L

noncomputable def multiMiddleLabels (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Finset ℕ := by
  classical
  exact S.filter fun d => MultiMiddle S N d k L

theorem row_mem_pool {S : Finset ℕ} {d : ℕ} {k L y : ℤ} (hd : d∈S)
    (hy : y∈row d k L) : y∈pool S k L := by
  obtain ⟨h1,h2,h3⟩ := mem_row.mp hy
  exact mem_pool.mpr ⟨h1,h2,d,hd,h3⟩

theorem row_next {d : ℕ} {k L y : ℤ} (hy : y∈row d k L)
    (h1 : 0<y+(d:ℤ)) (h2 : y+(d:ℤ)<L) : y+(d:ℤ)∈row d k L := by
  refine mem_row.mpr ⟨h1,h2,?_⟩
  rw [show k+(y+(d:ℤ))=(k+y)+(d:ℤ) by ring]
  exact dvd_add (mem_row.mp hy).2.2 (dvd_refl _)

theorem row_prev {d : ℕ} {k L y : ℤ} (hy : y∈row d k L)
    (h1 : 0<y-(d:ℤ)) (h2 : y-(d:ℤ)<L) : y-(d:ℤ)∈row d k L := by
  refine mem_row.mpr ⟨h1,h2,?_⟩
  rw [show k+(y-(d:ℤ))=(k+y)-(d:ℤ) by ring]
  exact dvd_sub (mem_row.mp hy).2.2 (dvd_refl _)

theorem row_middle_hit {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N) :
    ∃ b∈middlePool S N k L, b∈row d k L := by
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  let b := (N:ℤ)+(d:ℤ)-(k+(N:ℤ))%(d:ℤ)
  have hr := Int.emod_nonneg (k+(N:ℤ)) dn.ne'
  have hu := Int.emod_lt_of_pos (k+(N:ℤ)) dn
  have hb1 : (N:ℤ)<b := by dsimp [b]; omega
  have hb2 : b≤2*(N:ℤ) := by dsimp [b]; omega
  have hdiv : (d:ℤ)∣k+b := by
    refine ⟨(k+(N:ℤ))/(d:ℤ)+1,?_⟩
    have he := Int.emod_add_mul_ediv (k+(N:ℤ)) (d:ℤ)
    dsimp [b]
    rw [mul_add,mul_one]
    omega
  have hrow : b∈row d k L := mem_row.mpr ⟨by omega,by omega,hdiv⟩
  exact ⟨b,mem_filter.mpr ⟨row_mem_pool hd hrow,hb1,hb2⟩,hrow⟩

/-- Two middle hits give a consecutive pair of middle hits at exactly the row step. -/
theorem multi_consecutive {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hd : d∈S) (dp : 0<d) (h : MultiMiddle S N d k L) :
    ∃ a∈middlePool S N k L, a+(d:ℤ)∈middlePool S N k L ∧
      a∈row d k L ∧ a+(d:ℤ)∈row d k L := by
  obtain ⟨a,ha,b,hb,hab,haR,hbR⟩ := h
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hbR).2.2 (mem_row.mp haR).2.2
  have hdiff : b-a=(d:ℤ)*q := by
    calc
      _=(k+b)-(k+a) := by ring
      _=_ := hq
  have hqPos : 1≤q := by
    by_contra! hh
    have hnp := mul_nonpos_of_nonneg_of_nonpos dn.le (show q≤0 by omega)
    omega
  have hle := mul_le_mul_of_nonneg_left hqPos dn.le
  rw [mul_one] at hle
  have hM1 := (mem_filter.mp ha).2.1
  have hM2 := (mem_filter.mp hb).2.2
  have hbL := (mem_row.mp hbR).2.1
  have hnew : a+(d:ℤ)∈row d k L := row_next haR (by have := (mem_row.mp haR).1; omega) (by omega)
  exact ⟨a,ha,mem_filter.mpr ⟨row_mem_pool hd hnew,by omega,by omega⟩,haR,hnew⟩

/-- Three middle marks support at most two distinct labels with multiple middle hits.
If both unequal adjacent gaps occurred, the shorter of them would generate a fourth
middle hit strictly inside the larger adjacent gap. -/
theorem three_middle_multi_cap {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hM : (middlePool S N k L).card=3) (hPos : ∀ d∈S, 0<d) :
    (multiMiddleLabels S N k L).card≤2 := by
  classical
  let M := middlePool S N k L
  let e := M.orderEmbOfFin hM
  let a := e 0
  let b := e 1
  let c := e 2
  have hab : a<b := e.strictMono (by decide : (0:Fin 3)<1)
  have hbc : b<c := e.strictMono (by decide : (1:Fin 3)<2)
  have hCases (y : ℤ) (hy : y∈M) : y=a ∨ y=b ∨ y=c := by
    rw [←image_orderEmbOfFin_univ M hM] at hy
    obtain ⟨i,_,he⟩ := mem_image.mp hy
    fin_cases i
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr he.symm)
  let B := multiMiddleLabels S N k L
  let D : Finset ℤ := {b-a,c-b,c-a}
  let E := B.image (fun d : ℕ => (d:ℤ))
  have hEcard : E.card=B.card := by
    dsimp [E]
    apply card_image_of_injective
    intro d f h
    change (d:ℤ)=(f:ℤ) at h
    exact_mod_cast h
  have hAdj (d : ℕ) (hd : d∈B) :
      ((d:ℤ)=b-a ∧ a∈row d k L ∧ b∈row d k L) ∨
      ((d:ℤ)=c-b ∧ b∈row d k L ∧ c∈row d k L) ∨
      ((d:ℤ)=c-a ∧ a∈row d k L ∧ c∈row d k L) := by
    have hd' : d∈S ∧ MultiMiddle S N d k L := mem_filter.mp hd
    have dp := hPos d hd'.1
    have dn : 0<(d:ℤ) := by exact_mod_cast dp
    obtain ⟨u,hu,hv,huR,hvR⟩ := multi_consecutive hd'.1 dp hd'.2
    have hc1 := hCases u hu
    have hc2 := hCases (u+(d:ℤ)) hv
    rcases hc1 with h1|h1|h1 <;> rcases hc2 with h2|h2|h2 <;> try omega
    · exact Or.inl ⟨by omega,h1 ▸ huR,h2 ▸ hvR⟩
    · exact Or.inr (Or.inr ⟨by omega,h1 ▸ huR,h2 ▸ hvR⟩)
    · exact Or.inr (Or.inl ⟨by omega,h1 ▸ huR,h2 ▸ hvR⟩)
  have hSub : E⊆D := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    rcases hAdj d hd with h|h|h
    · simp [D,h.1]
    · simp [D,h.1]
    · simp [D,h.1]
  have hDcard : D.card≤3 := by
    dsimp [D]
    calc
      _ ≤ ({c-b,c-a}:Finset ℤ).card+1 := card_insert_le _ _
      _ ≤ 3 := by
        have h := card_insert_le (a:=c-b) (s:=({c-a}:Finset ℤ))
        rw [card_singleton] at h
        omega
  change B.card≤2
  by_contra! hn
  have hEqual : E=D := eq_of_subset_of_card_le hSub (by rw [hEcard]; omega)
  have hUneq : b-a≠c-b := by
    intro he
    have hD' : D.card≤2 := by
      dsimp [D]
      rw [he,insert_eq_of_mem (mem_insert_self _ _)]
      have h := card_insert_le (a:=c-b) (s:=({c-a}:Finset ℤ))
      rw [card_singleton] at h
      omega
    rw [hEqual] at hEcard
    omega
  have huMem : b-a∈E := by rw [hEqual]; simp [D]
  have hvMem : c-b∈E := by rw [hEqual]; simp [D]
  obtain ⟨d,hd,he1⟩ := mem_image.mp huMem
  obtain ⟨f,hf,he2⟩ := mem_image.mp hvMem
  have hRowD : a∈row d k L ∧ b∈row d k L := by
    rcases hAdj d hd with h|h|h
    · exact h.2
    · exact (hUneq (by omega)).elim
    · omega
  have hRowF : b∈row f k L ∧ c∈row f k L := by
    rcases hAdj f hf with h|h|h
    · exact (hUneq (by omega)).elim
    · exact h.2
    · omega
  have hMembA : a∈M := M.orderEmbOfFin_mem hM _
  have hMembC : c∈M := M.orderEmbOfFin_mem hM _
  have haMid := (mem_filter.mp hMembA).2.1
  have hcMid := (mem_filter.mp hMembC).2.2
  rcases lt_or_gt_of_ne hUneq with hlt|hlt
  · have hnew : b+(d:ℤ)∈row d k L := row_next hRowD.2
      (by omega) (by have := (mem_row.mp hRowF.2).2.1; omega)
    have hdS := (mem_filter.mp hd).1
    have hm : b+(d:ℤ)∈M := mem_filter.mpr ⟨row_mem_pool hdS hnew,by omega,by omega⟩
    rcases hCases _ hm with h|h|h <;> omega
  · have hnew : b-(f:ℤ)∈row f k L := row_prev hRowF.1
      (by have := (mem_row.mp hRowD.1).1; omega)
      (by have := (mem_row.mp hRowD.2).2.1; omega)
    have hfS := (mem_filter.mp hf).1
    have hm : b-(f:ℤ)∈M := mem_filter.mpr ⟨row_mem_pool hfS hnew,by omega,by omega⟩
    rcases hCases _ hm with h|h|h <;> omega


def IsAligned (N d : ℕ) (k : ℤ) (t : Bool) : Prop :=
  t=false ∧ d=N ∧ (d:ℤ)∣k

/-- A single middle hit extends to an exact centered AP in the outer bands, except
for the one aligned row whose third endpoint is excluded by the open window. -/
theorem single_middle_triple {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (du : d≤N)
    (hm : ¬MultiMiddle S N d k (phaseLength N t)) (ha : ¬IsAligned N d k t) :
    ∃ b∈middlePool S N k (phaseLength N t),
      b-(d:ℤ)∈leftPool S N k (phaseLength N t) ∧
      b+(d:ℤ)∈rightPool S N k (phaseLength N t) := by
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  have hL : 3*(N:ℤ)≤phaseLength N t := by cases t <;> simp [phaseLength]
  obtain ⟨b,hb,hbR⟩ := row_middle_hit hL hd dp du
  have hb1 := (mem_filter.mp hb).2.1
  have hb2 := (mem_filter.mp hb).2.2
  have hPrev : b-(d:ℤ)∈row d k (phaseLength N t) := row_prev hbR (by omega) (by omega)
  have hPrevPool := row_mem_pool hd hPrev
  have hPrevN : b-(d:ℤ)≤(N:ℤ) := by
    by_contra! hn
    have hm' : b-(d:ℤ)∈middlePool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨hPrevPool,hn,by omega⟩
    exact hm ⟨b-(d:ℤ),hm',b,hb,by omega,hPrev,hbR⟩
  have hNextLT : b+(d:ℤ)<phaseLength N t := by
    cases t
    · simp only [phaseLength]
      by_contra! hh
      have hdN : d=N := by omega
      have hbN : b=2*(d:ℤ) := by omega
      have hbdiv : (d:ℤ)∣b := by rw [hbN]; exact dvd_mul_left _ _
      have h := dvd_sub (mem_row.mp hbR).2.2 hbdiv
      have hk : (d:ℤ)∣k := by
        rw [show k+b-b=k by ring] at h
        exact h
      exact ha ⟨rfl,hdN,hk⟩
    · simp [phaseLength]
      omega
  have hNext : b+(d:ℤ)∈row d k (phaseLength N t) := row_next hbR (by omega) hNextLT
  have hNextPool := row_mem_pool hd hNext
  have hNextN : 2*(N:ℤ)<b+(d:ℤ) := by
    by_contra! hn
    have hm' : b+(d:ℤ)∈middlePool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨hNextPool,by omega,hn⟩
    exact hm ⟨b,hb,b+(d:ℤ),hm',by omega,hbR,hNext⟩
  exact ⟨b,hb,mem_filter.mpr ⟨hPrevPool,hPrevN⟩,mem_filter.mpr ⟨hNextPool,hNextN⟩⟩

theorem outer_pool_bound {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hN : 0<N) (hPool : (pool S k L).card≤15)
    (hM : (middlePool S N k L).card=3) :
    (leftPool S N k L).card+(rightPool S N k L).card≤12 := by
  classical
  let A := leftPool S N k L
  let B := middlePool S N k L
  let C := rightPool S N k L
  have hn : 0<(N:ℤ) := by exact_mod_cast hN
  have hAB : Disjoint A B := disjoint_left.mpr (by
    intro y hy hz
    have h1 := (mem_filter.mp hy).2
    have h2 := (mem_filter.mp hz).2.1
    omega)
  have hAC : Disjoint (A∪B) C := disjoint_left.mpr (by
    intro y hy hz
    have h3 := (mem_filter.mp hz).2
    rcases mem_union.mp hy with hy|hy
    · have h1 := (mem_filter.mp hy).2
      omega
    · have h2 := (mem_filter.mp hy).2.2
      omega)
  have hUnion : (A∪B)∪C=pool S k L := by
    ext y
    simp only [A,B,C,leftPool,middlePool,rightPool,mem_union,mem_filter]
    constructor
    · rintro ((⟨hy,_⟩|⟨hy,_,_⟩)|⟨hy,_⟩) <;> exact hy
    · intro hy
      by_cases ha : y≤(N:ℤ)
      · exact Or.inl (Or.inl ⟨hy,ha⟩)
      · by_cases hb : y≤2*(N:ℤ)
        · exact Or.inl (Or.inr ⟨hy,lt_of_not_ge ha,hb⟩)
        · exact Or.inr ⟨hy,lt_of_not_ge hb⟩
  have hCard : A.card+B.card+C.card=(pool S k L).card := by
    rw [←card_union_of_disjoint hAB,←card_union_of_disjoint hAC,hUnion]
  change A.card+C.card≤12
  change B.card=3 at hM
  omega

theorem int_band_cap13 {A B C : Finset ℤ} {T : Finset ℕ}
    (hB : B.card=3) (hOuter : A.card+C.card≤12)
    (hs : ∀ d∈T, ∃ b∈B, b-(d:ℤ)∈A ∧ b+(d:ℤ)∈C) : T.card≤13 := by
  let iz : ℤ ↪ ℝ := ⟨fun x => (x:ℝ),by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h⟩
  let nz : ℕ ↪ ℝ := ⟨fun x => (x:ℝ),by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h⟩
  have h : (T.map nz).card≤13 := by
    apply band_three_cap13 (L:=A.map iz) (M:=B.map iz) (R:=C.map iz)
    · rwa [card_map]
    · simpa only [card_map] using hOuter
    · intro e he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp he
      obtain ⟨b,hb,h1,h2⟩ := hs d hd
      refine ⟨iz b,mem_map.mpr ⟨b,hb,rfl⟩,mem_map.mpr ⟨b-(d:ℤ),h1,?_⟩,
        mem_map.mpr ⟨b+(d:ℤ),h2,?_⟩⟩
      · change ((b-(d:ℤ):ℤ):ℝ)=(b:ℝ)-(d:ℝ)
        push_cast
        rfl
      · change ((b+(d:ℤ):ℤ):ℝ)=(b:ℝ)+(d:ℝ)
        push_cast
        rfl
  simpa only [card_map] using h

theorem int_triples_pair_bound {A B C : Finset ℤ} {T : Finset ℕ}
    (single : ∀ d∈T, ∃ b∈B, b-(d:ℤ)∈A ∧ b+(d:ℤ)∈C) :
    T.card≤A.card*B.card ∧ T.card≤C.card*B.card := by
  classical
  let b : ℕ→ℤ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℕ) (hd : d∈T) : b d∈B ∧ b d-(d:ℤ)∈A ∧ b d+(d:ℤ)∈C := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  have hLP : T.card≤(A ×ˢ B).card := by
    refine card_le_card_of_injOn (fun d => (b d-(d:ℤ),b d)) ?_ ?_
    · intro d hd
      exact mem_product.mpr ⟨(hb d hd).2.1,(hb d hd).1⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp at h1 h2
      omega
  have hRP : T.card≤(C ×ˢ B).card := by
    refine card_le_card_of_injOn (fun d => (b d+(d:ℤ),b d)) ?_ ?_
    · intro d hd
      exact mem_product.mpr ⟨(hb d hd).2.2,(hb d hd).1⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp at h1 h2
      omega
  simpa only [card_product] using And.intro hLP hRP

/-- Complete actual three-middle profile exclusion, both normalized endpoint phases.
The unique aligned row consumes the middle mark 2N and reduces the single-row cap by one. -/
theorem normalized_three_middle_at_most15 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (hSteps : ∀ d∈S, 0<d ∧ d≤N)
    (hPool : (pool S k (phaseLength N t)).card≤15)
    (hM : (middlePool S N k (phaseLength N t)).card=3) : S.card≤15 := by
  classical
  let L := phaseLength N t
  let A := S.filter fun d => IsAligned N d k t
  let B := multiMiddleLabels S N k L
  let C := S.filter fun d => ¬MultiMiddle S N d k L ∧ ¬IsAligned N d k t
  let LP := leftPool S N k L
  let MP := middlePool S N k L
  let RP := rightPool S N k L
  have hOuter : LP.card+RP.card≤12 := outer_pool_bound hN hPool hM
  have hA : A.card≤1 := by
    have hs : A⊆{N} := by
      intro d hd
      exact mem_singleton.mpr (mem_filter.mp hd).2.2.1
    simpa using card_le_card hs
  have hB : B.card≤2 := three_middle_multi_cap hM (fun d hd => (hSteps d hd).1)
  have hSingle : ∀ d∈C, ∃ b∈MP, b-(d:ℤ)∈LP ∧ b+(d:ℤ)∈RP := by
    intro d hd
    have h := mem_filter.mp hd
    exact single_middle_triple h.1 (hSteps d h.1).1 (hSteps d h.1).2 h.2.1 h.2.2
  have hCover : S⊆(C∪B)∪A := by
    intro d hd
    by_cases hAl : IsAligned N d k t
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,hAl⟩))
    · by_cases hMu : MultiMiddle S N d k L
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,hMu⟩))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,hMu,hAl⟩))))
  have hSum : S.card≤C.card+B.card+A.card := by
    have h1 := card_le_card hCover
    have h2 := card_union_le C B
    have h3 := card_union_le (C∪B) A
    omega
  by_cases ha : A.Nonempty
  · obtain ⟨d,hd⟩ := ha
    obtain ⟨ht,hdN,hk⟩ := (mem_filter.mp hd).2
    have hNmem : N∈S := hdN ▸ (mem_filter.mp hd).1
    have hn : 0<(N:ℤ) := by exact_mod_cast hN
    have hdiv : (N:ℤ)∣k+2*(N:ℤ) := dvd_add (by simpa [hdN] using hk) (dvd_mul_left _ _)
    have hRow : 2*(N:ℤ)∈row N k L := by
      refine mem_row.mpr ⟨by omega,?_,hdiv⟩
      dsimp [L]
      rw [ht]
      simp [phaseLength]
      omega
    have h2M : 2*(N:ℤ)∈MP := mem_filter.mpr
      ⟨row_mem_pool hNmem hRow,by omega,le_rfl⟩
    let MP' := MP.erase (2*(N:ℤ))
    have h2Card : MP'.card=2 := by
      rw [show MP'.card=MP.card-1 from card_erase_of_mem h2M]
      change MP.card=3 at hM
      omega
    have hs : ∀ d∈C, ∃ b∈MP', b-(d:ℤ)∈LP ∧ b+(d:ℤ)∈RP := by
      intro d hd'
      obtain ⟨b,hb,h1,h2⟩ := hSingle d hd'
      have hdS := (mem_filter.mp hd').1
      have du : (d:ℤ)≤N := by exact_mod_cast (hSteps d hdS).2
      have hbne : b≠2*(N:ℤ) := by
        intro he
        have hl := (mem_filter.mp h1).2
        have hr := (mem_pool.mp (mem_filter.mp h2).1).2.1
        dsimp [L] at hr
        rw [ht] at hr
        simp [phaseLength] at hr
        omega
      exact ⟨b,mem_erase.mpr ⟨hbne,hb⟩,h1,h2⟩
    have hPairs := int_triples_pair_bound hs
    rw [h2Card] at hPairs
    omega
  · have hA0 : A.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ha)
    have hC : C.card≤13 := int_band_cap13 hM hOuter hSingle
    omega

#print axioms three_middle_multi_cap
#print axioms single_middle_triple
#print axioms int_band_cap13
#print axioms normalized_three_middle_at_most15


/-- The middle band is half-open, so both fractional and integer phases have the same
integer middle-rank test. -/
theorem phase_middle_interval {x : ℝ} {k m : ℤ} {N : ℕ} {t : Bool} (h : Phase x k t) :
    x+(N:ℝ)<(m:ℝ) ∧ (m:ℝ)≤x+2*(N:ℝ) ↔
      (N:ℤ) < m - k ∧ m - k≤2*(N:ℤ) := by
  cases t
  · change x=(k:ℝ) at h
    rw [h]
    constructor
    · intro hh
      have h1 : k+(N:ℤ) < m := by exact_mod_cast hh.1
      have h2 : m ≤ k+2*(N:ℤ) := by exact_mod_cast hh.2
      omega
    · intro hh
      have h1 : k+(N:ℤ) < m := by omega
      have h2 : m ≤ k+2*(N:ℤ) := by omega
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · change (k:ℝ)<x ∧ x<(k:ℝ)+1 at h
    constructor
    · intro hh
      have h1r : (k:ℝ)+(N:ℝ)<(m:ℝ) := by linarith [h.1,hh.1]
      have h2r : (m:ℝ)<(k:ℝ)+2*(N:ℝ)+1 := by linarith [h.2,hh.2]
      have h1 : k+(N:ℤ) < m := by exact_mod_cast h1r
      have h2 : m<k+2*(N:ℤ)+1 := by exact_mod_cast h2r
      omega
    · intro hh
      have h1 : k+(N:ℤ)+1 ≤ m := by omega
      have h2 : m ≤ k+2*(N:ℤ) := by omega
      have h1r : (k:ℝ)+(N:ℝ)+1≤(m:ℝ) := by exact_mod_cast h1
      have h2r : (m:ℝ)≤(k:ℝ)+2*(N:ℝ) := by exact_mod_cast h2
      exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- Direct actual natural-window consumer, not merely a rank-array hypothesis. -/
theorem actual_three_middle_at_most15 {S M : Finset ℕ} {N : ℕ} {x : ℝ}
    (hx : 1≤x) (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hPool : M.card≤15)
    (hMid : (M.filter fun (m : ℕ) => x+(N:ℝ)<(m:ℝ) ∧ (m:ℝ)≤x+2*(N:ℝ)).card=3) :
    S.card≤15 := by
  classical
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hPC := actual_pool_card hx hphase marks
  have hImg : (M.filter fun (m : ℕ) => x+(N:ℝ)<(m:ℝ) ∧ (m:ℝ)≤x+2*(N:ℝ)).image
      (fun m : ℕ => (m:ℤ)-k)=middlePool S N k (phaseLength N t) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hmid⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨?_,?_⟩
      · rw [←actual_pool_image hx hphase marks]
        exact mem_image.mpr ⟨m,hm,rfl⟩
      · exact (phase_middle_interval (m:=(m:ℤ)) hphase).mp (by exact_mod_cast hmid)
    · intro hy
      obtain ⟨hy,hmid⟩ := mem_filter.mp hy
      rw [←actual_pool_image hx hphase marks] at hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,
        by exact_mod_cast (phase_middle_interval (m:=(m:ℤ)) hphase).mpr hmid⟩,rfl⟩
  have hMid' : (middlePool S N k (phaseLength N t)).card=3 := by
    rw [←hImg,card_image_of_injective]
    · exact hMid
    · intro a b he
      change (a:ℤ)-k=(b:ℤ)-k at he
      omega
  exact normalized_three_middle_at_most15 hN steps (by rw [←hPC]; exact hPool) hMid'

#print axioms actual_three_middle_at_most15

end Tyler650.ThreeMiddle
