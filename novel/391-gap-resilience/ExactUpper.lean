
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

namespace SixGapExact
open Finset

def E (U : Finset ℕ) (g : ℕ) : ℕ := (U.filter fun x => x+g ∈ U).card

def Good (r : ℕ) : Prop :=
  (r+5)%2 ≠ 0 ∧ (r+5)%3 ≠ 0 ∧ (r+5)%5 ≠ 0 ∧ (r+5)%7 ≠ 0

instance (r : ℕ) : Decidable (Good r) := by unfold Good; infer_instance

def cls (r : ℕ) : ℕ :=
  if r<43 then 0 else if r<79 then 1 else if r<117 then 2 else
  if r<153 then 3 else if r<195 then 4 else 5

def C : ℕ → Finset ℕ
  | 0 => {6,8,12,14,18,24,26,32,36,38,42}
  | 1 => {48,54,56,62,66,68,74,78}
  | 2 => {84,92,96,98,102,104,108,116}
  | 3 => {122,126,132,134,138,144,146,152}
  | 4 => {158,162,164,168,174,176,182,186,188,192,194}
  | _ => {204,206}

def Cert (i : ℕ) (S : Finset ℕ) : Prop :=
  E S 2 + E S 4 + E S 8 ≤ S.card ∧
  (E S 2 + E S 4 + E S 8 = S.card →
    ((i=1 ∨ i=3 ∨ i=5) → S.card=0) ∧
    S.card + 3*E S 10 ≤ 3*(E S 2+E S 4) ∧
    (S.card + 3*E S 10 = 3*(E S 2+E S 4) → S.card%9=0))

instance (i : ℕ) (S : Finset ℕ) : Decidable (Cert i S) := by unfold Cert; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_table : ∀ (i : Fin 6), ∀ S ∈ (C i.val).powerset, Cert i.val S := by
  decide +kernel

theorem residue_mem : ∀ r : Fin 210, Good r.val → r.val ∈ C (cls r.val) := by decide +kernel

theorem no_cross_small : ∀ (r : Fin 210) (g : Fin 3),
    Good r.val → Good ((r.val+(if g.val=0 then 2 else if g.val=1 then 4 else 8))%210) →
    r.val+(if g.val=0 then 2 else if g.val=1 then 4 else 8) < 210 ∧
    cls r.val = cls ((r.val+(if g.val=0 then 2 else if g.val=1 then 4 else 8))%210) := by
  decide +kernel

def Live (r : ℕ) : Prop := cls r=0 ∨ cls r=2 ∨ cls r=4
instance (r : ℕ) : Decidable (Live r) := by unfold Live; infer_instance

theorem no_cross_ten : ∀ r : Fin 210,
    Good r.val → Good ((r.val+10)%210) → Live r.val → Live ((r.val+10)%210) →
    r.val+10<210 ∧ cls r.val=cls ((r.val+10)%210) := by decide +kernel

#print axioms cert_table
#print axioms no_cross_small
#print axioms no_cross_ten
end SixGapExact


namespace SixGapExact
open Finset

def key (x : ℕ) : ℕ × ℕ := (x/210, cls (x%210))

def Normal (U : Finset ℕ) : Prop := ∀ x ∈ U, Good (x%210)

def Rigid (U : Finset ℕ) : Prop :=
  E U 2 + E U 4 + E U 8 ≤ U.card ∧
  (E U 2 + E U 4 + E U 8 = U.card →
    (∀ x ∈ U, Live (x%210)) ∧
    U.card + 3*E U 10 ≤ 3*(E U 2+E U 4) ∧
    (U.card + 3*E U 10 = 3*(E U 2+E U 4) → U.card%9=0))

theorem cls_lt (r : ℕ) : cls r < 6 := by
  unfold cls
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem key_from_mod {x g : ℕ}
    (h : x%210+g<210) (hc : cls (x%210) = cls ((x%210+g)%210)) :
    key x = key (x+g) := by
  unfold key
  apply Prod.ext
  · omega
  · have he : (x+g)%210 = (x%210+g)%210 := by omega
    rw [he]
    exact hc

theorem small_same {x g : ℕ} (h : g=2 ∨ g=4 ∨ g=8)
    (hx : Good (x%210)) (hy : Good ((x+g)%210)) : key x=key (x+g) := by
  have he : (x+g)%210=(x%210+g)%210 := by omega
  rw [he] at hy
  rcases h with rfl|rfl|rfl
  · exact key_from_mod (no_cross_small ⟨x%210,by omega⟩ 0 hx hy).1
      (no_cross_small ⟨x%210,by omega⟩ 0 hx hy).2
  · exact key_from_mod (no_cross_small ⟨x%210,by omega⟩ 1 hx hy).1
      (no_cross_small ⟨x%210,by omega⟩ 1 hx hy).2
  · exact key_from_mod (no_cross_small ⟨x%210,by omega⟩ 2 hx hy).1
      (no_cross_small ⟨x%210,by omega⟩ 2 hx hy).2

theorem ten_same {x : ℕ} (hx : Good (x%210)) (hy : Good ((x+10)%210))
    (lx : Live (x%210)) (ly : Live ((x+10)%210)) : key x=key (x+10) := by
  have he : (x+10)%210=(x%210+10)%210 := by omega
  rw [he] at hy ly
  obtain ⟨h,hc⟩ := no_cross_ten ⟨x%210,by omega⟩ hx hy lx ly
  exact key_from_mod h hc

private theorem local_rigid (U : Finset ℕ) (k : ℕ × ℕ)
    (hn : Normal U) (hk : ∀ x ∈ U, key x=k) (hkl : k.2<6) : Rigid U := by
  let S := U.image (·%210)
  have sub : S ⊆ C k.2 := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    have h := residue_mem ⟨x%210,by omega⟩ (hn x hx)
    have eq := congrArg Prod.snd (hk x hx)
    change cls (x%210)=k.2 at eq
    simpa [eq] using h
  have inj : Set.InjOn (·%210) (↑U : Set ℕ) := by
    intro x hx y hy he
    have hx' := congrArg Prod.fst (hk x hx)
    have hy' := congrArg Prod.fst (hk y hy)
    change x/210=k.1 at hx'
    change y/210=k.1 at hy'
    change x%210=y%210 at he
    omega
  have card : S.card=U.card := card_image_of_injOn inj
  have ec (g : ℕ) : E S g=E U g := by
    unfold E
    have fe : S.filter (fun r => r+g ∈ S) =
        (U.filter (fun x => x+g ∈ U)).image (·%210) := by
      ext r
      simp only [S,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hy⟩
        obtain ⟨y,hy,he⟩ := hy
        have hx' := congrArg Prod.fst (hk x hx)
        have hy' := congrArg Prod.fst (hk y hy)
        change x/210=k.1 at hx'
        change y/210=k.1 at hy'
        have he' : y=x+g := by omega
        exact ⟨x,⟨hx,he' ▸ hy⟩,rfl⟩
      · rintro ⟨x,⟨hx,hy⟩,rfl⟩
        refine ⟨⟨x,hx,rfl⟩,x+g,hy,?_⟩
        have hx' := congrArg Prod.fst (hk x hx)
        have hy' := congrArg Prod.fst (hk (x+g) hy)
        change x/210=k.1 at hx'
        change (x+g)/210=k.1 at hy'
        omega
    rw [fe,card_image_of_injOn]
    exact fun x hx y hy he => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  have cert := cert_table ⟨k.2,hkl⟩ S (mem_powerset.mpr sub)
  unfold Cert at cert
  simp only [card,ec] at cert
  refine ⟨cert.1,fun eq => ?_⟩
  obtain ⟨ht,hh,hd⟩ := cert.2 eq
  refine ⟨?_,hh,hd⟩
  intro x hx
  have he := congrArg Prod.snd (hk x hx)
  change cls (x%210)=k.2 at he
  unfold Live
  rw [he]
  by_contra! h
  have ht' : k.2=1 ∨ k.2=3 ∨ k.2=5 := by omega
  have hzero := ht ht'
  have hpos := card_pos.mpr ⟨x,hx⟩
  omega

private theorem E_union (A B : Finset ℕ) (g : ℕ) (hab : Disjoint A B)
    (h1 : ∀ x ∈ A, x+g ∉ B) (h2 : ∀ x ∈ B, x+g ∉ A) :
    E (A∪B) g = E A g+E B g := by
  unfold E
  have he : (A∪B).filter (fun x => x+g ∈ A∪B) =
      A.filter (fun x => x+g ∈ A) ∪ B.filter (fun x => x+g ∈ B) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨ha|hb,hc|hd⟩
      · exact Or.inl ⟨ha,hc⟩
      · exact (h1 x ha hd).elim
      · exact (h2 x hb hc).elim
      · exact Or.inr ⟨hb,hd⟩
    · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
      · exact ⟨Or.inl ha,Or.inl hb⟩
      · exact ⟨Or.inr ha,Or.inr hb⟩
  rw [he,card_union_of_disjoint]
  exact hab.mono (filter_subset _ _) (filter_subset _ _)

theorem global_rigid (U : Finset ℕ) (hn : Normal U) : Rigid U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hem : U=∅
    · simp [hem,Rigid,E]
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hem
    let k := key z
    by_cases hsingle : ∀ x ∈ U, key x=k
    · exact local_rigid U k hn hsingle (cls_lt _)
    push Not at hsingle
    obtain ⟨w,hw,hwk⟩ := hsingle
    let A := U.filter (fun x => key x=k)
    let B := U.filter (fun x => key x≠k)
    have hA : A ⊆ U := filter_subset _ _
    have hB : B ⊆ U := filter_subset _ _
    have hAz : z ∈ A := mem_filter.mpr ⟨hz,rfl⟩
    have hBw : w ∈ B := mem_filter.mpr ⟨hw,hwk⟩
    have hdis : Disjoint A B := by
      rw [disjoint_left]
      exact fun x ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
    have hU : A∪B=U := by
      ext x
      simp only [A,B,mem_union,mem_filter]
      tauto
    have ha : A ⊂ U := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hA,?_⟩
      intro he
      exact hwk (mem_filter.mp (he.symm ▸ hw : w ∈ A)).2
    have hb : B ⊂ U := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hB,?_⟩
      intro he
      exact (mem_filter.mp (he.symm ▸ hz : z ∈ B)).2 rfl
    have ra := ih A ha (fun x hx => hn x (hA hx))
    have rb := ih B hb (fun x hx => hn x (hB hx))
    have card : U.card=A.card+B.card := by rw [←hU,card_union_of_disjoint hdis]
    have ec (g : ℕ) (h : g=2 ∨ g=4 ∨ g=8) : E U g=E A g+E B g := by
      rw [←hU]
      apply E_union _ _ _ hdis
      · intro x hx hy
        have he := small_same h (hn x (hA hx)) (hn (x+g) (hB hy))
        exact (mem_filter.mp hy).2 (he ▸ (mem_filter.mp hx).2)
      · intro x hx hy
        have he := small_same h (hn x (hB hx)) (hn (x+g) (hA hy))
        exact (mem_filter.mp hx).2 (he.symm ▸ (mem_filter.mp hy).2)
    have e2 := ec 2 (Or.inl rfl)
    have e4 := ec 4 (Or.inr (Or.inl rfl))
    have e8 := ec 8 (Or.inr (Or.inr rfl))
    unfold Rigid at ra rb ⊢
    refine ⟨by have := ra.1; have := rb.1; omega,fun eq => ?_⟩
    have qa : E A 2+E A 4+E A 8=A.card := by have := ra.1; have := rb.1; omega
    have qb : E B 2+E B 4+E B 8=B.card := by have := ra.1; have := rb.1; omega
    obtain ⟨la,ca,da⟩ := ra.2 qa
    obtain ⟨lb,cb,db⟩ := rb.2 qb
    have live : ∀ x ∈ U, Live (x%210) := by
      intro x hx
      rw [←hU] at hx
      rcases mem_union.mp hx with h|h
      · exact la x h
      · exact lb x h
    have e10 : E U 10=E A 10+E B 10 := by
      rw [←hU]
      apply E_union _ _ _ hdis
      · intro x hx hy
        have he := ten_same (hn x (hA hx)) (hn (x+10) (hB hy)) (la x hx) (lb _ hy)
        exact (mem_filter.mp hy).2 (he ▸ (mem_filter.mp hx).2)
      · intro x hx hy
        have he := ten_same (hn x (hB hx)) (hn (x+10) (hA hy)) (lb x hx) (la _ hy)
        exact (mem_filter.mp hx).2 (he.symm ▸ (mem_filter.mp hy).2)
    refine ⟨live,by omega,fun he => ?_⟩
    have ha' := da (by omega)
    have hb' := db (by omega)
    omega

/-- A saturated four-gap pattern has cardinality divisible by nine. -/
theorem saturation (U : Finset ℕ) (hn : Normal U) (k : ℕ)
    (hc : U.card=3*k) (h2 : k≤E U 2) (h4 : k≤E U 4)
    (h8 : k≤E U 8) (h10 : k≤E U 10) : U.card%9=0 := by
  obtain ⟨h,hr⟩ := global_rigid U hn
  obtain ⟨_,ha,hd⟩ := hr (by omega)
  exact hd (by omega)

#print axioms global_rigid
#print axioms saturation
end SixGapExact
