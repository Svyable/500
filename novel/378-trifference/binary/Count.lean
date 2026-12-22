import Binary
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open Finset
namespace Trifference.Binary
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

abbrev Word (n q : ℕ) := Fin 2 × Fin n × Fin q

def Sep {k n q : ℕ} (f : Fin k → Word n q) :=
  ∀ i j l, Apart i j l → Apart (f i).1 (f j).1 (f l).1 ∨
    Apart (f i).2.1 (f j).2.1 (f l).2.1 ∨ Apart (f i).2.2 (f j).2.2 (f l).2.2

/-- Unordered, labelled subsets. The indexing is existential only. -/
def MaxCode (n q : ℕ) (s : Finset (Word n q)) : Prop :=
  ∃ f : Fin (n+q-2) → Word n q, Function.Injective f ∧ Sep f ∧ s = univ.image f

def total (n q : ℕ) := Fintype.card {s // MaxCode n q s}

private theorem countGraphs {n q k : ℕ} (sz : n+q-2 = k)
    {C X B : Type} [Fintype C] [Fintype B]
    (pos : C → Fin k → X) (inj : ∀ c, Function.Injective (pos c))
    (rigid : ∀ c d, (∀ x, (∃ i, pos c i = x) ↔ ∃ i, pos d i = x) → c = d)
    (pr : Word n q → X) (bit : Word n q → B) (join : X → B → Word n q)
    (pj : ∀ x y, pr (join x y) = x) (bj : ∀ x y, bit (join x y) = y)
    (back : ∀ w, join (pr w) (bit w) = w)
    (spec : ∀ f : Fin k → Word n q, (Function.Injective f ∧ Sep f) ↔
      (Function.Injective (fun i => pr (f i)) ∧
       ∃ c, ∀ x, (∃ i, pr (f i) = x) ↔ ∃ i, pos c i = x)) :
    total n q = Fintype.card C * Fintype.card B ^ k := by
  subst k
  let make (u : C × (Fin (n+q-2) → B)) (i : Fin (n+q-2)) := join (pos u.1 i) (u.2 i)
  have valid (u) : MaxCode n q (univ.image (make u)) := by
    have h := (spec (make u)).mpr (by
      simp only [make, pj]
      exact ⟨inj u.1,u.1,fun _ => Iff.rfl⟩)
    exact ⟨_,h.1,h.2,rfl⟩
  let enc (u) : {s // MaxCode n q s} := ⟨_,valid u⟩
  have one : Function.Injective enc := by
    rintro ⟨c,a⟩ ⟨d,b⟩ e
    have eq : univ.image (make (c,a)) = univ.image (make (d,b)) := congrArg Subtype.val e
    have same := congrArg (Finset.image pr) eq
    simp only [image_image, Function.comp_def, make, pj] at same
    have cd := rigid c d (by
      intro x
      have t := Finset.ext_iff.mp same x
      simpa only [mem_image, mem_univ, true_and] using t)
    subst d
    have ab : a = b := by
      funext i
      have h : make (c,a) i ∈ univ.image (make (c,b)) := eq ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j,_,h⟩ := mem_image.mp h
      have ji := congrArg pr h
      simp only [make,pj] at ji
      have := inj c ji
      subst j
      simpa only [make,bj] using congrArg bit h.symm
    rw [ab]
  have onto : Function.Surjective enc := by
    rintro ⟨s,f,hf,sep,rfl⟩
    obtain ⟨_,c,h⟩ := (spec f).mp ⟨hf,sep⟩
    have ex (i) := (h (pos c i)).mpr ⟨i,rfl⟩
    choose g hg using ex
    let u := (c,fun i => bit (f (g i)))
    refine ⟨u, Subtype.ext ?_⟩
    change univ.image (make u) = univ.image f
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      refine mem_image.mpr ⟨g i,mem_univ _,?_⟩
      change f (g i) = join (pos c i) (bit (f (g i)))
      rw [← hg i, back]
    · have hi : Function.Injective (make u) := by
        intro i j h'
        apply inj c
        simpa only [make,u,pj] using congrArg pr h'
      rw [card_image_of_injective _ hi, card_image_of_injective _ hf]
  unfold total
  rw [← Fintype.card_congr (Equiv.ofBijective enc ⟨one,onto⟩)]
  simp

private def Axis {n q : ℕ} (p : Fin n × Fin q) (x : Fin n × Fin q) :=
  (x.1 ≠ p.1 ∧ x.2 = p.2) ∨ (x.1 = p.1 ∧ x.2 ≠ p.2)

private theorem spare {n : ℕ} (h : 3 ≤ n) (x y : Fin n) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
  by_cases u : x.val ≠ 0 ∧ y.val ≠ 0
  · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff]; omega⟩
  by_cases v : x.val ≠ 1 ∧ y.val ≠ 1
  · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]; omega⟩

theorem interior {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) :
    total n q = n*q*2^(n+q-2) := by
  obtain ⟨a,b,c,_,sep⟩ := attain n q (by omega) (by omega)
  obtain ⟨inj,p,r,cover⟩ := (maximum_iff_cross hn hq rfl a b c).mp sep
  let pos (d : Fin n × Fin q) (i : Fin (n+q-2)) :=
    (Equiv.swap p d.1 (b i), Equiv.swap r d.2 (c i))
  have support (d x) : (∃ i, pos d i = x) ↔ Axis d x := by
    rcases d with ⟨s,t⟩
    rcases x with ⟨u,v⟩
    have e (i) : pos (s,t) i = (u,v) ↔
        b i = Equiv.swap p s u ∧ c i = Equiv.swap r t v := by
      simp only [pos, Prod.mk.injEq, Equiv.apply_eq_iff_eq_symm_apply, Equiv.symm_swap]
    simp only [e,cover,Axis]
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  have unique (d e : Fin n × Fin q) (h : ∀ x, (∃ i, pos d i = x) ↔ ∃ i, pos e i = x) :
      d = e := by
    obtain ⟨u,ud,ue⟩ := spare hn d.1 e.1
    obtain ⟨v,vd,ve⟩ := spare hq d.2 e.2
    have same (x) : Axis d x ↔ Axis e x := by rw [← support, ← support, h]
    have t := (same (u,d.2)).mp (.inl ⟨ud,rfl⟩)
    have s := (same (d.1,v)).mp (.inr ⟨rfl,vd⟩)
    exact Prod.ext (s.resolve_left (fun z => ve z.2)).1 (t.resolve_right (fun z => ue z.1)).2
  have pi' (d) : Function.Injective (pos d) := by
    intro i j h
    exact inj i j ((Equiv.swap p d.1).injective (congrArg Prod.fst h))
      ((Equiv.swap r d.2).injective (congrArg Prod.snd h))
  suffices total n q = Fintype.card (Fin n × Fin q) * Fintype.card (Fin 2) ^ (n+q-2) by
    simpa using this
  apply countGraphs rfl pos pi' unique Prod.snd Prod.fst (fun x y => (y,x))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  intro f
  have t := maximum_iff_cross hn hq rfl (fun i => (f i).1)
    (fun i => (f i).2.1) (fun i => (f i).2.2)
  constructor
  · rintro ⟨_,hs⟩
    obtain ⟨hi,s,u,h⟩ := t.mp hs
    refine ⟨fun i j e => hi i j (congrArg Prod.fst e) (congrArg Prod.snd e),(s,u),?_⟩
    rintro ⟨x,y⟩
    rw [support]
    simpa only [Axis, Prod.ext_iff] using h x y
  · rintro ⟨hi,d,h⟩
    refine ⟨fun _ _ e => hi (congrArg Prod.snd e), t.mpr ⟨?_,d.1,d.2,?_⟩⟩
    · exact fun _ _ e g => hi (Prod.ext e g)
    · intro x y
      have hh := h (x,y)
      rw [support] at hh
      simpa only [Axis, Prod.ext_iff] using hh

private theorem edge {n q m : ℕ} (sz : n+q-2 = m)
    (pr : Word n q → Fin m) (bit : Word n q → Fin 2 × Fin 2)
    (join : Fin m → Fin 2 × Fin 2 → Word n q)
    (pj : ∀ x y, pr (join x y) = x) (bj : ∀ x y, bit (join x y) = y)
    (back : ∀ w, join (pr w) (bit w) = w)
    (spec : ∀ f : Fin m → Word n q, Sep f ↔ Function.Injective (fun i => pr (f i))) :
    total n q = 4^m := by
  rw [countGraphs sz (fun (_ : Unit) (i : Fin m) => i) (fun _ => Function.injective_id)
    (fun _ _ _ => Subsingleton.elim _ _) pr bit join pj bj back]
  · simp
  · intro f
    rw [spec]
    refine ⟨fun h => ⟨h.2,(),?_⟩,fun h => ⟨fun _ _ e => h.1 (congrArg pr e), h.1⟩⟩
    intro x
    exact iff_of_true (Finite.surjective_of_injective h.2 x) ⟨x,rfl⟩

theorem left_edge {q : ℕ} (h : 3 ≤ q) : total 2 q = 4^q := by
  apply edge (by omega : 2+q-2 = q) (fun w => w.2.2) (fun w => (w.1,w.2.1))
    (fun x b => (b.1,b.2,x)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  intro f
  rw [show Sep f ↔ _ from two_binary_iff (by omega : 2 ≤ q)
    (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2), or_iff_right (by omega : q ≠ 2)]
  exact ⟨fun t _ _ => t _ _,fun t _ _ => @t _ _⟩

theorem right_edge {n : ℕ} (h : 3 ≤ n) : total n 2 = 4^n := by
  apply edge (by omega : n+2-2 = n) (fun w => w.2.1) (fun w => (w.1,w.2.2))
    (fun x b => (b.1,x,b.2)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  intro f
  have t := two_binary_iff (by omega : 2 ≤ n)
    (fun i => (f i).1) (fun i => (f i).2.2) (fun i => (f i).2.1)
  rw [or_iff_right (by omega : n ≠ 2)] at t
  constructor
  · intro s i j
    exact t.mp (fun i j l a => (s i j l a).imp_right Or.symm) i j
  · intro s i j l a
    exact (t.mpr (fun _ _ => @s _ _) i j l a).imp_right Or.symm

theorem cube : total 2 2 = 28 := by
  have eq : MaxCode 2 2 = fun s => s.card = 2 := by
    funext s
    apply propext
    constructor
    · rintro ⟨f,hf,_,rfl⟩
      rw [card_image_of_injective _ hf]
      simp
    · intro h
      let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = 2 by simpa using h)).symm
      refine ⟨fun i => (e i).val,fun _ _ t => e.injective (Subtype.ext t),?_,?_⟩
      · intro i j l a
        unfold Apart at a
        omega
      · ext w
        simp only [mem_image,mem_univ,true_and]
        constructor
        · intro hw
          obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
          exact ⟨i,congrArg Subtype.val hi⟩
        · rintro ⟨i,rfl⟩
          exact (e i).property
  unfold total
  let e : {s // MaxCode 2 2 s} ≃ {s : Finset (Word 2 2) // s.card = 2} :=
    Equiv.subtypeEquivRight (fun s => (congrFun eq s).to_iff)
  rw [Fintype.card_congr e]
  rw [Fintype.card_finset_len]
  simp only [Word, Fintype.card_prod, Fintype.card_fin]
  decide

theorem exact_count (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    total n q = if n = 2 then (if q = 2 then 28 else 4^q)
      else if q = 2 then 4^n else n*q*2^(n+q-2) := by
  split
  · subst n
    split
    · subst q; exact cube
    · exact left_edge (by omega)
  · split
    · subst q; exact right_edge (by omega)
    · exact interior (by omega) (by omega)

#print axioms exact_count
end
end Trifference.Binary
