import OrderedRectification
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Fintype.Pi

/-! Finite additive rectification in the native Freiman vocabulary.
Classical mechanism: finite bounded sum pools; #554 supplies the order-faithful
integer homomorphism. No interval-size preservation or mathematical priority claim. -/
open Finset
namespace FreimanRectification

/-- All sums of at most n members of A, including the empty sum. -/
noncomputable def sumPool (A : Finset ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => sumPool A n ∪ ((A.product (sumPool A n)).image (fun p => p.1+p.2))

theorem sumPool_mono (A : Finset ℝ) : Monotone (sumPool A) :=
  monotone_nat_of_le_succ (fun n => by
    change sumPool A n ⊆ sumPool A n ∪ _
    exact subset_union_left)

theorem multiset_mem_pool (A : Finset ℝ) (s : Multiset ℝ)
    (hs : ∀ x∈s, x∈A) : s.sum ∈ sumPool A s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [sumPool]
  | @cons x s ih =>
    have hx : x∈A := hs x (by simp)
    have htail := ih (fun a ha=>hs a (by simp [ha]))
    rw [Multiset.card_cons,Multiset.sum_cons,sumPool]
    exact mem_union_right _ (mem_image.mpr ⟨(x,s.sum),mem_product.mpr ⟨hx,htail⟩,rfl⟩)

/-- Additive extension on the integer span commutes with multiset sums. -/
theorem map_multiset_sum {T : Finset ℝ} (f : ℝ→ℤ) (h0 : f 0=0)
    (hadd : ∀ x∈Submodule.span ℤ (T:Set ℝ), ∀ y∈Submodule.span ℤ (T:Set ℝ),
      f (x+y)=f x+f y)
    (s : Multiset ℝ) (hs : ∀ x∈s, x∈Submodule.span ℤ (T:Set ℝ)) :
    s.sum ∈ Submodule.span ℤ (T:Set ℝ) ∧ (s.map f).sum=f s.sum := by
  classical
  let W := Submodule.span ℤ (T:Set ℝ)
  induction s using Multiset.induction_on with
  | empty => simp [h0]
  | @cons x s ih =>
    have hx : x∈W := hs x (by simp)
    have ht := ih (fun y hy=>hs y (by simp [hy]))
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ht.2,hadd x hx s.sum ht.1]
    exact ⟨W.add_mem hx ht.1,rfl⟩

/-- One map handles all orders up to n, including every signed form whose
positive and negative terms total at most n (take the alphabet A∪(-A)). -/
theorem signed_pool_rectification (A : Finset ℝ) (n : ℕ) :
    let B := A ∪ A.image Neg.neg
    ∃ f : ℝ→ℤ, f 0=0 ∧ StrictMonoOn f ((A∪sumPool B n : Finset ℝ):Set ℝ) ∧
      (∀ x∈A, f (-x) = -f x) ∧
      (∀ s : Multiset ℝ, (∀ x∈s, x∈B) → (s.map f).sum=f s.sum) := by
  classical
  let B := A ∪ A.image Neg.neg
  let T := A ∪ (B ∪ sumPool B n)
  obtain ⟨f,h0,hmono,hadd⟩ := OrderedRectification.ordered_map T
  have hA : A⊆T := subset_union_left
  have hB : B⊆T := fun _ hx=>mem_union_right _ (mem_union_left _ hx)
  have hW (x : ℝ) (hx : x∈T) : x∈Submodule.span ℤ (T:Set ℝ) := Submodule.subset_span hx
  refine ⟨f,h0,hmono.mono (fun x hx => ?_),?_,?_⟩
  · rcases mem_union.mp hx with ha | hs
    · exact hA ha
    · exact mem_union_right _ (mem_union_right _ hs)
  · intro x hx
    have hn : -x∈B := mem_union_right _ (mem_image_of_mem Neg.neg hx)
    have he := hadd x (hW x (hA hx)) (-x) (hW _ (hB hn))
    rw [add_neg_cancel,h0] at he
    omega
  · intro s hs
    exact (map_multiset_sum f h0 hadd s (fun x hx=>hW x (hB (hs x hx)))).2

/-- The common signed pool directly supplies native Freiman isomorphisms
at every smaller order. -/
theorem native_of_signed_pool (A : Finset ℝ) (n : ℕ) (f : ℝ→ℤ)
    (hmono : StrictMonoOn f ((A∪sumPool (A∪A.image Neg.neg) n : Finset ℝ):Set ℝ))
    (hs : ∀ s : Multiset ℝ, (∀ x∈s, x∈A∪A.image Neg.neg) → (s.map f).sum=f s.sum)
    (k : ℕ) (hk : k≤n) : IsAddFreimanIso k (A:Set ℝ) (A.image f:Set ℤ) f := by
  classical
  have hA : StrictMonoOn f (A:Set ℝ) := hmono.mono (fun _ hx=>mem_union_left _ hx)
  refine ⟨?_,?_⟩
  · exact ⟨fun x hx=>mem_image_of_mem f hx,hA.injOn,
      fun y hy=>by obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact ⟨x,hx,rfl⟩⟩
  · intro s t hsa hta hsc htc
    have hsb : ∀ x∈s, x∈A∪A.image Neg.neg := fun x hx=>mem_union_left _ (hsa hx)
    have htb : ∀ x∈t, x∈A∪A.image Neg.neg := fun x hx=>mem_union_left _ (hta hx)
    rw [hs s hsb,hs t htb]
    have hsm := multiset_mem_pool _ s hsb
    have htm := multiset_mem_pool _ t htb
    rw [hsc] at hsm
    rw [htc] at htm
    exact ⟨hmono.injOn (mem_union_right _ (sumPool_mono _ hk hsm))
      (mem_union_right _ (sumPool_mono _ hk htm)),congrArg f⟩

/-- Native Mathlib Freiman isomorphism, at every order up to the given bound. -/
theorem native_freiman_iso (A : Finset ℝ) (n : ℕ) :
    ∃ f : ℝ→ℤ, StrictMonoOn f (A:Set ℝ) ∧
      ∀ k≤n, IsAddFreimanIso k (A:Set ℝ) (A.image f:Set ℤ) f := by
  classical
  obtain ⟨f,_,hmono,_,hs⟩ := signed_pool_rectification A n
  exact ⟨f,hmono.mono (fun _ hx=>mem_union_left _ hx),native_of_signed_pool A n f hmono hs⟩

#print axioms sumPool_mono
#print axioms multiset_mem_pool
#print axioms map_multiset_sum
#print axioms signed_pool_rectification
#print axioms native_of_signed_pool
#print axioms native_freiman_iso
end FreimanRectification

namespace FreimanRectification

/-- Native additive energy is invariant under a second-order Freiman
isomorphism on the union of the two input sets. -/
theorem addEnergy_eq_of_freiman {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [DecidableEq V] [DecidableEq W] (A B : Finset V) (f : V→W)
    (hf : IsAddFreimanIso 2 ((A∪B : Finset V):Set V) ((A∪B).image f:Set W) f) :
    (A.image f).addEnergy (B.image f) = A.addEnergy B := by
  classical
  symm
  unfold Finset.addEnergy
  apply Finset.card_nbij (fun p : (V×V)×V×V => ((f p.1.1,f p.1.2),f p.2.1,f p.2.2))
  · rintro ⟨⟨a,b⟩,c,d⟩ hp
    simp only [mem_coe,mem_filter,mem_product] at hp ⊢
    exact ⟨⟨⟨mem_image_of_mem f hp.1.1.1,mem_image_of_mem f hp.1.1.2⟩,
      ⟨mem_image_of_mem f hp.1.2.1,mem_image_of_mem f hp.1.2.2⟩⟩,
      (hf.add_eq_add (mem_union_left _ hp.1.1.1) (mem_union_right _ hp.1.2.1)
        (mem_union_left _ hp.1.1.2) (mem_union_right _ hp.1.2.2)).mpr hp.2⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨a',b'⟩,c',d'⟩ hq he
    simp only [mem_coe,mem_filter,mem_product] at hp hq
    exact Prod.ext (Prod.ext
      (hf.bijOn.injOn (mem_union_left _ hp.1.1.1) (mem_union_left _ hq.1.1.1) (congrArg (fun p=>p.1.1) he))
      (hf.bijOn.injOn (mem_union_left _ hp.1.1.2) (mem_union_left _ hq.1.1.2) (congrArg (fun p=>p.1.2) he)))
      (Prod.ext
      (hf.bijOn.injOn (mem_union_right _ hp.1.2.1) (mem_union_right _ hq.1.2.1) (congrArg (fun p=>p.2.1) he))
      (hf.bijOn.injOn (mem_union_right _ hp.1.2.2) (mem_union_right _ hq.1.2.2) (congrArg (fun p=>p.2.2) he)))
  · rintro ⟨⟨a,b⟩,c,d⟩ hp
    simp only [mem_coe,mem_filter,mem_product] at hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp.1.1.1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp.1.1.2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp.1.2.1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp.1.2.2
    refine ⟨((x,y),z,w),?_,rfl⟩
    simp only [mem_coe,mem_filter,mem_product]
    exact ⟨⟨⟨hx,hy⟩,hz,hw⟩,
      (hf.add_eq_add (mem_union_left _ hx) (mem_union_right _ hz)
        (mem_union_left _ hy) (mem_union_right _ hw)).mp hp.2⟩

/-- The native cross-energy is exactly realized by two integer sets under a
single increasing Freiman map (not independently rectified sets). -/
theorem real_energy_to_int (A B : Finset ℝ) :
    ∃ f : ℝ→ℤ, StrictMonoOn f ((A∪B : Finset ℝ):Set ℝ) ∧
      (A.image f).addEnergy (B.image f) = A.addEnergy B := by
  classical
  obtain ⟨f,h,hi⟩ := native_freiman_iso (A∪B) 2
  exact ⟨f,h,addEnergy_eq_of_freiman A B f (hi 2 le_rfl)⟩

/-- Each ordered-word representation fiber is classified by its actual sum,
not simply the total number of image sums. -/
noncomputable def wordFiber {V : Type*} [AddCommMonoid V] [DecidableEq V]
    (A : Finset V) (k : ℕ) (z : V) : Finset (Fin k→V) :=
  (Fintype.piFinset (fun _ : Fin k=>A)).filter (fun w => ∑ i,w i=z)

/-- Exact finite ordered-word fiber transport under a common pool map. -/
theorem word_fiber_eq (A : Finset ℝ) (n : ℕ) :
    ∃ f : ℝ→ℤ, StrictMonoOn f (A:Set ℝ) ∧
      (∀ k≤n, IsAddFreimanIso k (A:Set ℝ) (A.image f:Set ℤ) f) ∧
      ∀ k≤n, ∀ z∈sumPool A k, (wordFiber (A.image f) k (f z)).card=(wordFiber A k z).card := by
  classical
  obtain ⟨f,_,hmono,_,hs⟩ := signed_pool_rectification A n
  have hA : StrictMonoOn f (A:Set ℝ) := hmono.mono (fun _ hx=>mem_union_left _ hx)
  have hpool (k : ℕ) (z : ℝ) (hz : z∈sumPool A k) (hk : k≤n) :
      z∈A∪sumPool (A∪A.image Neg.neg) n := by
    have hm (j : ℕ) : sumPool A j ⊆ sumPool (A∪A.image Neg.neg) j := by
      induction j with
      | zero => simp [sumPool]
      | succ j ih =>
        simp only [sumPool]
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact mem_union_left _ (ih h)
        · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
          exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr
            ⟨mem_union_left _ (mem_product.mp hab).1,ih (mem_product.mp hab).2⟩,rfl⟩)
    exact mem_union_right _ (sumPool_mono _ hk (hm k hz))
  refine ⟨f,hA,native_of_signed_pool A n f hmono hs,?_⟩
  intro k hk z hz
  have hw (w : Fin k→ℝ) (h : ∀ i,w i∈A) :
      (∑ i, f (w i)) = f (∑ i,w i) ∧ (∑ i,w i)∈sumPool A k := by
    let s := (Finset.univ : Finset (Fin k)).val.map w
    have hsa : ∀ x∈s,x∈A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact h i
    have hsc : s.card=k := by simp [s]
    constructor
    · have he := hs s (fun x hx=>mem_union_left _ (hsa x hx))
      simpa [s,Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def] using he
    · have he := multiset_mem_pool A s hsa
      rw [hsc] at he
      simpa [s,Finset.sum_eq_multiset_sum] using he
  have hiff (w : Fin k→ℝ) (h : ∀ i,w i∈A) :
      (∑ i,f (w i))=f z ↔ (∑ i,w i)=z := by
    rw [(hw w h).1]
    exact ⟨hmono.injOn (hpool _ _ (hw w h).2 hk) (hpool _ _ hz hk),congrArg f⟩
  symm
  unfold wordFiber
  apply card_nbij (fun w i=>f (w i))
  · intro w hw'
    simp only [mem_coe,mem_filter,Fintype.mem_piFinset] at hw' ⊢
    exact ⟨fun i=>mem_image_of_mem f (hw'.1 i),(hiff w hw'.1).mpr hw'.2⟩
  · intro w hw' v hv' he
    simp only [mem_coe,mem_filter,Fintype.mem_piFinset] at hw' hv'
    funext i
    exact hA.injOn (hw'.1 i) (hv'.1 i) (congrFun he i)
  · intro v hv
    simp only [mem_coe,mem_filter,Fintype.mem_piFinset] at hv
    have hh (i : Fin k) : ∃ x∈A, f x=v i := mem_image.mp (hv.1 i)
    choose w hwA hwe using hh
    refine ⟨w,?_,funext hwe⟩
    simp only [mem_coe,mem_filter,Fintype.mem_piFinset]
    have e : (∑ i,f (w i))=f z := by simpa only [hwe] using hv.2
    exact ⟨hwA,(hiff w hwA).mp e⟩

#print axioms addEnergy_eq_of_freiman
#print axioms real_energy_to_int
#print axioms word_fiber_eq
end FreimanRectification

namespace FreimanRectification
/-- Exact B_h collision-freeness transfers through the native order-k
Freiman relation without requiring an injective map outside A. -/
theorem multiset_unique_iff_of_freiman {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [DecidableEq V] [DecidableEq W] (A : Finset V) (f : V→W) (k : ℕ)
    (hf : IsAddFreimanIso k (A:Set V) (A.image f:Set W) f) :
    (∀ s t : Multiset V, s.card=k → t.card=k → (∀ x∈s,x∈A) →
      (∀ x∈t,x∈A) → s.sum=t.sum → s=t) ↔
    (∀ s t : Multiset W, s.card=k → t.card=k → (∀ x∈s,x∈A.image f) →
      (∀ x∈t,x∈A.image f) → s.sum=t.sum → s=t) := by
  classical
  let g := f.invFunOn (A:Set V)
  have hg : IsAddFreimanIso k (A.image f:Set W) (A:Set V) g := hf.invFunOn
  have hleft : Set.LeftInvOn g f (A:Set V) := hf.bijOn.invOn_invFunOn.1
  have hright : Set.RightInvOn g f (A.image f:Set W) := hf.bijOn.invOn_invFunOn.2
  constructor
  · intro h s t hs ht hsa hta he
    have hm := h (s.map g) (t.map g) (by simpa using hs) (by simpa using ht)
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx; exact hg.bijOn.mapsTo (hsa y hy))
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx; exact hg.bijOn.mapsTo (hta y hy))
      ((hg.map_sum_eq_map_sum hsa hta hs ht).mpr he)
    have he' := congrArg (Multiset.map f) hm
    rw [Multiset.map_map,Multiset.map_map] at he'
    have es : s.map (f∘g)=s := by
      calc
        _ = s.map id := Multiset.map_congr rfl (fun a ha=>hright (hsa a ha))
        _ = _ := Multiset.map_id s
    have et : t.map (f∘g)=t := by
      calc
        _ = t.map id := Multiset.map_congr rfl (fun a ha=>hright (hta a ha))
        _ = _ := Multiset.map_id t
    exact es.symm.trans (he'.trans et)
  · intro h s t hs ht hsa hta he
    have hm := h (s.map f) (t.map f) (by simpa using hs) (by simpa using ht)
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx; exact hf.bijOn.mapsTo (hsa y hy))
      (fun x hx=>by obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx; exact hf.bijOn.mapsTo (hta y hy))
      ((hf.map_sum_eq_map_sum hsa hta hs ht).mpr he)
    have he' := congrArg (Multiset.map g) hm
    rw [Multiset.map_map,Multiset.map_map] at he'
    have es : s.map (g∘f)=s := by
      calc
        _ = s.map id := Multiset.map_congr rfl (fun a ha=>hleft (hsa a ha))
        _ = _ := Multiset.map_id s
    have et : t.map (g∘f)=t := by
      calc
        _ = t.map id := Multiset.map_congr rfl (fun a ha=>hleft (hta a ha))
        _ = _ := Multiset.map_id t
    exact es.symm.trans (he'.trans et)

/-- The second-order energy cannot stand in for all higher-order fibers. -/
theorem higher_order_control :
    ({0,1,3}:Finset ℤ).addEnergy {0,1,3}=15 ∧
      ({0,1,4}:Finset ℤ).addEnergy {0,1,4}=15 ∧
      (wordFiber ({0,1,3}:Finset ℤ) 3 3).card=4 ∧
      (wordFiber ({0,1,4}:Finset ℤ) 3 3).card=1 := by decide

#print axioms multiset_unique_iff_of_freiman
#print axioms higher_order_control
end FreimanRectification
