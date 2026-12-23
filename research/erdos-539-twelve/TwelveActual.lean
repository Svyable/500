/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveSearch
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Resilience
namespace Erdos539Twelve
noncomputable section
open Classical

def rowCode {ι : Type*} (F : Finset (V ι)) : List ι→V ι→ℕ
  | [],_=>0
  | i::cs,x=>9*rowCode F cs x+rankIn (levels F i) (x i)
def shadowCode {ι : Type*} (F : Finset (V ι)) : List ι→V ι→ℕ
  | [],_=>0
  | i::cs,x=>9*shadowCode F cs x+rankIn (gaps F i) (x i)

def rows {ι : Type*} (F : Finset (V ι)) (cs : List ι) : List ℕ :=
  (F.val.map (rowCode F cs)).sort (·≤·)
def bounds {ι : Type*} (F : Finset (V ι)) (cs : List ι) : List ℕ :=
  cs.map (fun i=>(fiber (shadow F) i 0).card)

lemma rowRank_lt {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9)
    (hi : 2≤(levels F i).card) {x : V ι} (hx : x∈F) :
    rankIn (levels F i) (x i)<9 := by
  have h := rankIn_bound (S:=levels F i) (mem_image_of_mem _ hx)
  have hp := profile12 F i hF hD hi
  dsimp only at hp
  unfold levels at *
  rcases hp with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> omega

lemma shadowRank_lt {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9)
    (hi : 2≤(levels F i).card) {z : V ι} (hz : z∈shadow F) :
    rankIn (gaps F i) (z i)<9 := by
  have h := rankIn_bound (S:=gaps F i) (mem_image_of_mem _ hz)
  have he := twelve_gap_levels F i hF hD hi
  rw [he] at h
  have hp := profile12 F i hF hD hi
  dsimp only at hp
  unfold levels gaps at *
  rcases hp with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> omega

lemma rowCode_pair {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (cs : List ι)
    (hc : ∀ i∈cs,2≤(levels F i).card) {x y : V ι} (hx : x∈F) (hy : y∈F) :
    dkey cs.length (rowCode F cs x) (rowCode F cs y)=shadowCode F cs (pos (x-y)) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    have hi := hc i (by simp)
    have hx' := rowRank_lt F i hF hD hi hx
    have hy' := rowRank_lt F i hF hD hi hy
    have hn := normalized_gap F i (card_pos.mp (by omega)) (twelve_gap_levels F i hF hD hi)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have ih' := ih (fun j hj=>hc j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons,rowCode,shadowCode,dkey,pos,Pi.sub_apply]
    have hxdiv : (9*rowCode F cs x+rankIn (levels F i) (x i))/9=rowCode F cs x := by omega
    have hydiv : (9*rowCode F cs y+rankIn (levels F i) (y i))/9=rowCode F cs y := by omega
    have hxmod : (9*rowCode F cs x+rankIn (levels F i) (x i))%9=rankIn (levels F i) (x i) := by omega
    have hymod : (9*rowCode F cs y+rankIn (levels F i) (y i))%9=rankIn (levels F i) (y i) := by omega
    rw [hxdiv,hydiv,hxmod,hymod,ih',hn]

lemma rows_length {ι : Type*} (F : Finset (V ι)) (cs : List ι) : (rows F cs).length=F.card := by
  simp [rows]

lemma rows_mem {ι : Type*} (F : Finset (V ι)) (cs : List ι) {z : ℕ} :
    z∈rows F cs ↔ ∃ x∈F,rowCode F cs x=z := by
  simp [rows, Multiset.mem_sort,Multiset.mem_map]

lemma rows_sorted {ι : Type*} (F : Finset (V ι)) (cs : List ι) : (rows F cs).SortedLE := by
  rw [List.sortedLE_iff_pairwise]
  change List.Pairwise (·≤·) ((F.val.map (rowCode F cs)).sort (·≤·))
  exact Multiset.pairwise_sort _ _

lemma rows_keyset {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card) :
    keySet cs.length (rows F cs)=(shadow F).image (shadowCode F cs) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨x,hx,rfl⟩ := rows_mem F cs |>.mp (List.mem_toFinset.mp hu)
    obtain ⟨y,hy,rfl⟩ := rows_mem F cs |>.mp (List.mem_toFinset.mp hv)
    exact mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,(rowCode_pair F hF hD cs hc hx hy).symm⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_image.mpr ⟨(rowCode F cs x,rowCode F cs y),mem_product.mpr ⟨?_,?_⟩,
      rowCode_pair F hF hD cs hc hx hy⟩
    · exact List.mem_toFinset.mpr ((rows_mem _ _).mpr ⟨x,hx,rfl⟩)
    · exact List.mem_toFinset.mpr ((rows_mem _ _).mpr ⟨y,hy,rfl⟩)

lemma shadow_digit {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card)
    {z : V ι} (hz : z∈shadow F) (p : ℕ) (hp : p<cs.length) :
    digit p (shadowCode F cs z)=rankIn (gaps F (cs[p])) (z (cs[p])) := by
  induction cs generalizing p with
  | nil => simp at hp
  | cons i cs ih =>
    have hi := hc i (by simp)
    have hz' := shadowRank_lt F i hF hD hi hz
    cases p with
    | zero => simp [digit,shadowCode]; omega
    | succ p =>
      have hd : p<cs.length := by simpa using hp
      have ih' := ih (fun j hj=>hc j (List.mem_cons_of_mem _ hj)) p hd
      simp only [digit,shadowCode,List.getElem_cons_succ] at ih' ⊢
      rw [pow_succ]
      -- use division by six first in the newest digit
      have he : (9*shadowCode F cs z+rankIn (gaps F i) (z i))/9=shadowCode F cs z := by omega
      rw [mul_comm (9^p) 9,← Nat.div_div_eq_div_mul,he]
      exact ih'

lemma shadow_digit_zero_iff {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) {z : V ι} (hz : z∈shadow F) :
    rankIn (gaps F i) (z i)=0↔z i=0 := by
  have h0 : (0:ℤ)∈gaps F i := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hr := rankIn_zero _ h0 (fun _ h=>gap_nonnegative F i h)
  rw [← hr]
  exact rankIn_eq (mem_image_of_mem _ hz) h0

lemma rows_budget {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card) :
    budgetOK (keySet cs.length (rows F cs)) (bounds F cs) 0=true := by
  let K := keySet cs.length (rows F cs)
  have hK : K=(shadow F).image (shadowCode F cs) := rows_keyset F hF hD cs hc
  have hFn : F.Nonempty := card_pos.mp (by omega)
  have hbound (p : ℕ) (hp : p<cs.length) :
      (K.filter fun k=>digit p k=0).card≤(fiber (shadow F) cs[p] 0).card ∧
      (K.filter fun k=>digit p k≠0).card≤9-(fiber (shadow F) cs[p] 0).card := by
    let i := cs[p]
    let B := fiber (shadow F) i 0
    let C := (shadow F).filter (fun z=>z i≠0)
    have hsub1 : K.filter (fun k=>digit p k=0) ⊆ B.image (shadowCode F cs) := by
      intro k hk
      obtain ⟨hk,hz⟩ := mem_filter.mp hk
      rw [hK] at hk
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hk
      have hd := shadow_digit F hF hD cs hc hz' p hp
      have he := (shadow_digit_zero_iff F i hFn hz').mp (hd ▸ hz)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz',he⟩,rfl⟩
    have hsub2 : K.filter (fun k=>digit p k≠0) ⊆ C.image (shadowCode F cs) := by
      intro k hk
      obtain ⟨hk,hz⟩ := mem_filter.mp hk
      rw [hK] at hk
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hk
      have hd := shadow_digit F hF hD cs hc hz' p hp
      have he : z i≠0 := fun h=>hz (hd.trans ((shadow_digit_zero_iff F i hFn hz').mpr h))
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz',he⟩,rfl⟩
    have hsum : B.card+C.card=(shadow F).card := by
      exact card_filter_add_card_filter_not _
    have h1 := (card_le_card hsub1).trans card_image_le
    have h2 := (card_le_card hsub2).trans card_image_le
    change _≤B.card ∧ _≤9-B.card
    exact ⟨h1,by omega⟩
  have h_aux : ∀ (bs : List ℕ) (p : ℕ) (hlen : p+bs.length=cs.length),
      (∀ j (hj:j<bs.length), bs[j]=(fiber (shadow F) (cs.get ⟨p+j,by omega⟩) 0).card) →
      budgetOK K bs p=true := by
    intro bs
    induction bs with
    | nil => intro p _ _; rfl
    | cons b bs ih =>
      intro p hlen hb
      have hp : p<cs.length := by simp at hlen; omega
      have hb0 := hb 0 (by simp)
      simp only [List.getElem_cons_zero,Nat.add_zero] at hb0
      have h := hbound p hp
      change b=(fiber (shadow F) cs[p] 0).card at hb0
      rw [← hb0] at h
      simp only [budgetOK, Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨h.1,h.2⟩,?_⟩
      apply ih (p+1) (by simp at hlen; omega)
      intro j hj
      have h' := hb (j+1) (by simpa using hj)
      simpa only [List.getElem_cons_succ,show p+1+j=p+(j+1) by omega] using h'
  change budgetOK K (bounds F cs) 0=true
  apply h_aux _ 0 (by simp [bounds])
  intro j hj
  simp [bounds]


lemma rows_project {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (i : ι) (hi : 2≤(levels F i).card) (cs : List ι) :
    (rows F (i::cs)).map (·/9)=rows F cs := by
  have hm : (((rows F (i::cs)).map (·/9) : List ℕ) : Multiset ℕ) =
      (rows F cs : Multiset ℕ) := by
    change Multiset.map (·/9) ((rows F (i::cs)):Multiset ℕ)=(rows F cs:Multiset ℕ)
    simp only [rows,Multiset.sort_eq,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x hx
    change x∈F at hx
    have h := rowRank_lt F i hF hD hi hx
    change (9*rowCode F cs x+rankIn (levels F i) (x i))/9=rowCode F cs x
    omega
  have hp := Multiset.coe_eq_coe.mp hm
  apply List.Perm.eq_of_sortedLE _ (rows_sorted F cs) hp
  rw [List.sortedLE_iff_pairwise,List.pairwise_map]
  exact (List.sortedLE_iff_pairwise.mp (rows_sorted F (i::cs))).imp (fun h=>Nat.div_le_div_right h)

lemma rows_count {ι : Type*} (F : Finset (V ι)) (cs : List ι) (t : ℕ) :
    (rows F cs).count t=(F.filter fun x=>rowCode F cs x=t).card := by
  rw [← Multiset.coe_count,rows,Multiset.sort_eq,Multiset.count_map]
  simp [eq_comm]
  rfl

lemma row_digits_count {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (i : ι) (hi : 2≤(levels F i).card) (cs : List ι) (t : ℕ) :
    ((rows F (i::cs)).map (·%9)).count t=hist F i t := by
  have hm : (((rows F (i::cs)).map (·%9):List ℕ):Multiset ℕ)=
      F.val.map (fun x=>rankIn (levels F i) (x i)) := by
    change Multiset.map (·%9) (rows F (i::cs):Multiset ℕ)=_
    simp only [rows,Multiset.sort_eq,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x hx
    change x∈F at hx
    have h := rowRank_lt F i hF hD hi hx
    change (9*rowCode F cs x+rankIn (levels F i) (x i))%9=rankIn (levels F i) (x i)
    omega
  rw [← Multiset.coe_count,hm,Multiset.count_map]
  simp [hist,eq_comm]
  rfl

lemma digits_catalog_count (h : List ℕ) (b : ℕ) (hp : (h,b)∈catalog) (t : ℕ) :
    (digits h).count t=h.getD t 0 := by
  have hh : catalog.all (fun p=> (List.range 9).all (fun u=> decide ((digits p.1).count u=p.1.getD u 0)))=true := by decide +kernel
  have hlen : h.length≤9 := by
    have hc : catalog.all (fun p=>decide (p.1.length≤9))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hc) (h,b) hp)
  by_cases ht : t<9
  · exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp hh) (h,b) hp)) t (List.mem_range.mpr ht))
  · have hn : t∉digits h := by
      intro hm
      obtain ⟨j,hj,hjt⟩ := List.mem_flatMap.mp hm
      have hj' := List.mem_range.mp hj
      have ht' : t=j := List.eq_of_mem_replicate hjt
      omega
    rw [List.count_eq_zero.mpr hn]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : h.length≤t)]

lemma hist_zero_out {ι : Type*} (F : Finset (V ι)) (i : ι) {t : ℕ}
    (ht : (levels F i).card≤t) : hist F i t=0 := by
  apply card_eq_zero.mpr
  ext z
  simp only [mem_filter,notMem_empty,iff_false]
  rintro ⟨hz,he⟩
  have h := rankIn_bound (S:=levels F i) (mem_image_of_mem _ hz)
  omega

lemma actual_digits_perm {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (i : ι) (hi : 2≤(levels F i).card) (cs : List ι) :
    ((rows F (i::cs)).map (·%9)).Perm
      (digits ((List.range (levels F i).card).map (hist F i))) := by
  apply List.perm_iff_count.mpr
  intro t
  rw [row_digits_count F hF hD i hi cs t,digits_catalog_count _ _ (coordinate_catalog F i hF hD hi)]
  by_cases ht : t<(levels F i).card
  · simp [List.getD_eq_getElem?_getD,ht]
  · rw [hist_zero_out F i (by omega)]
    have hlen : ((List.range (levels F i).card).map (hist F i)).length≤t := by simp; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen]

lemma has_duplicate_points {ι : Type*} (F : Finset (V ι)) (cs : List ι) {t : ℕ}
    (ht : firstDup (rows F cs)=some t) :
    ∃ x∈F,∃ y∈F, x≠y ∧ rowCode F cs x=t ∧ rowCode F cs y=t := by
  have h := List.find?_some ht
  change decide ((rows F cs).count t>1)=true at h
  have h' := of_decide_eq_true h
  rw [rows_count F cs t] at h'
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h'
  exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hne,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩


lemma lowerCount_shadow {ι : Type*} (F : Finset (V ι)) :
    lowerCount F.card≤(shadow F).card := by
  by_cases h11 : 11≤F.card
  · simp only [lowerCount,ite_eq_left h11]
    obtain ⟨U,hUF,hU⟩ := exists_subset_card_eq (s:=F) (n:=11) h11
    exact (Erdos539Eleven.eleven_shadow_bound U hU).trans (card_le_card (shadow_mono hUF))
  by_cases h9 : 9≤F.card
  · simp only [lowerCount,ite_eq_right h11,ite_eq_left h9]
    obtain ⟨U,hUF,hU⟩ := exists_subset_card_eq (s:=F) (n:=9) h9
    exact (nine_shadow_bound U hU).trans (card_le_card (shadow_mono hUF))
  by_cases h8 : 8≤F.card
  · have he : F.card=8 := by omega
    simp only [lowerCount,he]
    exact eight_shadow_bound F he
  · by_contra! hn
    have hN : (shadow F).card≤6 := by unfold lowerCount at hn; split_ifs at hn <;> omega
    have hl := small_shadow_bound_six F ((shadow F).card) hN le_rfl
    unfold lowerCount at hn
    split_ifs at hn hl <;> omega

lemma rows_fibreOK {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card) :
    fibreOK (keySet cs.length (rows F cs)) (rows F cs)=true := by
  apply List.all_eq_true.mpr
  intro t ht
  let B := F.filter (fun x=>rowCode F cs x=t)
  let D := shadow F
  let K := keySet cs.length (rows F cs)
  have hB : (rows F cs).count t=B.card := rows_count F cs t
  have hK : K=D.image (shadowCode F cs) := rows_keyset F hF hD cs hc
  have hsub : shadow B⊆D := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    exact mem_shadow (mem_filter.mp (mem_product.mp hxy).1).1 (mem_filter.mp (mem_product.mp hxy).2).1
  have hzero (z : V ι) (hz : z∈shadow B) : shadowCode F cs z=0 := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hxF,hxe⟩ := mem_filter.mp hx
    obtain ⟨hyF,hye⟩ := mem_filter.mp hy
    have h := rowCode_pair F hF hD cs hc hxF hyF
    change rowCode F cs x=t at hxe
    change rowCode F cs y=t at hye
    rw [hxe,hye,dkey_self] at h
    exact h.symm
  have h0 : (0:ℕ)∈K := by
    change 0∈keySet cs.length (rows F cs)
    exact mem_image.mpr ⟨(t,t),mem_product.mpr ⟨List.mem_toFinset.mpr ht,List.mem_toFinset.mpr ht⟩,dkey_self _ _⟩
  have hrest : K.erase 0⊆(D\shadow B).image (shadowCode F cs) := by
    intro k hk
    obtain ⟨z,hz,hzk⟩ := mem_image.mp (hK ▸ mem_of_mem_erase hk)
    have hne : k≠0 := ne_of_mem_erase hk
    refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,hzk⟩
    intro hz'
    exact hne (hzk.symm.trans (hzero z hz'))
  have hh := (card_le_card hrest).trans card_image_le
  rw [card_erase_of_mem h0,card_sdiff_of_subset hsub] at hh
  have hlow := lowerCount_shadow B
  have hsubcard := card_le_card hsub
  have hD' : D.card≤9 := hD
  apply decide_eq_true
  change K.card+lowerCount ((rows F cs).count t)≤10
  rw [hB]
  omega



lemma eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,eraseDups_nodup _⟩
    simp [List.mem_eraseDups]
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma keyList_toFinset (d : ℕ) (R : List ℕ) :
    (keyList d R).toFinset=keySet d R := by
  ext z
  simp only [keyList,List.mem_toFinset,List.mem_eraseDups,List.mem_flatMap,List.mem_map,
    keySet,mem_image,mem_product,Prod.exists]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,y,⟨hx,hy⟩,rfl⟩
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩

/-- Use the true shadow bucket counts as a witness to the finite
allocation test. Every feasible actual refinement survives it. -/
theorem rows_multiplicityOK {ι : Type*} (F : Finset (V ι)) (hF : F.card=12)
    (hD : (shadow F).card≤9) (cs : List ι)
    (hc : ∀ i∈cs,2≤(levels F i).card) :
    multiplicityOK cs.length (rows F cs)=true := by
  let R := rows F cs
  let keys := keyList cs.length R
  let φ := shadowCode F cs
  let D := shadow F
  let w (k : ℕ) := (D.filter fun z=>φ z=k).card
  have hkeys : keys.toFinset=D.image φ := by rw [keyList_toFinset,rows_keyset F hF hD cs hc]
  have hwpos : ∀ k∈keys,0<w k := by
    intro k hk
    have hm : k∈keys.toFinset := List.mem_toFinset.mpr hk
    rw [hkeys] at hm
    obtain ⟨z,hz,hzk⟩ := mem_image.mp hm
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hzk⟩⟩
  have hsum : (keys.map w).sum≤9 := by
    have hn : keys.Nodup := eraseDups_nodup _
    rw [←List.sum_toFinset w hn,hkeys]
    have he : D.card=∑ k∈D.image φ,w k := card_eq_sum_card_image _ _
    rw [←he]
    exact hD
  let A := keys.map (fun k=>(k,w k))
  have hA : A∈allocations keys 9 := allocations_complete keys w 9 hwpos hsum
  have hcost (k : ℕ) (hk : k∈keys) : cost A k=w k := by
    unfold cost A
    rw [List.lookup_graph w hk]
    rfl
  have hkeyPair (a b : ℕ) (ha : a∈R) (hb : b∈R) : dkey cs.length a b∈keys := by
    apply List.mem_toFinset.mp
    rw [keyList_toFinset]
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨List.mem_toFinset.mpr ha,List.mem_toFinset.mpr hb⟩,rfl⟩
  unfold multiplicityOK
  apply List.any_eq_true.mpr
  refine ⟨A,hA,?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have haR : a∈R := List.mem_eraseDups.mp ha
    have hz : 0∈keys := by simpa only [dkey_self] using hkeyPair a a haR haR
    apply decide_eq_true
    rw [hcost 0 hz,rows_count F cs]
    let B := F.filter fun x=>rowCode F cs x=a
    have hsub : shadow B⊆D.filter (fun z=>φ z=0) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hxF,hxe⟩ := mem_filter.mp hx
      obtain ⟨hyF,hye⟩ := mem_filter.mp hy
      have h := rowCode_pair F hF hD cs hc hxF hyF
      change rowCode F cs x=a at hxe
      change rowCode F cs y=a at hye
      rw [hxe,hye,dkey_self] at h
      exact mem_filter.mpr ⟨mem_shadow hxF hyF,h.symm⟩
    exact (lowerCount_shadow B).trans (card_le_card hsub)
  · apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have haR : a∈R := List.mem_eraseDups.mp ha
    have hbR : b∈R := List.mem_eraseDups.mp hb
    split_ifs with he
    · rfl
    · apply decide_eq_true
      rw [hcost _ (hkeyPair a b haR hbR),hcost _ (hkeyPair b a hbR haR),
        rows_count F cs,rows_count F cs]
      apply Erdos539Projection.projected_cross_budget F (rowCode F cs) φ (dkey cs.length)
      · intro x hx y hy
        exact (rowCode_pair F hF hD cs hc hx hy).symm
      · obtain ⟨x,hx,he⟩ := (rows_mem F cs).mp haR
        exact mem_image.mpr ⟨x,hx,he⟩
      · obtain ⟨y,hy,he⟩ := (rows_mem F cs).mp hbR
        exact mem_image.mpr ⟨y,hy,he⟩
theorem actual_child {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) (hD : (shadow F).card≤9)
    (cs : List ι) (hc : ∀ i∈cs,2≤(levels F i).card)
    {t : ℕ} (ht : firstDup (rows F cs)=some t) :
    ∃ i, 2≤(levels F i).card ∧
      (rows F (i::cs),bounds F (i::cs))∈supportedChildren (rows F cs,bounds F cs) := by
  obtain ⟨x,hx,y,hy,hne,hxt,hyt⟩ := has_duplicate_points F cs ht
  have hex : ∃ i,x i≠y i := by by_contra! h; exact hne (funext h)
  obtain ⟨i,hxy⟩ := hex
  have hi : 2≤(levels F i).card :=
    one_lt_card.mpr ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hxy⟩
  have hc' : ∀ j∈i::cs,2≤(levels F j).card := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact hc j hj
  let R := rows F (i::cs)
  let bs := bounds F (i::cs)
  have hgood : (keySet (i::cs).length R).card≤9 := by
    rw [rows_keyset F hF hD (i::cs) hc']
    exact card_image_le.trans hD
  have hbudget := rows_budget F hF hD (i::cs) hc'
  have hfibre := rows_fibreOK F hF hD (i::cs) hc'
  have hsplit : 1<(R.filter fun z=>z/9=t).toFinset.card := by
    let a := rowCode F (i::cs) x
    let b := rowCode F (i::cs) y
    have ha : a∈R := (rows_mem F _).mpr ⟨x,hx,rfl⟩
    have hb : b∈R := (rows_mem F _).mpr ⟨y,hy,rfl⟩
    have hax := rowRank_lt F i hF hD hi hx
    have hby := rowRank_lt F i hF hD hi hy
    have had : a/9=t := by change (9*rowCode F cs x+rankIn (levels F i) (x i))/9=t; omega
    have hbd : b/9=t := by change (9*rowCode F cs y+rankIn (levels F i) (y i))/9=t; omega
    have hr := mt (rankIn_eq (S:=levels F i) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).mp hxy
    have hab : a≠b := by
      change 9*rowCode F cs x+rankIn (levels F i) (x i)≠9*rowCode F cs y+rankIn (levels F i) (y i)
      omega
    apply one_lt_card.mpr
    exact ⟨a,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha,by simpa using had⟩),
      b,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb,by simpa using hbd⟩),hab⟩
  refine ⟨i,hi,?_⟩
  change (R,bs)∈supportedChildren (rows F cs,bounds F cs)
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · simp only [children,ht]
    apply List.mem_flatMap.mpr
    let p := (((List.range (levels F i).card).map (hist F i)),(fiber (shadow F) i 0).card)
    refine ⟨p,coordinate_catalog F i hF hD hi,?_⟩
    apply List.mem_map.mpr
    refine ⟨R,?_,rfl⟩
    have h := walk_complete (cs.length+1) bs t (rows F cs) R [] (digits p.1)
      (rows_project F hF hD i hi cs) (actual_digits_perm F hF hD i hi cs)
      (by simpa using rows_sorted F (i::cs)) (by simpa using hgood)
      (by simpa using hsplit) (by simpa using hbudget) (by simpa using hfibre)
    simpa [bs,bounds,p,keySet] using h
  · change multiplicityOK bs.length R=true
    simpa [bs,bounds,R] using rows_multiplicityOK F hF hD (i::cs) hc'

#print axioms actual_child
end
end Erdos539Twelve
