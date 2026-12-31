import Mixed12CentersReplay
import ExtendTwelveReplay

namespace Tyler650.Mixed12
open Finset

/-- The only remaining finite certificate interface after exact fibre
extraction and the synthetic extension cut. -/
def ClosedTable : Prop :=
  ∀ a : Cell, ∀ P∈nominal a, bad (basic P)=true ∨ (tripleBad P=true ∧
    ((sumReps P).length=6 ∨ (sumReps P).length=7))

theorem rank_no_three_double (HT : ClosedTable) {E : Finset Cell} {M : Finset ℝ}
    {u v : Fin 4→ℝ} {a b c : Cell}
    (hu : StrictMono u) (hv : StrictMono v)
    (h12 : E.card=12) (h7 : M.card=7)
    (hI : Set.InjOn (diff u v) E)
    (hmid : ∀ d∈E, sum u v d/2∈M)
    (hleft : ∀ m∈M, u 3<m) (hright : ∀ m∈M, m<v 0)
    (ha1 : (2*u (ri a)+v (ci a))/3∈M) (ha2 : (u (ri a)+2*v (ci a))/3∈M)
    (hb1 : (2*u (ri b)+v (ci b))/3∈M) (hb2 : (u (ri b)+2*v (ci b))/3∈M)
    (hc1 : (2*u (ri c)+v (ci c))/3∈M) (hc2 : (u (ri c)+2*v (ci c))/3∈M)
    (hab : diff u v a≠diff u v b) (hac : diff u v a≠diff u v c) (hbc : diff u v b≠diff u v c)
    (hsteps : ∀ d∈E, 2*diff u v a≠3*diff u v d ∧
       2*diff u v b≠3*diff u v d ∧ 2*diff u v c≠3*diff u v d) : False := by
  classical
  obtain ⟨h,q,p,hh,hq,hg,hp,hok,hOcc,hSame⟩ :=
    extract_pattern (diff u v) h12 hI (rank_comparable hu hv)
  let P := makePattern h q p
  have hSum : ∀ x y, sumSame P x y=true↔sum u v x=sum u v y := by
    intro x y
    exact (hSame (cross x y) (cross y x)).trans (sum_cross_iff u v x y)
  have hbSat := basic_sat hu hv 0 hOcc hSame hmid hleft hright
  have hnBad : fastBad P=false := by
    cases he : fastBad P
    · rfl
    · exact False.elim (fastBad_sound hbSat he)
  by_cases hExt : extendible P=true
  · obtain ⟨e,he,hExt⟩ := List.any_eq_true.mp hExt
    have hpair : (!( (occupied P).any (same P e)))=true ∧ (occupied P).any (sumSame P e)=true := by
      simpa only [Bool.and_eq_true] using hExt
    have hn : (occupied P).any (same P e)=false := by simpa using hpair.1
    have hS := hpair.2
    obtain ⟨d,hd,hde⟩ := List.any_eq_true.mp hS
    have hdE := (hOcc d).mp hd
    have heMid : sum u v e/2∈M := by rw [(hSum e d).mp hde]; exact hmid d hdE
    have heNew (z : Cell) (hz : z∈E) : diff u v e≠diff u v z := by
      intro hh'
      have hyes := List.any_eq_true.mpr ⟨z,(hOcc z).mpr hz,(hSame e z).mpr hh'⟩
      rw [hn] at hyes
      contradiction
    let L := (univ : Finset (Fin 4)).image u
    let R := (univ : Finset (Fin 4)).image v
    let A := E.image (rankPair u v)
    have hL : L.card=4 := by rw [card_image_of_injective _ hu.injective]; simp
    have hR : R.card=4 := by rw [card_image_of_injective _ hv.injective]; simp
    have hA : A.card=12 := by rw [card_image_of_injective _ (rankPair_inj hu hv)]; exact h12
    have hpair (d : Cell) : rankPair u v d∈L.product R :=
      mem_product.mpr ⟨mem_image.mpr ⟨ri d,mem_univ _,rfl⟩,mem_image.mpr ⟨ci d,mem_univ _,rfl⟩⟩
    have hAsub : A⊆L.product R := by
      intro z hz
      obtain ⟨d,_,rfl⟩ := mem_image.mp hz
      exact hpair d
    have hAsum : ∀ z∈A, Tyler650.Mixed13.csum z/2∈M := by
      intro z hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact hmid d hd
    have hAdiff : ∀ z∈A, ∀ z'∈A, Tyler650.Mixed13.cdiff z=Tyler650.Mixed13.cdiff z' → z=z' := by
      intro z hz z' hz' heq
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hz'
      rw [hI (mem_coe.mpr hd) (mem_coe.mpr hd') heq]
    have hAL : ∀ x∈L, ∀ m∈M, x<m := by
      intro x hx m hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (hu.monotone (by omega : i≤3)).trans_lt (hleft m hm)
    have hAR : ∀ m∈M, ∀ y∈R, m<y := by
      intro m hm y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (hright m hm).trans_le (hv.monotone (by omega : 0≤i))
    apply Tyler650.Mixed13.extendible_twelve_no_three_double hL h7 hR hAsub hA hAsum hAdiff hAL hAR
      (hpair e) heMid _ (hpair a) (hpair b) (hpair c) ha1 ha2 hb1 hb2 hc1 hc2 hab hac hbc
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact heNew d hd
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact hsteps d hd
  · have he : extendible P=false := by
      cases h : extendible P
      · rfl
      · exact False.elim (hExt h)
    have hRepInj := sumRep_inj (sum u v) hOcc hSum
    have hRepSub : (sumReps P).toFinset.image (fun d => sum u v d/2)⊆M := by
      intro m hm
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
      exact hmid d ((hOcc d).mp (sumRep_subset (List.mem_toFinset.mp hd)))
    have hRepInj' : Set.InjOn (fun d => sum u v d/2) (sumReps P).toFinset := by
      intro a ha b hb he'
      exact hRepInj ha hb (by linarith)
    have hRepLen := card_le_card hRepSub
    rw [card_image_of_injOn hRepInj',List.toFinset_card_of_nodup (sumReps_nodup P),h7] at hRepLen
    have hOccCard : (occupied P).toFinset.card=12 := by
      have heq : (occupied P).toFinset=E := by ext d; exact (List.mem_toFinset).trans (hOcc d)
      rw [heq,h12]
    have hGood : 5≤(goodPairs P).length := goodPairs_ge_five hOccCard (by
      rw [List.toFinset_card_of_nodup (sumReps_nodup P)]; exact hRepLen)
    have hNom := nominal_mem h q p hh hq hg hp hok hGood hRepLen he hnBad
    rcases HT (h 0) P hNom with hBad|⟨hT,hCount⟩
    · exact bad_sound hbSat hBad
    ·
      obtain ⟨z,F,hlen,hF,hFM,hEval⟩ := centers_realization h7 hOcc hSum hmid hCount
      have hBase := fullBase_sat hu hv hSame hleft hright hlen hF hFM hEval
      obtain ⟨i,hi⟩ := realCenter_surj hlen hFM _ ha1
      obtain ⟨j,hj⟩ := realCenter_surj hlen hFM _ ha2
      obtain ⟨k,hk⟩ := realCenter_surj hlen hFM _ hb1
      obtain ⟨l,hl⟩ := realCenter_surj hlen hFM _ hb2
      obtain ⟨s,hs⟩ := realCenter_surj hlen hFM _ hc1
      obtain ⟨t,ht⟩ := realCenter_surj hlen hFM _ hc2
      have hpos (d : Cell) : u (ri d)<v (ci d) := by
        have hm := hleft _ ha1
        have hm' := hright _ ha1
        exact ((hu.monotone (by omega : ri d≤3)).trans_lt (hm.trans hm')).trans_le
           (hv.monotone (by omega : 0≤ci d))
      have hneq (d : Cell) (i j : Fin 7)
          (hi : realCenter F i=(2*u (ri d)+v (ci d))/3)
          (hj : realCenter F j=(u (ri d)+2*v (ci d))/3) : i≠j := by
        intro he'
        rw [he'] at hi
        linarith [hpos d]
      have hA := candOnly_sat hOcc hlen hEval a i j hi hj (fun d hd => (hsteps d hd).1)
      have hB := candOnly_sat hOcc hlen hEval b k l hk hl (fun d hd => (hsteps d hd).2.1)
      have hC := candOnly_sat hOcc hlen hEval c s t hs ht (fun d hd => (hsteps d hd).2.2)
      have hGap (d : Cell) (i j : Fin 7) : ev (cGap (d,i,j)) (coords u v z)=diff u v d := ev_dv u v z d
      exact no_three_double hT hBase hA hB hC (hneq a i j hi hj) (hneq b k l hk hl) (hneq c s t hs ht)
        (by rw [hGap,hGap]; exact hab) (by rw [hGap,hGap]; exact hac) (by rw [hGap,hGap]; exact hbc)

#print axioms rank_no_three_double
end Tyler650.Mixed12
