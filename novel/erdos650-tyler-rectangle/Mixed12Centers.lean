import Mixed12NormReplay

namespace Tyler650.Mixed12
open Finset

theorem centers_realization {P : Pattern} {E : Finset Cell} {M : Finset ℝ} {u v : Fin 4→ℝ}
    (hM : M.card=7)
    (hOcc : ∀ a, a∈occupied P↔a∈E)
    (hSum : ∀ a b, sumSame P a b=true↔sum u v a=sum u v b)
    (hMid : ∀ a∈E, sum u v a/2∈M)
    (hCount : (sumReps P).length=6 ∨ (sumReps P).length=7) :
    ∃ z : ℝ, ∃ F : List ℝ, F.length=7 ∧ F.Nodup ∧ F.toFinset=M ∧
      (centers P).map (fun a => ev a (coords u v z))=F.map (fun m => 2*(m-u 0)) := by
  classical
  let W := (sumReps P).map (fun a => sum u v a/2)
  let U := W.toFinset
  have hW : W.Nodup := by
    apply (sumReps_nodup P).map_on _
    intro a ha b hb hh
    exact sumRep_inj (sum u v) hOcc hSum
      (mem_coe.mpr (List.mem_toFinset.mpr ha)) (mem_coe.mpr (List.mem_toFinset.mpr hb)) (by linarith)
  have hU : U⊆M := by
    intro m hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact hMid a ((hOcc a).mp (sumRep_subset ha))
  have hUCard : U.card=(sumReps P).length := by
    rw [show U=W.toFinset from rfl,List.toFinset_card_of_nodup hW]
    exact List.length_map
  have hBaseEv (z : ℝ) : (bases P).map (fun a=>ev a (coords u v z))=
      W.map (fun m=>2*(m-u 0)) := by
    simp only [bases,W,List.map_map,Function.comp_def,ev_sv]
    congr 1
    funext a
    ring
  rcases hCount with h6|h7
  · have hO : (M\U).Nonempty := by
      have hC := card_sdiff_add_card_eq_card hU
      have hp : 0<(M\U).card := by omega
      exact card_pos.mp hp
    obtain ⟨m,hm⟩ := hO
    have hmM := (mem_sdiff.mp hm).1
    have hmU := (mem_sdiff.mp hm).2
    let F := W++[m]
    let z := 2*(m-u 0)
    have hF : F.Nodup := hW.append (by simp) (by
      intro a ha hb
      rw [List.mem_singleton.mp hb] at ha
      exact hmU (List.mem_toFinset.mpr ha))
    have hlen : F.length=7 := by simp [F,W,h6]
    have hFin : F.toFinset=M := by
      apply eq_of_subset_of_card_le
      · intro a ha
        rcases List.mem_append.mp (List.mem_toFinset.mp ha) with ha|ha
        · exact hU (List.mem_toFinset.mpr ha)
        · rwa [List.mem_singleton.mp ha]
      · rw [List.toFinset_card_of_nodup hF,hlen,hM]
    refine ⟨z,F,hlen,hF,hFin,?_⟩
    rw [centers,if_pos h6,List.map_append,hBaseEv]
    simp [F,z,ev_unit,coords]
  · have hUeq : U=M := eq_of_subset_of_card_le hU (by omega)
    refine ⟨0,W,by simp [W,h7],hW,hUeq,?_⟩
    rw [centers,if_neg (by omega),hBaseEv]

noncomputable def realCenter (F : List ℝ) (i : Fin 7) : ℝ := F[i.val]?.getD 0

theorem centerAt_eval {P : Pattern} {u v : Fin 4→ℝ} {z : ℝ} {F : List ℝ}
    (hlen : F.length=7)
    (he : (centers P).map (fun a => ev a (coords u v z))=F.map (fun m => 2*(m-u 0))) :
    ∀ i : Fin 7, ev (centerAt P i) (coords u v z)=2*(realCenter F i-u 0) := by
  intro i
  have hlen' : (centers P).length=7 := by
    have hh := congrArg List.length he
    simpa [hlen] using hh
  have hi : i.val<(centers P).length := by rw [hlen']; exact i.isLt
  have hi' : i.val<F.length := by rw [hlen]; exact i.isLt
  have hh := congrArg (fun L : List ℝ => L[i.val]?) he
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.map_some,Option.some.injEq] at hh
  simp only [centerAt,realCenter,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.getD_some]
  exact hh

theorem realCenter_mem {F : List ℝ} {M : Finset ℝ} (hlen : F.length=7) (hM : F.toFinset=M)
    (i : Fin 7) : realCenter F i∈M := by
  have hi : i.val<F.length := by rw [hlen]; exact i.isLt
  rw [←hM,realCenter,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.mem_toFinset.mpr List.getElem_mem

theorem realCenter_surj {F : List ℝ} {M : Finset ℝ} (hlen : F.length=7) (hM : F.toFinset=M)
    (m : ℝ) (hm : m∈M) : ∃ i : Fin 7, realCenter F i=m := by
  rw [←hM] at hm
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
  let j : Fin 7 := ⟨i,by omega⟩
  refine ⟨j,?_⟩
  unfold realCenter
  change F[i]?.getD 0=m
  rw [List.getElem?_eq_getElem hi,Option.getD_some,he]

theorem realCenter_inj {F : List ℝ} (hlen : F.length=7) (hn : F.Nodup) :
    Function.Injective (realCenter F) := by
  intro i j he
  have hi : i.val<F.length := by rw [hlen]; exact i.isLt
  have hj : j.val<F.length := by rw [hlen]; exact j.isLt
  unfold realCenter at he
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,Option.getD_some] at he
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff hn).mp he

theorem fullBase_sat {P : Pattern} {M : Finset ℝ} {u v : Fin 4→ℝ} {z : ℝ} {F : List ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (hSame : ∀ a b, same P a b=true↔diff u v a=diff u v b)
    (hleft : ∀ m∈M, u 3<m) (hright : ∀ m∈M, m<v 0)
    (hlen : F.length=7) (hn : F.Nodup) (hM : F.toFinset=M)
    (he : (centers P).map (fun a => ev a (coords u v z))=F.map (fun m => 2*(m-u 0))) :
    Sat (fullBase P) (coords u v z) := by
  refine ⟨baseEq_true hSame,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact gapPos_true hu hv z a ha
    · apply bandPos_true hleft hright _ a ha
      intro b hb
      have hmem : ev b (coords u v z)∈F.map (fun m => 2*(m-u 0)) := by
        rw [←he]
        exact List.mem_map.mpr ⟨b,hb,rfl⟩
      obtain ⟨m,hm,he'⟩ := List.mem_map.mp hmem
      exact ⟨m,by rw [←hM]; exact List.mem_toFinset.mpr hm,he'.symm⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact baseNZ_true hSame a ha
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      have hp' : p.1<p.2 := of_decide_eq_true (List.mem_filter.mp hp).2
      rw [ev_sub,centerAt_eval hlen he,centerAt_eval hlen he]
      intro h
      have hh : realCenter F p.1=realCenter F p.2 := by linarith
      exact (ne_of_lt hp') (realCenter_inj hlen hn hh)

theorem candOnly_sat {P : Pattern} {E : Finset Cell} {u v : Fin 4→ℝ} {z : ℝ} {F : List ℝ}
    (hOcc : ∀ a, a∈occupied P↔a∈E)
    (hlen : F.length=7)
    (he : (centers P).map (fun a => ev a (coords u v z))=F.map (fun m => 2*(m-u 0)))
    (a : Cell) (i j : Fin 7)
    (hi : realCenter F i=(2*u (ri a)+v (ci a))/3)
    (hj : realCenter F j=(u (ri a)+2*v (ci a))/3)
    (hNZ : ∀ b∈E, 2*diff u v a≠3*diff u v b) :
    Sat (candOnly P (a,i,j)) (coords u v z) := by
  refine ⟨?_,by simp [candOnly],?_⟩
  · intro b hb
    simp only [candOnly,cEqs,cCell,cLow,cHigh,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;>
      rw [ev_sub,ev_scale,ev_add,ev_scale,ev_scale,ev_lv,ev_rv,centerAt_eval hlen he]
    · rw [hi]; ring
    · rw [hj]; ring
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    rw [ev_sub,ev_scale,ev_scale,cGap,cCell,ev_dv,ev_dv]
    push_cast
    exact sub_ne_zero.mpr (hNZ c ((hOcc c).mp hc))

#print axioms centers_realization
#print axioms centerAt_eval
#print axioms realCenter_inj
#print axioms fullBase_sat
#print axioms candOnly_sat
end Tyler650.Mixed12
