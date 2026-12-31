import Mixed12ExtractReplay

namespace Tyler650.Mixed12
open Finset

def ri (a : Cell) : Fin 4 := ⟨row a,by have h:=a.isLt; unfold row; omega⟩
def ci (a : Cell) : Fin 4 := ⟨col a,by unfold col; omega⟩
def encode (i j : Fin 4) : Cell := ⟨4*i.val+j.val,by have hi:=i.isLt; have hj:=j.isLt; omega⟩
theorem ri_encode (i j : Fin 4) : ri (encode i j)=i := by
  apply Fin.ext
  unfold ri row encode
  dsimp
  omega
theorem ci_encode (i j : Fin 4) : ci (encode i j)=j := by
  apply Fin.ext
  unfold ci col encode
  dsimp
  omega
theorem encode_ri_ci (a : Cell) : encode (ri a) (ci a)=a := by
  apply Fin.ext
  unfold encode ri ci row col
  dsimp
  omega
theorem ri_cross (a b : Cell) : ri (cross a b)=ri a := by
  have H : ∀ a b : Cell, ri (cross a b)=ri a := by decide +kernel
  exact H a b
theorem ci_cross (a b : Cell) : ci (cross a b)=ci b := by
  have H : ∀ a b : Cell, ci (cross a b)=ci b := by decide +kernel
  exact H a b

def rankPair (u v : Fin 4→ℝ) (a : Cell) : ℝ×ℝ := (u (ri a),v (ci a))
noncomputable def diff (u v : Fin 4→ℝ) (a : Cell) : ℝ := v (ci a)-u (ri a)
noncomputable def sum (u v : Fin 4→ℝ) (a : Cell) : ℝ := u (ri a)+v (ci a)

theorem rankPair_inj {u v : Fin 4→ℝ} (hu : StrictMono u) (hv : StrictMono v) :
    Function.Injective (rankPair u v) := by
  intro a b h
  have h1 : ri a=ri b := by
    have hh := congrArg Prod.fst h
    exact hu.injective hh
  have h2 : ci a=ci b := by
    have hh := congrArg Prod.snd h
    exact hv.injective hh
  rw [←encode_ri_ci a,←encode_ri_ci b,h1,h2]

theorem rank_comparable {u v : Fin 4→ℝ} (hu : StrictMono u) (hv : StrictMono v) :
    ∀ a b, diff u v a=diff u v b → comparable a b=true := by
  intro a b he
  unfold diff at he
  unfold comparable
  apply decide_eq_true
  rcases lt_trichotomy (ri a) (ri b) with h|h|h
  · have hl := hu h
    have hr : ci a<ci b := by
      by_contra! hn
      have hm := hv.monotone hn
      linarith
    exact Or.inr (Or.inl ⟨h,hr⟩)
  · have hc : ci a=ci b := hv.injective (by rw [h] at he; linarith)
    exact Or.inl (by rw [←encode_ri_ci a,←encode_ri_ci b,h,hc])
  · have hl := hu h
    have hr : ci b<ci a := by
      by_contra! hn
      have hm := hv.monotone hn
      linarith
    exact Or.inr (Or.inr ⟨h,hr⟩)

theorem sum_cross_iff (u v : Fin 4→ℝ) (a b : Cell) :
    diff u v (cross a b)=diff u v (cross b a) ↔ sum u v a=sum u v b := by
  simp only [diff,sum,ri_cross,ci_cross]
  constructor <;> intro h <;> linarith

noncomputable def coords (u v : Fin 4→ℝ) (z : ℝ) : G :=
  ![u 1-u 0,u 2-u 1,u 3-u 2,v 1-v 0,v 2-v 1,v 3-v 2,v 0-u 0,z]

theorem ev_lv (u v : Fin 4→ℝ) (z : ℝ) (a : Cell) :
    ev (lv a) (coords u v z)=u (ri a)-u 0 := by
  have H (i : Fin 4) : ev (fun j => if j.val < 3 ∧ j.val < i.val then 1 else 0)
      (coords u v z)=u i-u 0 := by
    fin_cases i <;> norm_num [ev,coords,Fin.sum_univ_succ]
    all_goals ring
  exact H (ri a)

theorem ev_rv (u v : Fin 4→ℝ) (z : ℝ) (a : Cell) :
    ev (rv a) (coords u v z)=v (ci a)-u 0 := by
  have H (i : Fin 4) : ev (fun j => if (3 ≤ j.val ∧ j.val < 6 ∧ j.val-3 < i.val) ∨ j.val=6 then 1 else 0)
      (coords u v z)=v i-u 0 := by
    fin_cases i <;> norm_num [ev,coords,Fin.sum_univ_succ]
    all_goals ring
  exact H (ci a)

theorem ev_dv (u v : Fin 4→ℝ) (z : ℝ) (a : Cell) :
    ev (dv a) (coords u v z)=diff u v a := by
  rw [dv,ev_sub,ev_rv,ev_lv]
  unfold diff
  ring

theorem ev_sv (u v : Fin 4→ℝ) (z : ℝ) (a : Cell) :
    ev (sv a) (coords u v z)=sum u v a-2*u 0 := by
  rw [sv,ev_add,ev_lv,ev_rv]
  unfold sum
  ring

theorem sumReps_nodup (P : Pattern) : (sumReps P).Nodup := by
  have h : cells.Nodup := by decide +kernel
  exact (h.filter _).filter _

theorem sumRep_subset {P : Pattern} {a : Cell} (ha : a∈sumReps P) : a∈occupied P :=
  (List.mem_filter.mp ha).1

theorem sumRep_inj {P : Pattern} {E : Finset Cell} (F : Cell→ℝ)
    (hOcc : ∀ a, a∈occupied P↔a∈E)
    (hEq : ∀ a b, sumSame P a b=true↔F a=F b) :
    Set.InjOn F (sumReps P).toFinset := by
  intro a ha b hb he
  have ha' := List.mem_filter.mp (List.mem_toFinset.mp (mem_coe.mp ha))
  have hb' := List.mem_filter.mp (List.mem_toFinset.mp (mem_coe.mp hb))
  rcases lt_trichotomy a b with h|h|h
  · have hh := List.all_eq_true.mp hb'.2 a ha'.1
    have hs := (hEq b a).mpr he.symm
    simp [h,hs] at hh
  · exact h
  · have hh := List.all_eq_true.mp ha'.2 b hb'.1
    have hs := (hEq a b).mpr he
    simp [h,hs] at hh

theorem sumRep_cover {P : Pattern} {E : Finset Cell} (F : Cell→ℝ)
    (hOcc : ∀ a, a∈occupied P↔a∈E)
    (hEq : ∀ a b, sumSame P a b=true↔F a=F b) :
    ∀ a∈E, ∃ b∈sumReps P, F b=F a := by
  classical
  intro a ha
  let A := E.filter fun b => F b=F a
  have hA : A.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let b := A.min' hA
  have hb := mem_filter.mp (min'_mem A hA)
  refine ⟨b,List.mem_filter.mpr ⟨(hOcc b).mpr hb.1,?_⟩,hb.2⟩
  refine List.all_eq_true.mpr fun c hc => ?_
  by_cases hl : c<b
  · by_cases he : sumSame P b c=true
    · have hce : F c=F a := ((hEq b c).mp he).symm.trans hb.2
      have hcA : c∈A := mem_filter.mpr ⟨(hOcc c).mp hc,hce⟩
      exact False.elim (not_lt_of_ge (min'_le A c hcA) hl)
    · simp [hl,he]
  · simp [hl]

theorem gapPos_true {u v : Fin 4→ℝ} (hu : StrictMono u) (hv : StrictMono v) (z : ℝ) :
    ∀ a∈gapPos, 0<ev a (coords u v z) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hi' : i.val<6 := of_decide_eq_true (List.mem_filter.mp hi).2
  rw [ev_unit]
  fin_cases i
  · exact sub_pos.mpr (hu (by decide))
  · exact sub_pos.mpr (hu (by decide))
  · exact sub_pos.mpr (hu (by decide))
  · exact sub_pos.mpr (hv (by decide))
  · exact sub_pos.mpr (hv (by decide))
  · exact sub_pos.mpr (hv (by decide))
  · norm_num at hi'
  · norm_num at hi'

theorem bandPos_true {u v : Fin 4→ℝ} {z : ℝ} {M : Finset ℝ} {F : List V}
    (hleft : ∀ m∈M, u 3<m) (hright : ∀ m∈M, m<v 0)
    (hF : ∀ a∈F, ∃ m∈M, ev a (coords u v z)=2*(m-u 0)) :
    ∀ a∈bandPos F, 0<ev a (coords u v z) := by
  intro a ha
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨m,hm,he⟩ := hF b hb
  have hL := hleft m hm
  have hR := hright m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · rw [ev_sub,ev_scale,he,leftMax,ev_lv]
    change 0<2*(m-u 0)-2*(u 3-u 0)
    linarith
  · rw [ev_sub,ev_scale,he,rightMin,ev_rv]
    change 0<2*(v 0-u 0)-2*(m-u 0)
    linarith

theorem baseEq_true {P : Pattern} {u v : Fin 4→ℝ} {z : ℝ}
    (hSame : ∀ a b, same P a b=true↔diff u v a=diff u v b) :
    ∀ a∈baseEq P, ev a (coords u v z)=0 := by
  intro a ha
  obtain ⟨G,hG,ha⟩ := List.mem_flatMap.mp ha
  cases G with
  | nil => simp [groupEq] at ha
  | cons x G =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have hs : same P y x=true := by
      unfold same
      simp only [Bool.or_eq_true]
      right
      exact List.any_eq_true.mpr ⟨x::G,hG,by simp [hy]⟩
    rw [ev_sub,ev_dv,ev_dv,(hSame y x).mp hs,sub_self]

theorem baseNZ_true {P : Pattern} {u v : Fin 4→ℝ} {z : ℝ}
    (hSame : ∀ a b, same P a b=true↔diff u v a=diff u v b) :
    ∀ a∈baseNZ P, ev a (coords u v z)≠0 := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have hn := (List.mem_filter.mp hp).2
  rw [ev_sub,ev_dv,ev_dv]
  intro h
  have he := (hSame p.1 p.2).mpr (sub_eq_zero.mp h)
  simp [he] at hn

theorem basic_sat {P : Pattern} {E : Finset Cell} {M : Finset ℝ} {u v : Fin 4→ℝ}
    (hu : StrictMono u) (hv : StrictMono v) (z : ℝ)
    (hOcc : ∀ a, a∈occupied P↔a∈E)
    (hSame : ∀ a b, same P a b=true↔diff u v a=diff u v b)
    (hMid : ∀ a∈E, sum u v a/2∈M)
    (hleft : ∀ m∈M, u 3<m) (hright : ∀ m∈M, m<v 0) :
    Sat (basic P) (coords u v z) := by
  refine ⟨baseEq_true hSame,?_,baseNZ_true hSame⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact gapPos_true hu hv z a ha
  · apply bandPos_true hleft hright _ a ha
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    refine ⟨sum u v c/2,hMid c ((hOcc c).mp (sumRep_subset hc)),?_⟩
    rw [ev_sv]
    ring

#print axioms rank_comparable
#print axioms ev_lv
#print axioms sumRep_inj
#print axioms sumRep_cover
#print axioms basic_sat
end Tyler650.Mixed12
