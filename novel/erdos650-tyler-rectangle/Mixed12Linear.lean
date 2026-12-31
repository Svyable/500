import Mathlib

/-! # Mixed twelve-cell exclusion: exact homogeneous linear certificates.
Integer coefficient elimination is only a checker. Its soundness is proved
over arbitrary real coordinates, including strict positivity and nonzero
conditions. The finite search is isolated from the actual-window theorem. -/

namespace Tyler650.Mixed12
open Finset
abbrev V := Fin 8 → ℤ
abbrev G := Fin 8 → ℝ
def vz : V := fun _ => 0
def va (a b : V) : V := fun i => a i + b i
def vm (n : ℤ) (a : V) : V := fun i => n * a i
def vs (a b : V) : V := va a (vm (-1) b)
def unit (j : Fin 8) : V := fun i => if i=j then 1 else 0
noncomputable def ev (a : V) (g : G) : ℝ := ∑ i : Fin 8, (a i : ℝ) * g i

theorem ev_zero (g : G) : ev vz g = 0 := by simp [ev,vz]
theorem ev_add (a b : V) (g : G) : ev (va a b) g = ev a g + ev b g := by
  simp only [ev,va,Int.cast_add,add_mul,Finset.sum_add_distrib]
theorem ev_scale (n : ℤ) (a : V) (g : G) : ev (vm n a) g = (n:ℝ)*ev a g := by
  simp only [ev,vm,Int.cast_mul,mul_assoc,Finset.mul_sum]
theorem ev_sub (a b : V) (g : G) : ev (vs a b) g = ev a g - ev b g := by
  rw [vs,ev_add,ev_scale]
  push_cast
  ring
theorem ev_unit (i : Fin 8) (g : G) : ev (unit i) g = g i := by
  simp [ev,unit,ite_mul]
 
def indices : List (Fin 8) := List.finRange 8
def pivot (e : V) : Option (Fin 8) := indices.find? fun i => decide (e i ≠ 0)
def cutEq (e v : V) : V :=
  match pivot e with
  | none => v
  | some i => if 0 < e i then vs (vm (e i) v) (vm (v i) e)
      else va (vm (-e i) v) (vm (v i) e)

theorem pivot_ne {e : V} {i : Fin 8} (h : pivot e = some i) : e i ≠ 0 := by
  unfold pivot at h
  have hh := List.find?_some h
  exact of_decide_eq_true hh

theorem cutEq_eval {e v : V} {g : G} (he : ev e g = 0) :
    ∃ t : ℝ, 0 < t ∧ ev (cutEq e v) g = t * ev v g := by
  unfold cutEq
  split
  · exact ⟨1,by norm_num,by ring⟩
  · rename_i i hi
    have hn := pivot_ne hi
    split
    · rename_i hpos
      refine ⟨(e i:ℝ),by exact_mod_cast hpos,?_⟩
      rw [ev_sub,ev_scale,ev_scale,he]
      ring
    · rename_i hnon
      have hp : e i < 0 := lt_of_le_of_ne (le_of_not_gt hnon) hn
      refine ⟨-(e i:ℝ),by exact_mod_cast (neg_pos.mpr hp),?_⟩
      rw [ev_add,ev_scale,ev_scale,he]
      push_cast
      ring

def reduce (B : List V) (v : V) : V := B.foldl (fun a e => cutEq e a) v
theorem reduce_eval {B : List V} {v : V} {g : G} (hB : ∀ e∈B, ev e g=0) :
    ∃ t : ℝ, 0 < t ∧ ev (reduce B v) g=t*ev v g := by
  induction B generalizing v with
  | nil => exact ⟨1,by norm_num,by simp [reduce]⟩
  | cons e B ih =>
    have he := hB e (by simp)
    obtain ⟨a,ha,hae⟩ := cutEq_eval (v:=v) he
    obtain ⟨b,hb,hbe⟩ := ih (v:=cutEq e v) (fun z hz => hB z (by simp [hz]))
    refine ⟨b*a,mul_pos hb ha,?_⟩
    change ev (reduce B (cutEq e v)) g = _
    rw [hbe,hae]
    ring

def basisAux (B : List V) : List V → List V
  | [] => B
  | e::E => let w := reduce B e
      if w=vz then basisAux B E else basisAux (B++[w]) E

def basis (E : List V) : List V := basisAux [] E

theorem basisAux_sound {g : G} {E B : List V}
    (hB : ∀ e∈B, ev e g=0) (hE : ∀ e∈E, ev e g=0) :
    ∀ e∈basisAux B E, ev e g=0 := by
  induction E generalizing B with
  | nil => exact hB
  | cons e E ih =>
    have he := hE e (by simp)
    have htail : ∀ z∈E, ev z g=0 := fun z hz => hE z (by simp [hz])
    obtain ⟨t,_,ht⟩ := reduce_eval (v:=e) hB
    have hw : ev (reduce B e) g=0 := by rw [ht,he,mul_zero]
    simp only [basisAux]
    split
    · exact ih hB htail
    · apply ih _ htail
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hB _ hz
      · rw [List.mem_singleton.mp hz]
        exact hw

theorem basis_sound {g : G} {E : List V} (hE : ∀ e∈E, ev e g=0) :
    ∀ e∈basis E, ev e g=0 := basisAux_sound (by simp) hE

def cutPos (i : Fin 8) (P : List V) : List V :=
  (P.filter fun a => decide (a i=0)) ++
    ((P.filter fun a => decide (0<a i)).flatMap fun a =>
      (P.filter fun b => decide (b i<0)).map fun b =>
        va (vm (-b i) a) (vm (a i) b))

theorem cutPos_sound {i : Fin 8} {P : List V} {g : G}
    (h : ∀ a∈P, 0<ev a g) : ∀ a∈cutPos i P, 0<ev a g := by
  intro v hv
  unfold cutPos at hv
  rcases List.mem_append.mp hv with hv|hv
  · exact h v (List.mem_filter.mp hv).1
  · obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have ha' : 0 < a i := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b i < 0 := of_decide_eq_true (List.mem_filter.mp hb).2
    have h1 : 0 < (a i:ℝ) := by exact_mod_cast ha'
    have h2 : 0 < (-b i:ℤ) := neg_pos.mpr hb'
    have h2' : 0 < ((-b i:ℤ):ℝ) := by exact_mod_cast h2
    rw [ev_add,ev_scale,ev_scale]
    exact add_pos (mul_pos h2' (h a (List.mem_filter.mp ha).1))
      (mul_pos h1 (h b (List.mem_filter.mp hb).1))

def fmBad : List (Fin 8) → List V → Bool
  | [], P => P.any fun v => decide (v=vz)
  | i::I, P => P.any (fun v => decide (v=vz)) || fmBad I (cutPos i P)

theorem fmBad_sound {I : List (Fin 8)} {P : List V} {g : G}
    (h : ∀ v∈P, 0<ev v g) : fmBad I P=true → False := by
  induction I generalizing P with
  | nil =>
    intro hb
    obtain ⟨v,hv,hz⟩ := List.any_eq_true.mp hb
    have hz' : v=vz := of_decide_eq_true hz
    have hp := h v hv
    rw [hz',ev_zero] at hp
    linarith
  | cons i I ih =>
    intro hb
    change (P.any (fun v => decide (v=vz)) || fmBad I (cutPos i P))=true at hb
    simp only [Bool.or_eq_true] at hb
    rcases hb with hb|hb
    · obtain ⟨v,hv,hz⟩ := List.any_eq_true.mp hb
      have hz' : v=vz := of_decide_eq_true hz
      have hp := h v hv
      rw [hz',ev_zero] at hp
      linarith
    · exact ih (cutPos_sound h) hb

structure Ledger where
  eqs : List V
  pos : List V
  nz : List V

def Sat (L : Ledger) (g : G) : Prop :=
  (∀ v∈L.eqs, ev v g=0) ∧ (∀ v∈L.pos, 0<ev v g) ∧ (∀ v∈L.nz, ev v g≠0)

def bad (L : Ledger) : Bool :=
  let B := basis L.eqs
  (L.nz.any fun v => decide (reduce B v=vz)) ||
     fmBad indices (L.pos.map (reduce B))

theorem bad_sound {L : Ledger} {g : G} (h : Sat L g) : bad L=true → False := by
  intro hb
  let B := basis L.eqs
  have hB := basis_sound h.1
  change (L.nz.any (fun v => decide (reduce B v=vz)) || fmBad indices (L.pos.map (reduce B)))=true at hb
  simp only [Bool.or_eq_true] at hb
  rcases hb with hb|hb
  · obtain ⟨v,hv,hz⟩ := List.any_eq_true.mp hb
    have hz' : reduce B v=vz := of_decide_eq_true hz
    obtain ⟨t,ht,hte⟩ := reduce_eval (v:=v) hB
    rw [hz',ev_zero] at hte
    exact h.2.2 v hv ((mul_eq_zero.mp hte.symm).resolve_left ht.ne')
  · apply fmBad_sound (g:=g) _ hb
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨t,ht,hte⟩ := reduce_eval (v:=a) hB
    rw [hte]
    exact mul_pos ht (h.2.1 a ha)

#print axioms cutEq_eval
#print axioms reduce_eval
#print axioms basis_sound
#print axioms cutPos_sound
#print axioms fmBad_sound
#print axioms bad_sound
end Tyler650.Mixed12
