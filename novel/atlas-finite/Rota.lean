/-! Atlas 476. Repair a six-column layout while freezing four of the rows.
Each column is a transversal, recorded by its six row-local indices. -/
namespace Atlas.Rota
abbrev Column := (Fin 6) → (Fin 6)
abbrev Board := (Fin 6) → Column
def Valid (D : Board) := ∀ r i j, D i r = D j r → i = j

/-- Only rows 0 and 1 need the unique forbidden completion property. -/
def Thin (G : Column → Prop) :=
  ∀ r : (Fin 6), r = 0 ∨ r = 1 → ∀ u v : Column, u r ≠ v r →
    (∀ s, s ≠ r → u s = v s) → ¬ G u → G v

def move (D : Board) (r : (Fin 6)) (p : (Fin 6) → (Fin 6)) : Board :=
  fun i s => if s = r then D (p i) s else D i s
def flip (i j : (Fin 6)) : (Fin 6) → (Fin 6) := fun a => if a=i then j else if a=j then i else a

theorem flip_twice (i j a : (Fin 6)) : flip i j (flip i j a) = a := by
  unfold flip
  grind

theorem valid_move {D : Board} (h : Valid D) (r : (Fin 6))
    {p : (Fin 6) → (Fin 6)} (hp : ∀ i j, p i = p j → i=j) : Valid (move D r p) := by
  intro s i j e
  by_cases eq : s=r
  · subst s; simp [move] at e; exact hp i j (h r _ _ e)
  · simp [move,eq] at e; exact h s _ _ e

theorem flip_inj (i j : (Fin 6)) : ∀ a b, flip i j a = flip i j b → a=b := by
  intro a b e
  have := congrArg (flip i j) e
  rwa [flip_twice, flip_twice] at this

variable {G : Column → Prop} {D : Board} {x y z : (Fin 6)}
def In3 (x y z i : (Fin 6)) := i=x ∨ i=y ∨ i=z
def Can (G : Column → Prop) (D : Board) (x y z : (Fin 6)) :=
  ∃ E, Valid E ∧ (∀ i, In3 x y z i → G (E i)) ∧
    (∀ i, ¬In3 x y z i → E i = D i) ∧ (∀ i r, 2 ≤ r → E i r = D i r)

theorem unique_bad (thin : Thin G) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fail : ¬ Can G D x y z) {E : Board} (valid : Valid E)
    (outside : ∀ i, ¬ In3 x y z i → E i = D i)
    (fixed : ∀ i r, 2 ≤ r → E i r = D i r)
    (badY : ¬ G (E y)) (badZ : ¬ G (E z)) : False := by
  let p := fun i => flip y z (flip x y i)
  let q := fun i => flip x y (flip y z i)
  have vp : Valid (move E 0 p) :=
    valid_move valid 0 (fun i j e => flip_inj x y i j (flip_inj y z _ _ e))
  have vq : Valid (move E 0 q) :=
    valid_move valid 0 (fun i j e => flip_inj y z i j (flip_inj x y _ _ e))
  have forced (u : (Fin 6) → (Fin 6)) (vu : Valid (move E 0 u))
      (oy : u y ≠ y) (oz : u z ≠ z) (out : ∀ i, ¬ In3 x y z i → u i = i) :
      ¬ G (move E 0 u x) := by
    intro good
    apply fail
    refine ⟨move E 0 u,vu,?_,?_,?_⟩
    · have step (a : (Fin 6)) (ne : u a ≠ a) (b : ¬ G (E a)) : G (move E 0 u a) := by
        apply thin 0 (Or.inl rfl) (E a) _ _ _ b
        · simp only [move, ↓reduceIte]; exact fun eq => ne (valid 0 _ _ eq.symm)
        · intro s hs; simp [move,hs]
      intro i hi
      rcases hi with rfl|rfl|rfl
      · exact good
      · exact step _ oy badY
      · exact step _ oz badZ
    · intro i hi; funext r; simp [move,out i hi,outside i hi]
    · intro i r hr; simp [move,show r ≠ 0 by omega,fixed i r hr]
  have px : p x = z := by simp [p,flip]
  have qx : q x = y := by simp [q,flip,xy,xz]
  have bp := forced p vp (by simp [p,flip,Ne.symm xy,xy,xz])
    (by simp [p,flip,Ne.symm xz,Ne.symm yz,yz])
    (by intro i hi; unfold In3 at hi; simp [p,flip,show i ≠ x by omega,show i ≠ y by omega,show i ≠ z by omega])
  have bq := forced q vq (by simp [q,flip,Ne.symm xz,Ne.symm yz])
    (by simp [q,flip,Ne.symm yz,Ne.symm xy,xz])
    (by intro i hi; unfold In3 at hi; simp [q,flip,show i ≠ x by omega,show i ≠ y by omega,show i ≠ z by omega])
  apply bq
  apply thin 0 (Or.inl rfl) _ _ _ _ bp
  · simp only [move,↓reduceIte,px,qx]; exact fun e => yz (valid 0 _ _ e.symm)
  · intro s hs; simp [move,hs]

theorem repair (thin : Thin G) (valid : Valid D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Can G D x y z := by
  apply Classical.byContradiction
  intro fail
  have bad : ∃ i, In3 x y z i ∧ ¬ G (D i) := by
    apply Classical.byContradiction
    intro no
    exact fail ⟨D,valid,fun i hi => Classical.byContradiction (fun h => no ⟨i,hi,h⟩),
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  have center (a b c : (Fin 6)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (cover : ∀ i, In3 x y z i ↔ In3 a b c i) (ba : ¬ G (D a)) : False := by
    have no : ¬ Can G D a b c := by
      rintro ⟨E,v,g,o,f⟩
      exact fail ⟨E,v,fun i hi => g i ((cover i).mp hi),
        fun i hi => o i (fun t => hi ((cover i).mpr t)),f⟩
    have bad_partner (r i j : (Fin 6)) (hr : r = 0 ∨ r = 1) (ai : a ≠ i) (aj : a ≠ j)
        (ij : i ≠ j) (cv : ∀ t, In3 x y z t ↔ In3 a i j t) :
        ¬ G (move D r (flip a i) i) := by
      intro good
      let E := move D r (flip a i)
      have v : Valid E := valid_move valid r (flip_inj a i)
      have ga : G (E a) := by
        apply thin r hr _ _ _ _ ba
        · simp only [E,move,↓reduceIte,flip]; exact fun e => ai (valid r _ _ e)
        · intro s hs; simp [E,move,hs]
      have out (t : (Fin 6)) (ht : ¬ In3 x y z t) : E t = D t := by
        rw [cv] at ht; unfold In3 at ht
        funext s; simp [E,move,flip,show t ≠ a by omega,show t ≠ i by omega]
      have fixed (t s : (Fin 6)) (hs : 2 ≤ s) : E t s = D t s := by
        simp [E,move,show s ≠ r by omega]
      have gj : G (E j) := by
        apply Classical.byContradiction
        intro bj
        have re : ¬ Can G D i a j := by
          rintro ⟨F,vf,gf,of',ff⟩
          have eq (t : (Fin 6)) : In3 x y z t ↔ In3 i a j t := by rw [cv]; unfold In3; omega
          exact fail ⟨F,vf,fun t ht => gf t ((eq t).mp ht),
            fun t ht => of' t (fun h => ht ((eq t).mpr h)),ff⟩
        have dj : ¬ G (D j) := by
          have e : E j = D j := by funext s; simp [E,move,flip,Ne.symm aj,Ne.symm ij]
          rwa [e] at bj
        exact unique_bad thin (Ne.symm ai) ij aj re valid (fun _ _ => rfl) (fun _ _ _ => rfl) ba dj
      apply fail
      refine ⟨E,v,?_,out,fixed⟩
      intro t ht; rw [cv] at ht
      rcases ht with rfl|rfl|rfl
      · exact ga
      · exact good
      · exact gj
    let F := move (move D 0 (flip a b)) 1 (flip a c)
    have vf : Valid F := valid_move (valid_move valid 0 (flip_inj a b)) 1 (flip_inj a c)
    have eb : F b = move D 0 (flip a b) b := by
      funext r; simp [F,move,flip,Ne.symm ab,bc]
    have ec : F c = move D 1 (flip a c) c := by
      funext r
      by_cases h : r=1
      · subst r; simp [F,move]
      · simp [F,move,h,flip,Ne.symm ac,Ne.symm bc]
    apply unique_bad thin ab ac bc no vf
    · intro t ht; unfold In3 at ht
      funext r; simp [F,move,flip,show t ≠ a by omega,show t ≠ b by omega,show t ≠ c by omega]
    · intro t r hr; simp [F,move,show r ≠ 0 by omega,show r ≠ 1 by omega]
    · rw [eb]; exact bad_partner 0 b c (Or.inl rfl) ab ac bc cover
    · rw [ec]; exact bad_partner 1 c b (Or.inr rfl) ac ab (Ne.symm bc)
        (by intro t; rw [cover]; unfold In3; omega)
  obtain ⟨i,hi,bi⟩ := bad
  rcases hi with rfl|rfl|rfl
  · exact center _ _ _ xy xz yz (fun _ => Iff.rfl) bi
  · exact center _ _ _ (Ne.symm xy) yz xz (by intro t; unfold In3; omega) bi
  · exact center _ _ _ (Ne.symm xz) (Ne.symm yz) xy (by intro t; unfold In3; omega) bi

theorem six (thin : Thin G) (D : Board) (v : Valid D) :
    ∃ E, Valid E ∧ (∀ i, G (E i)) ∧ ∀ i r, 2 ≤ r → E i r = D i r := by
  obtain ⟨F,vf,gf,_,ff⟩ := repair (x:=0) (y:=1) (z:=2) thin v (by decide) (by decide) (by decide)
  obtain ⟨E,ve,ge,oe,fe⟩ := repair (x:=3) (y:=4) (z:=5) thin vf (by decide) (by decide) (by decide)
  refine ⟨E,ve,?_,fun i r h => (fe i r h).trans (ff i r h)⟩
  intro i
  by_cases h : In3 3 4 5 i
  · exact ge i h
  rw [oe i h]
  apply gf; unfold In3 at h ⊢; omega

#print axioms repair
#print axioms six
end Atlas.Rota
