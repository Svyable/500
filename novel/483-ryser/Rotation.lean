import Excursion

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p q t : Order n} {a b c j k s : Fin n}

/-- Reach a prescribed order, with a swap budget and an absolute hole ceiling. -/
inductive Route (L : Square n) (t : Order n) : Order n → Nat → Prop
  | stop {m} (v : Valid t) (cap : (holes L t).length ≤ 2) : Route L t t m
  | step {p : Order n} {m} (v : Valid p) (cap : (holes L p).length ≤ 2)
      (i j : Fin n) (ne : i ≠ j) (tail : Route L t (swap p i j) m) : Route L t p (m+1)

theorem Route.append {d e : Nat} (r : Route L q p d) (h : Repair L q e) :
    Repair L p (e+d) := by
  induction r with
  | stop => exact Repair.extend h (by omega)
  | step v cap i j ne _ ih => exact .step v cap i j ne ih

structure Cycle3 (p t : Order n) (a b c : Fin n) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  x : t a = p b
  y : t b = p c
  z : t c = p a
  out : ∀ i, i ≠ a → i ≠ b → i ≠ c → t i = p i

theorem Cycle3.turn (r : Cycle3 p t a b c) : Cycle3 p t b c a :=
  ⟨r.bc,r.ca,r.ab,r.y,r.z,r.x,fun i ib ic ia => r.out i ia ib ic⟩

private theorem direct (v : Valid p) (vt : Valid t) (r : Cycle3 p t a b c)
    (one : (holes L p).length = 1) (endcap : (holes L t).length ≤ 2)
    (cap : (holes L (swap p a b)).length ≤ 2) : Route L t p 4 := by
  have e : swap (swap p a b) b c = t := by
    funext i
    by_cases ia : i = a
    · subst i; simp [swap,r.ab,r.ca.symm,r.x]
    by_cases ib : i = b
    · subst i; simp [swap,r.ca,r.bc.symm,r.y]
    by_cases ic : i = c
    · subst i; simp [swap,r.bc.symm,r.ab.symm,r.z]
    simp [swap,ia,ib,ic,r.out i ia ib ic]
  exact .step v (by omega) a b r.ab
    (.step (swap_valid v a b) cap b c r.bc (by rw [e]; exact .stop vt endcap))

private theorem loseTwo (u w : Fin n)
    (keep : ∀ i, sym L p i = u ∨ sym L p i = w ∨ sym L p i ∈ diag L q)
    (miss : ∀ z, z ∈ holes L p → z = u ∨ z = w ∨ z ∈ diag L q) :
    (holes L q).length ≤ 2 := by
  have sub : holes L q ⊆ [u,w] := by
    intro z hz
    have bad := mem_holes.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    by_cases old : z ∈ diag L p
    · obtain ⟨i,_,e⟩ := List.mem_map.mp old
      change sym L p i = z at e
      rw [← e] at bad ⊢
      exact (keep i).imp_right (fun h => h.resolve_right bad)
    exact (miss z (mem_holes.mpr old)).imp_right (fun h => h.resolve_right bad)
  exact (hdnd L q).length_le_of_subset sub

private theorem rigid (hs : holes L p = [s])
    (bad : ¬ (holes L (swap p a b)).length ≤ 2) :
    Single L p a ∧ L a (p b) ≠ s ∧ L b (p a) ≠ s := by
  have stay (i) (ia : i ≠ a) (ib : i ≠ b) :
      sym L p i ∈ diag L (swap p a b) := by
    simpa [sym,swap,ia,ib] using present L (swap p a b) i
  have gone : s ∉ diag L (swap p a b) := by
    intro got
    apply bad
    apply loseTwo (p := p) (sym L p a) (sym L p b)
    · intro i
      by_cases ia : i = a
      · exact .inl (by rw [ia])
      by_cases ib : i = b
      · exact .inr (.inl (by rw [ib]))
      exact .inr (.inr (stay i ia ib))
    · intro z hz
      rw [hs,List.mem_singleton] at hz
      exact .inr (.inr (hz.symm ▸ got))
  have second : swap p a b b = p a := by by_cases h : b = a <;> simp [swap,h]
  refine ⟨?_,fun e => gone (by simpa [sym,swap,e] using present L (swap p a b) a),
    fun e => gone (by simpa [sym,second,e] using present L (swap p a b) b)⟩
  intro i eq
  apply Classical.byContradiction
  intro ia
  apply bad
  apply loseTwo (p := p) s (sym L p b)
  · intro z
    by_cases zb : z = b
    · exact .inr (.inl (by rw [zb]))
    by_cases za : z = a
    · rw [za,eq]
      by_cases ib : i = b
      · exact .inr (.inl (by rw [ib]))
      exact .inr (.inr (stay i ia ib))
    exact .inr (.inr (stay z za zb))
  · simp [hs]

private theorem opposite (lat : Latin L) (v : Valid p) (r : Cycle3 p t a b c)
    (sa : Single L p a) (hs : holes L p = [s]) (ht : holes L t = [s]) :
    L b (p c) = sym L p a := by
  have old : sym L p a ∈ diag L t := by
    apply Classical.byContradiction
    intro no
    have h := mem_holes.mpr no
    rw [ht,List.mem_singleton] at h
    exact mem_holes.mp (show sym L p a ∈ holes L p by simp [hs,h]) (present L p a)
  obtain ⟨i,_,e⟩ := List.mem_map.mp old
  change L i (t i) = L a (p a) at e
  by_cases ia : i = a
  · rw [ia,r.x] at e
    exact False.elim (r.ab.symm (inj v (inj (lat.1 a) e)))
  by_cases ib : i = b
  · rwa [ib,r.y] at e
  by_cases ic : i = c
  · rw [ic,r.z] at e
    exact False.elim (r.ca (inj (lat.2 (p a)) e))
  rw [r.out i ia ib ic] at e
  exact False.elim (ia (sa i e.symm))

private theorem buffer (v : Valid p) (vt : Valid t) (r : Cycle3 p t a b c)
    (hs : holes L p = [s]) (ht : holes L t = [s])
    (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c)
    (ka : k ≠ a) (kb : k ≠ b) (kc : k ≠ c)
    (jk : j ≠ k) (copy : sym L p j = sym L p k)
    (hit : L a (p j) = s) (opp : L b (p c) = sym L p a) : Route L t p 4 := by
  let u := swap p a j
  let w := swap u b c
  let z := swap w a c
  have first : (holes L u).length ≤ 2 := by
    apply loseTwo (p := p) (sym L p a) (sym L p j)
    · intro i
      by_cases ia : i = a
      · exact .inl (by rw [ia])
      by_cases ij : i = j
      · exact .inr (.inl (by rw [ij]))
      exact .inr (.inr (by simpa [sym,u,swap,ia,ij] using present L u i))
    · intro x hx
      rw [hs,List.mem_singleton] at hx
      exact .inr (.inr (by simpa [hx,sym,u,swap,hit] using present L u a))
  have second : (holes L w).length ≤ 2 := by
    apply loseTwo (p := p) (sym L p b) (sym L p c)
    · intro i
      by_cases ib : i = b
      · exact .inl (by rw [ib])
      by_cases ic : i = c
      · exact .inr (.inl (by rw [ic]))
      right; right
      by_cases ia : i = a
      · rw [ia,← opp]
        simpa [sym,w,u,swap,r.ca,jc.symm] using present L w b
      by_cases ij : i = j
      · rw [ij,copy]
        simpa [sym,w,u,swap,ka,kb,kc,jk.symm] using present L w k
      simpa [sym,w,u,swap,ib,ic,ia,ij] using present L w i
    · intro x hx
      rw [hs,List.mem_singleton] at hx
      exact .inr (.inr (by simpa [hx,sym,w,u,swap,r.ab,r.ca.symm,hit] using present L w a))
  have za : z a = t a := by simp [z,w,u,swap,r.bc.symm,r.ab.symm,jb.symm,r.x]
  have zb : z b = t b := by simp [z,w,u,swap,r.ab.symm,r.bc,r.ca,jc.symm,r.y]
  have out (i) (ic : i ≠ c) (ij : i ≠ j) : z i = t i := by
    by_cases ia : i = a
    · rwa [ia]
    by_cases ib : i = b
    · rwa [ib]
    simp [z,w,u,swap,ia,ib,ic,ij,r.out i ia ib ic]
  have third : (holes L z).length ≤ 2 := by
    apply loseTwo (p := t) s (sym L t c)
    · intro i
      by_cases ic : i = c
      · exact .inr (.inl (by rw [ic]))
      right; right
      by_cases ij : i = j
      · have eq : sym L t j = sym L t k := by
          simpa [sym,r.out j ja jb jc,r.out k ka kb kc] using copy
        rw [ij,eq]
        simpa [sym,out k kc jk.symm] using present L z k
      simpa [sym,out i ic ij] using present L z i
    · simp [ht]
  have final : swap z c j = t := by
    funext i
    by_cases ic : i = c
    · subst i; simp [z,w,u,swap,ja,jb,jc,r.z]
    by_cases ij : i = j
    · subst i; simp [z,w,u,swap,jc,r.ca,r.ab,r.ca.symm,r.out j ja jb jc]
    simp [swap,ic,ij,out i ic ij]
  have vu : Valid u := swap_valid v a j
  have vw : Valid w := swap_valid vu b c
  have vz : Valid z := swap_valid vw a c
  have last : Route L t (swap z c j) 0 := by rw [final]; exact .stop vt (by simp [ht])
  exact .step v (by simp [hs]) a j ja.symm (.step vu first b c r.bc
    (.step vw second a c r.ca.symm (.step vz third c j jc.symm last)))

private theorem donor (lat : Latin L) (v : Valid p) (vt : Valid t)
    (r : Cycle3 p t a b c) (hs : holes L p = [s]) (ht : holes L t = [s])
    (sa : Single L p a) (sb : Single L p b) (sc : Single L p c)
    (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c) (hit : L a (p j) = s)
    (no : ¬ Route L t p 4) : Single L p j := by
  intro i eq
  apply Classical.byContradiction
  intro ne
  have ia : i ≠ a := by rintro rfl; exact ja (sa j eq.symm)
  have ib : i ≠ b := by rintro rfl; exact jb (sb j eq.symm)
  have ic : i ≠ c := by rintro rfl; exact jc (sc j eq.symm)
  exact no (buffer v vt r hs ht ja jb jc ia ib ic (Ne.symm ne) eq hit (opposite lat v r sa hs ht))

/-- Any failure to realize the rotation within four swaps forces six
    distinct singleton rows, including three external suppliers. -/
theorem six_forced (lat : Latin L) (v : Valid p) (vt : Valid t)
    (r : Cycle3 p t a b c) (hs : holes L p = [s]) (one : (holes L t).length = 1)
    (no : ¬ Route L t p 4) :
    holes L t = [s] ∧ L b (p c) = sym L p a ∧ L c (p a) = sym L p b ∧
    L a (p b) = sym L p c ∧ ∃ x y z, L a (p x) = s ∧ L b (p y) = s ∧ L c (p z) = s ∧
      [a,b,c,x,y,z].Nodup ∧ ∀ i ∈ [a,b,c,x,y,z], Single L p i := by
  have first : (holes L p).length = 1 := by simp [hs]
  have cap : (holes L t).length ≤ 2 := by omega
  obtain ⟨sa,ab,ba⟩ := rigid hs (fun ok => no (direct v vt r first cap ok))
  obtain ⟨sb,bc,cb⟩ := rigid hs (fun ok => no (direct v vt r.turn first cap ok))
  obtain ⟨sc,ca,ac⟩ := rigid hs (fun ok => no (direct v vt r.turn.turn first cap ok))
  have avoid (i) : L i (p i) ≠ s := by
    intro e
    exact mem_holes.mp (show sym L p i ∈ holes L p by simp [hs,sym,e]) (present L p i)
  have ht : holes L t = [s] := by
    have miss : s ∈ holes L t := by
      apply mem_holes.mpr
      intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      by_cases ia : i = a
      · rw [ia,r.x] at e; exact ab e
      by_cases ib : i = b
      · rw [ib,r.y] at e; exact bc e
      by_cases ic : i = c
      · rw [ic,r.z] at e; exact ca e
      rw [r.out i ia ib ic] at e
      exact avoid i e
    obtain ⟨u,e⟩ := List.length_eq_one_iff.mp one
    rw [e,List.mem_singleton] at miss
    rwa [miss]
  have get (i : Fin n) : ∃ j, L i (p j) = s := by
    obtain ⟨j,_,e⟩ := List.mem_map.mp (((reordered lat v).1 i).symm.subset (List.mem_finRange s))
    exact ⟨j,e⟩
  obtain ⟨x,hx⟩ := get a
  obtain ⟨y,hy⟩ := get b
  obtain ⟨z,hz⟩ := get c
  have off {i j k : Fin n} (e : L i (p j) = s) (m : L i (p k) ≠ s) : j ≠ k :=
    fun h => m (h ▸ e)
  have sep {i j k l : Fin n} (e : L i (p j) = s) (f : L k (p l) = s) (ne : i ≠ k) : j ≠ l := by
    rintro rfl
    exact ne (inj (lat.2 _) (e.trans f.symm))
  have sx := donor lat v vt r hs ht sa sb sc (off hx (avoid a)) (off hx ab) (off hx ac) hx no
  have sy := donor lat v vt r.turn hs ht sb sc sa (off hy (avoid b)) (off hy bc) (off hy ba) hy no
  have sz := donor lat v vt r.turn.turn hs ht sc sa sb (off hz (avoid c)) (off hz ca) (off hz cb) hz no
  refine ⟨ht,opposite lat v r sa hs ht,opposite lat v r.turn sb hs ht,
    opposite lat v r.turn.turn sc hs ht,x,y,z,hx,hy,hz,?_,?_⟩
  · simp [r.ab,r.bc,r.ca.symm,(off hx (avoid a)).symm,(off hx ab).symm,(off hx ac).symm,
      (off hy (avoid b)).symm,(off hy bc).symm,(off hy ba).symm,
      (off hz (avoid c)).symm,(off hz ca).symm,(off hz cb).symm,
      sep hx hy r.ab,sep hy hz r.bc,sep hx hz r.ca.symm]
  · simp [sa,sb,sc,sx,sy,sz]

theorem rotation (lat : Latin L) (v : Valid p) (vt : Valid t)
    (r : Cycle3 p t a b c) (start : (holes L p).length = 1)
    (finish : (holes L t).length = 1) (small : n ≤ 7) : Route L t p 4 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp start
  obtain ⟨_,_,_,_,x,y,z,_,_,_,nd,single⟩ := six_forced lat v vt r hs finish no
  obtain ⟨i,j,ne,e⟩ : ∃ i j, i ≠ j ∧ sym L p i = sym L p j := by
    apply Classical.byContradiction
    intro h
    have uniq : (diag L p).Nodup := by
      apply List.Pairwise.map _ _ (List.nodup_finRange n)
      exact fun i j ne eq => h ⟨i,j,ne,eq⟩
    have pm := Ryser.full uniq (ys := List.finRange n) (fun _ _ => List.mem_finRange _) (by simp [diag])
    have zero := clear (diag_perm.mpr ⟨v,pm⟩)
    omega
  have ni : i ∉ [a,b,c,x,y,z] := fun m => ne (single i m j e).symm
  have nj : j ∉ [a,b,c,x,y,z] := fun m => ne (single j m i e.symm)
  have nd8 : [i,j,a,b,c,x,y,z].Nodup :=
    List.nodup_cons.mpr ⟨fun h => ni ((List.mem_cons.mp h).resolve_left ne),List.nodup_cons.mpr ⟨nj,nd⟩⟩
  have h := nd8.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp at h
  omega
end Ryser.Exchange
