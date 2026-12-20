import Basin
namespace Ryser.Exchange
abbrev I := Fin 7
variable {L : Square 7} {p t : Order 7} {x y z : I}

theorem Repair.extend {n : Nat} {L : Square n} {p : Order n} {d e : Nat} (r : Repair L p d) (h : d ≤ e) : Repair L p e := by
  induction r generalizing e with
  | done tr => exact .done tr
  | step v cap i j ne _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .step v cap i j ne (ih (by omega))

variable {m : Nat}
def Free (L : Square 7) (p : Order 7) (x y : I) :=
  ∀ a, a ∈ diag L p → ∃ r, r ≠ x ∧ r ≠ y ∧ sym L p r = a

structure Bad (L : Square 7) (p t : Order 7) (m : Nat) : Prop where
  v : Valid p
  tr : Transversal L (cols t)
  cap : (holes L p).length ≤ 2
  stuck : Locked L p t ∨ ((diff p t).length ≤ 6 ∧ ∀ d, d ≤ m+5 → ¬ Repair L p d)

theorem Bad.block (b : Bad L p t m) : Blocked L p t := by
  intro i j h
  apply Nat.le_of_not_lt
  intro lt
  obtain lock | ⟨near,fail⟩ := b.stuck
  · exact False.elim (Nat.not_le_of_gt lt (lock.block i j h))
  exact fail 5 (by omega) (.step b.v b.cap i j (by
    intro e
    have eq : swap p i j = p := by
      subst j; funext a; by_cases ai : a = i <;> simp [swap,ai]
    rw [eq] at lt; omega)
    (radius_five (swap_valid b.v i j) b.tr h (by omega) (by decide)))

theorem Bad.size (b : Bad L p t m) :
    (holes L p).length = 2 ∧ 6 ≤ (diff p t).length := by
  obtain lock | ⟨_,fail⟩ := b.stuck
  · exact lock.size b.tr
  exact minimum_distance b.v b.tr b.cap (fun e => fail 0 (by omega) (.done (all_hit b.v e))) b.block

private theorem cover7 (a : List I) (nd : a.Nodup) (len : a.length = 7) (r : I) :
    r ∈ a := (Ryser.full nd (ys := List.finRange 7) (fun _ _ => List.mem_finRange _) (by simpa)).symm.subset
      (List.mem_finRange r)

private theorem repeat_row (b : Bad L p t m) (rows : List I) (nd : rows.Nodup)
    (len : 6 ≤ rows.length) :
    ∃ a c, a ∈ rows ∧ c ∈ rows ∧ a ≠ c ∧ sym L p a = sym L p c := by
  apply Classical.byContradiction
  intro no
  have m : (rows.map (sym L p)).Nodup := by
    have aux (xs : List I) (sub : xs ⊆ rows) (d : xs.Nodup) : (xs.map (sym L p)).Nodup := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        obtain ⟨na,ds⟩ := List.nodup_cons.mp d
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih (fun _ h => sub (by simp [h])) ds⟩
        intro h
        obtain ⟨c,hc,e⟩ := List.mem_map.mp h
        exact no ⟨a,c,sub (by simp),sub (by simp [hc]),by rintro rfl; contradiction,e.symm⟩
    exact aux rows (fun _ h => h) nd
  obtain ⟨a,c,hac,ha,hc⟩ : ∃ a c, a ≠ c ∧ a ∈ holes L p ∧ c ∈ holes L p := by
    have h := b.size.1
    have d := hdnd L p
    revert h d
    generalize holes L p = l
    match l with
    | a::c::l => intro _ d; exact ⟨a,c,by simp at d; exact d.1.1,by simp,by simp⟩
    | [] | [_] => simp
  have miss (s : I) (h : s ∈ holes L p) : s ∉ rows.map (sym L p) := by
    intro hm
    obtain ⟨r,_,e⟩ := List.mem_map.mp hm
    exact mem_holes.mp h (e ▸ present L p r)
  have u : (a::c::rows.map (sym L p)).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,hac,miss a ha,miss c hc,m]; simp
  have le := u.length_le_of_subset (l₂ := List.finRange 7) (fun _ _ => List.mem_finRange _)
  simp at le
  omega

private theorem fixed_unique (b : Bad L p t m) {i j : I} (hi : i ∉ diff p t)
    (hj : j ∉ diff p t) : i = j := by
  apply Classical.byContradiction
  intro ne
  have nd : (i::j::diff p t).Nodup := by
    rw [List.nodup_cons,List.mem_cons,List.nodup_cons]
    exact ⟨by simp [ne,hi],hj,(List.nodup_finRange _).filter _⟩
  have le := nd.length_le_of_subset (l₂ := List.finRange 7) (fun _ _ => List.mem_finRange _)
  simp at le
  have := b.size.2
  omega

private theorem free_pair (b : Bad L p t m) :
    ∃ x y, x ≠ y ∧ x ∈ diff p t ∧ y ∈ diff p t ∧ Free L p x y := by
  obtain ⟨a,c,_,_,ac,e⟩ := repeat_row b (List.finRange 7) (List.nodup_finRange _) (by simp)
  have pick (i j : I) (ij : i ≠ j) (h : sym L p i = sym L p j) :
      ∃ x r, x ∈ diff p t ∧ r ≠ x ∧ sym L p x = sym L p r := by
    by_cases hi : i ∈ diff p t
    · exact ⟨i,j,hi,Ne.symm ij,h⟩
    exact ⟨j,i,Classical.byContradiction (fun hj => ij (fixed_unique b hi hj)),ij,h.symm⟩
  obtain ⟨x,r,dx,rx,ex⟩ := pick a c ac e
  obtain ⟨i,j,hi,hj,ij,h⟩ := repeat_row b ((List.finRange 7).erase x)
    ((List.nodup_finRange _).erase _) (by rw [List.length_erase_of_mem (List.mem_finRange x)]; simp)
  have nx : x ∉ (List.finRange 7).erase x := (List.nodup_finRange _).not_mem_erase
  have ix : i ≠ x := by rintro rfl; contradiction
  have jx : j ≠ x := by rintro rfl; contradiction
  obtain ⟨y,z,dy,yx,zy,zx,ey⟩ : ∃ y z, y ∈ diff p t ∧ y ≠ x ∧ z ≠ y ∧ z ≠ x ∧
      sym L p y = sym L p z := by
    by_cases d : i ∈ diff p t
    · exact ⟨i,j,d,ix,Ne.symm ij,jx,h⟩
    exact ⟨j,i,Classical.byContradiction (fun dj => ij (fixed_unique b d dj)),jx,ij,ix,h.symm⟩
  refine ⟨x,y,Ne.symm yx,dx,dy,?_⟩
  intro s hs
  obtain ⟨w,_,ew⟩ := List.mem_map.mp hs
  change sym L p w = s at ew
  obtain ⟨v,vx,ev⟩ : ∃ v, v ≠ x ∧ sym L p v = s := by
    by_cases wx : w = x
    · subst w; exact ⟨r,rx,ex.symm.trans ew⟩
    exact ⟨w,wx,ew⟩
  by_cases vy : v = y
  · subst v; exact ⟨z,zx,zy,ey.symm.trans ev⟩
  exact ⟨v,vx,vy,ev⟩

private theorem shift (b : Bad L p t (m+1)) (xy : x ≠ y) (dx : x ∈ diff p t)
    (dy : y ∈ diff p t) (fr : Free L p x y) :
    Bad L (swap p x y) t m ∧ holes L (swap p x y) ⊆ holes L p := by
  have sub : holes L (swap p x y) ⊆ holes L p := by
    intro a ha
    apply mem_holes.mpr
    intro old
    obtain ⟨r,rx,ry,e⟩ := fr a old
    exact mem_holes.mp ha (e ▸ (show sym L p r ∈ diag L (swap p x y) by simpa [sym,swap,rx,ry] using present L (swap p x y) r))
  have le := Nat.le_trans ((hdnd L _).length_le_of_subset sub) b.cap
  have subd : (diff (swap p x y) t).length ≤ (diff p t).length := by
    have nd : (diff (swap p x y) t).Nodup := (List.nodup_finRange _).filter _
    apply nd.length_le_of_subset
    intro a ha
    by_cases ax : a = x
    · rwa [ax]
    by_cases ay : a = y
    · rwa [ay]
    simpa [in_diff,swap,ax,ay] using ha
  refine ⟨⟨swap_valid b.v x y,b.tr,le,?_⟩,sub⟩
  obtain lock | ⟨near,fail⟩ := b.stuck
  · exact .inl (lock.next x y le subd)
  exact .inr ⟨Nat.le_trans subd near,fun d hd h => fail (d+1) (by omega) (.step b.v b.cap x y xy h)⟩

private theorem protect (b : Bad L p t (m+1)) (xy : x ≠ y) (dx : x ∈ diff p t)
    (dy : y ∈ diff p t) (fr : Free L p x y) {a c d : I} (h : Fix L p t a c d) (w : I) (hw : w = c ∨ w = d) :
      w ≠ x ∧ w ≠ y ∧ (∀ r, sym L p w = sym L p r → r = w) ∧ sym L p w ≠ sym L (swap p x y) x := by
    let q := swap p x y
    obtain ⟨bq,sub⟩ := shift b xy dx dy fr
    have hp := Ryser.full (hdnd L q) sub (bq.size.1.trans b.size.1.symm)
    have bad := Nat.not_le_of_gt (less h.left h.right h.src)
    have guard := singleton_barrier h b.cap (fun ok => bad (b.block c d ok))
    have keep (z : I) (hz : z = c ∨ z = d) : z ≠ x ∧ z ≠ y ∧ q z = p z := by
      obtain ⟨r,rx,ry,e⟩ := fr _ (present L p z)
      have eq := guard z r hz e.symm
      subst r
      exact ⟨rx,ry,by simp [q,swap,rx,ry]⟩
    obtain ⟨wx,wy,we⟩ := keep w hw
    have ec := (keep c (.inl rfl)).2.2
    have ed := (keep d (.inr rfl)).2.2
    have hq : Fix L q t a c d := ⟨hp.symm.subset h.miss,ed.trans h.src,h.label,h.ne,
      by simpa [in_diff,ec] using h.left,by simpa [in_diff,ed] using h.right⟩
    refine ⟨wx,wy,fun a => guard w a hw,?_⟩
    intro e
    have guard' := singleton_barrier hq bq.cap (fun ok =>
      Nat.not_le_of_gt (less hq.left hq.right hq.src) (bq.block c d ok))
    exact wx (guard' w x hw (by simpa [sym,q,show swap p x y w = p w from we] using e)).symm

private theorem same (lat : Latin L) (b : Bad L p t (m+1)) (xy : x ≠ y) (dx : x ∈ diff p t)
    (dy : y ∈ diff p t) (fr : Free L p x y) : sym L p x = sym L p y ∧
    ∀ z, x ≠ z → z ∈ diff p t → Free L p x z → z = y := by
  obtain ⟨s,u,hs⟩ : ∃ s u, holes L p = [s,u] := by
    have h := b.size.1
    revert h
    generalize holes L p = l
    match l with
    | [a,c] => exact fun _ => ⟨a,c,rfl⟩
    | [] | [_] | _::_::_::_ => simp
  have su : s ≠ u := by have h := hdnd L p; simpa [hs] using h
  obtain ⟨i,j,f⟩ := chooseFix b.v b.tr (s := s) (by simp [hs])
  obtain ⟨k,l,g⟩ := chooseFix b.v b.tr (s := u) (by simp [hs])
  let q := swap p x y
  obtain ⟨bq,sub⟩ := shift b xy dx dy fr
  have hp := Ryser.full (hdnd L q) sub (bq.size.1.trans b.size.1.symm)
  have ik : i ≠ k := by rintro rfl; exact su (f.label.symm.trans g.label)
  have jl : j ≠ l := by
    rintro rfl
    exact ik (inj (diag_perm.mp b.tr).1 (f.src.symm.trans g.src))
  obtain ⟨r,ri,rj,hr⟩ : ∃ r, r ≠ i ∧ r ≠ j ∧ (r = k ∨ r = l) := by
    by_cases kj : k = j
    · by_cases li : l = i
      · have hu := (Fix.blocked f (u := u) (by simp [hs]) (fun h =>
          Nat.not_le_of_gt (less f.left f.right f.src) (b.block i j h))).1
        apply False.elim (mem_holes.mp hu _)
        rw [← g.label]
        have src : p i = t j := by simpa [li,kj] using g.src
        simpa [sym,swap,f.ne.symm,src,kj] using present L (swap p i j) j
      exact ⟨l,li,Ne.symm jl,.inr rfl⟩
    exact ⟨k,Ne.symm ik,kj,.inl rfl⟩
  obtain ⟨ix,iy,ui,ni⟩ := protect b xy dx dy fr f i (.inl rfl)
  obtain ⟨jx,jy,uj,nj⟩ := protect b xy dx dy fr f j (.inr rfl)
  obtain ⟨rx,ry,ur,nr⟩ := protect b xy dx dy fr g r hr
  change sym L p i ≠ sym L q x at ni
  change sym L p j ≠ sym L q x at nj
  change sym L p r ≠ sym L q x at nr
  have sep (a : I) (m : a ∈ holes L p) (w : I) : a ≠ sym L p w :=
    fun e => mem_holes.mp m (e.symm ▸ present L p w)
  have absent (a : I) (m : a ∈ holes L p) : sym L q x ≠ a :=
    fun e => mem_holes.mp (hp.symm.subset m) (e ▸ present L q x)
  have ax : sym L q x ≠ sym L p x := by
    simp only [sym,q,swap,ite_true]
    exact fun e => xy (inj b.v (inj (lat.1 x) e)).symm
  have ay : sym L q x ≠ sym L p y := by
    simp only [sym,q,swap,ite_true]
    exact fun e => xy (inj (lat.2 (p y)) e)
  constructor
  · apply Classical.byContradiction
    intro ne
    have nd : [s,u,sym L p i,sym L p j,sym L p r,sym L p x,sym L p y].Nodup := by
      simp [su,sep s f.miss,sep u g.miss,ne]
      grind [Fix]
    have h := cover7 _ nd rfl (sym L q x)
    simp [absent s f.miss, absent u g.miss, Ne.symm ni,Ne.symm nj,Ne.symm nr,ax,ay] at h
  intro z xz dz fz
  obtain ⟨bz,sz⟩ := shift b xz dx dz fz
  have pz := Ryser.full (hdnd L _) sz (bz.size.1.trans b.size.1.symm)
  have nz := (protect b xz dx dz fz f i (.inl rfl)).2.2.2
  have nz' := (protect b xz dx dz fz f j (.inr rfl)).2.2.2
  have nz'' := (protect b xz dx dz fz g r hr).2.2.2
  have az : sym L (swap p x z) x ≠ sym L p x := by
    simp only [sym,swap,ite_true]
    exact fun e => xz (inj b.v (inj (lat.1 x) e)).symm
  have absent' (a : I) (m : a ∈ holes L p) : sym L (swap p x z) x ≠ a :=
    fun e => mem_holes.mp (pz.symm.subset m) (e ▸ present L _ x)
  have nd : [s,u,sym L p i,sym L p j,sym L p r,sym L p x,sym L q x].Nodup := by
    simp [su,sep s f.miss,sep u g.miss,Ne.symm (absent s f.miss),Ne.symm (absent u g.miss),Ne.symm ax]
    grind [Fix]
  have h := cover7 _ nd rfl (sym L (swap p x z) x)
  simp [absent' s f.miss, absent' u g.miss,Ne.symm nz,Ne.symm nz',Ne.symm nz'',az] at h
  simp only [sym,q,swap,ite_true] at h
  exact inj b.v (inj (lat.1 x) h)

private theorem after (b : Bad L p t (m+1)) (xy : x ≠ y) (dx : x ∈ diff p t)
    (dy : y ∈ diff p t) (fr : Free L p x y) :
    Bad L (swap p x y) t m ∧ x ∈ diff (swap p x y) t ∧ y ∈ diff (swap p x y) t ∧
      Free L (swap p x y) x y := by
  obtain ⟨bq,sub⟩ := shift b xy dx dy fr
  have hp := Ryser.full (hdnd L _) sub (bq.size.1.trans b.size.1.symm)
  have keep : diff (swap p x y) t ⊆ diff p t := by
    intro a ha
    by_cases ax : a = x
    · rwa [ax]
    by_cases ay : a = y
    · rwa [ay]
    simpa [in_diff,swap,ax,ay] using ha
  have nd : (diff (swap p x y) t).Nodup := (List.nodup_finRange _).filter _
  have pm := Ryser.full nd keep (Nat.le_antisymm (nd.length_le_of_subset keep) (b.block x y bq.cap))
  refine ⟨bq,pm.symm.subset dx,pm.symm.subset dy,?_⟩
  intro a ha
  have old : a ∈ diag L p := by
    apply Classical.byContradiction
    exact fun h => mem_holes.mp (hp.symm.subset (mem_holes.mpr h)) ha
  obtain ⟨r,rx,ry,e⟩ := fr a old
  exact ⟨r,rx,ry,by simpa [sym,swap,rx,ry] using e⟩

private theorem anchor (lat : Latin L) (b : Bad L p t (m+1)) (xy : x ≠ y) (dx : x ∈ diff p t)
    (dy : y ∈ diff p t) (fr : Free L p x y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ diff p t ∧ sym L p z = sym L p x := by
  obtain ⟨z,zx,zy,e⟩ := fr _ (present L p x)
  refine ⟨z,zx,zy,?_,e⟩
  intro dz
  have a := (same lat b xy dx dy fr).1
  have fr' : Free L p x z := by
    intro c hc
    obtain ⟨r,rx,ry,er⟩ := fr c hc
    by_cases rz : r = z
    · subst r
      exact ⟨y,Ne.symm xy,Ne.symm zy,a.symm.trans (e.symm.trans er)⟩
    exact ⟨r,rx,rz,er⟩
  exact zy ((same lat b xy dx dy fr).2 z (Ne.symm zx) dz fr')

private theorem impossible (lat : Latin L) (b : Bad L p t 2) : False := by
  obtain ⟨a,c,ne,da,dc,fr⟩ := free_pair b
  obtain ⟨r,ra,rc,dr,e⟩ := anchor lat b ne da dc fr
  obtain ⟨bq,da',dc',fr'⟩ := after b ne da dc fr
  obtain ⟨w,wa,wc,dw,h⟩ := anchor lat bq ne da' dc' fr'
  have ew : w ∉ diff p t := by simpa [in_diff,swap,wa,wc] using dw
  have rw' := fixed_unique b dr ew
  subst w
  simp only [sym,swap,ra,rc,ite_true] at h
  exact ne (inj b.v (inj (lat.1 a) (e.symm.trans h)))

theorem unlocked_seven (lat : Latin L) (tr : Transversal L (cols t)) :
    ¬ Locked L p t := by
  rintro ⟨S,h,e⟩
  exact impossible (p := p) (t := t) lat ⟨h.valid p e,tr,h.cap p e,.inl ⟨S,h,e⟩⟩

theorem six_bridge (lat : Latin L) (v : Valid p) (tr : Transversal L (cols t))
    (cap : (holes L p).length ≤ 2) (near : (diff p t).length ≤ 6) :
    Repair L p 7 := by
  apply Classical.byContradiction
  intro no
  exact impossible (p := p) (t := t) lat ⟨v,tr,cap,.inr ⟨near,fun d hd r => no (r.extend hd)⟩⟩

theorem seven_bridge (lat : Latin L) (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) : Repair L p 8 := by
  obtain ⟨i,j,ne,h,dec⟩ := advance v tr (by omega) (by omega) (.inr one)
  have bound : (diff p t).length ≤ 7 :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  exact .step v (by omega) i j ne (six_bridge lat (swap_valid v i j) tr h (by omega))


end Ryser.Exchange
