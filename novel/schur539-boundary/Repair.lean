import Lean

namespace SchurRepair

def Edits (old new : Nat → Nat) (N : Nat) : List Nat :=
  (List.range N).filter (fun i => decide (0 < i ∧ old i ≠ new i))

def Disj (a b : List Nat) : Prop :=
  (a.all (fun x => !(b.contains x))) = true

instance (a b : List Nat) : Decidable (Disj a b) := by
  unfold Disj
  infer_instance

theorem disj_mem {a b : List Nat} (h : Disj a b) {x : Nat}
    (ha : x ∈ a) (hb : x ∈ b) : False := by
  have hh := List.all_eq_true.mp h x ha
  simp [hb] at hh

theorem charge (blocks : List (List Nat)) (edits : List Nat)
    (hd : blocks.Pairwise Disj)
    (hh : ∀ b, b ∈ blocks → ∃ x, x ∈ b ∧ x ∈ edits) :
    blocks.length ≤ edits.length := by
  induction blocks generalizing edits with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨x, hx, hxe⟩ := hh b (by simp)
    have hd' := List.pairwise_cons.mp hd
    have ht : ∀ b', b' ∈ bs → ∃ y, y ∈ b' ∧ y ∈ edits.erase x := by
      intro b' hb'
      obtain ⟨y, hy, hye⟩ := hh b' (by simp [hb'])
      have hyx : y ≠ x := by
        intro he
        subst y
        exact disj_mem (hd'.1 b' hb') hx hy
      exact ⟨y, hy, (List.mem_erase_of_ne hyx).2 hye⟩
    have hl := ih (edits.erase x) hd'.2 ht
    rw [List.length_erase_of_mem hxe] at hl
    simp only [List.length_cons]
    have hp : 0 < edits.length := by
      cases edits with
      | nil => simp at hxe
      | cons => simp
    omega

def SchurFree (f : Nat → Nat) (N : Nat) : Prop :=
  ∀ x y : Nat, 0 < x → 0 < y → x+y ≤ N →
    ¬ (f x = f y ∧ f y = f (x+y))

def pts (t : Nat × Nat) : List Nat := [t.1, t.2, t.1+t.2]

def support (t : Nat × Nat) (fixed : Nat) : List Nat :=
  (pts t).filter (fun i => decide (i ≠ fixed))

def good (old : Nat → Nat) (N fixed c : Nat) (t : Nat × Nat) : Bool :=
  decide (0 < t.1 ∧ 0 < t.2 ∧ t.1+t.2 ≤ N) &&
  (support t fixed).all (fun i => decide (0 < i ∧ i < N ∧ old i = c))

theorem hit (old new : Nat → Nat) (N fixed c : Nat) (t : Nat × Nat)
    (hf : SchurFree new N) (hc : new fixed = c)
    (hg : good old N fixed c t = true) :
    ∃ i, i ∈ support t fixed ∧ i ∈ Edits old new N := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hr, hs⟩ := hg
  apply Classical.byContradiction
  intro hno
  have he : ∀ i, i ∈ pts t → new i = c := by
    intro i hi
    by_cases hif : i = fixed
    · simpa [hif] using hc
    · have hmem : i ∈ support t fixed := by
        simp [support, hi, hif]
      have ho := List.all_eq_true.mp hs i hmem
      simp only [decide_eq_true_eq] at ho
      have hne : old i = new i := by
        apply Classical.byContradiction
        intro hn
        apply hno
        refine ⟨i, hmem, ?_⟩
        simp [Edits, ho.1, ho.2.1, hn]
      exact hne.symm.trans ho.2.2
  exact hf t.1 t.2 hr.1 hr.2.1 hr.2.2
    ⟨(he t.1 (by simp [pts])).trans (he t.2 (by simp [pts])).symm,
     (he t.2 (by simp [pts])).trans (he (t.1+t.2) (by simp [pts])).symm⟩

end SchurRepair

#print axioms SchurRepair.charge
#print axioms SchurRepair.hit

namespace SchurRepair

theorem packed (old new : Nat → Nat) (N c fixed d : Nat)
    (base extra : List (Nat × Nat))
    (hf : SchurFree new N) (hc : new N = c) (hd : new fixed = d)
    (hb : base.all (good old N N c) = true)
    (he : extra.all (good old N fixed d) = true)
    (hdis : ((base.map (fun t => support t N)) ++
      (extra.map (fun t => support t fixed))).Pairwise Disj) :
    base.length + extra.length ≤ (Edits old new N).length := by
  let blocks := (base.map (fun t => support t N)) ++
    (extra.map (fun t => support t fixed))
  have hhit : ∀ b, b ∈ blocks → ∃ i, i ∈ b ∧ i ∈ Edits old new N := by
    intro b hmem
    have hm := List.mem_append.mp hmem
    cases hm with
    | inl hm =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      exact hit old new N N c t hf hc (List.all_eq_true.mp hb t ht)
    | inr hm =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      exact hit old new N fixed d t hf hd (List.all_eq_true.mp he t ht)
  have h := charge blocks (Edits old new N) hdis hhit
  simpa [blocks] using h

end SchurRepair
#print axioms SchurRepair.packed


/-! The source words are by Adam McKenna, CC BY 4.0, repository mysticflounder/schur-538 at 47c01b341b74ef5620c5e3f858c527cd266e212b. The new result is a lower bound on recoloring distance from each fixed word, not a 539 construction. -/
namespace SchurRepair
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oldA (i : Nat) : Nat := (#[0, 1, 2, 1, 4, 5, 3, 2, 1, 5, 1, 4, 1, 5, 4, 5, 5, 2, 2, 1, 4, 1, 2, 1, 3, 1, 2, 2, 3, 4, 4, 2, 1, 5, 1, 4, 1, 3, 4, 3, 5, 2, 3, 1, 5, 1, 2, 4, 4, 1, 2, 2, 5, 4, 1, 3, 1, 3, 5, 3, 2, 2, 5, 1, 5, 1, 4, 1, 3, 1, 2, 2, 3, 3, 4, 2, 1, 3, 1, 4, 2, 5, 5, 5, 2, 2, 3, 1, 3, 1, 2, 3, 4, 5, 2, 2, 1, 4, 4, 2, 1, 5, 1, 3, 3, 5, 3, 1, 3, 1, 4, 1, 5, 5, 2, 4, 4, 3, 2, 2, 1, 3, 1, 2, 2, 4, 3, 2, 2, 1, 5, 1, 5, 1, 4, 3, 5, 3, 3, 2, 1, 4, 1, 2, 1, 6, 1, 4, 2, 4, 5, 3, 2, 1, 5, 1, 4, 1, 5, 4, 5, 5, 1, 2, 1, 4, 1, 2, 1, 6, 3, 6, 2, 1, 4, 1, 2, 1, 6, 1, 4, 5, 6, 4, 1, 5, 1, 6, 1, 6, 1, 6, 2, 6, 6, 6, 6, 1, 4, 1, 3, 1, 6, 5, 6, 4, 6, 5, 1, 6, 1, 4, 1, 6, 6, 6, 2, 6, 6, 1, 6, 1, 6, 1, 6, 2, 6, 6, 6, 6, 1, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 1, 6, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 1, 6, 1, 6, 6, 6, 6, 6, 6, 2, 6, 1, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6, 1, 6, 6, 6, 6, 5, 6, 4, 6, 5, 6, 1, 3, 1, 4, 1, 6, 6, 6, 6, 2, 6, 1, 6, 1, 6, 1, 5, 6, 4, 6, 5, 4, 1, 6, 1, 2, 1, 4, 1, 2, 6, 3, 6, 1, 2, 1, 4, 1, 2, 1, 5, 6, 4, 5, 1, 4, 1, 5, 1, 2, 3, 5, 4, 2, 4, 1, 6, 1, 2, 1, 4, 1, 2, 3, 3, 5, 1, 4, 1, 5, 1, 5, 1, 2, 2, 3, 4, 2, 2, 1, 3, 1, 2, 2, 3, 4, 4, 2, 5, 5, 1, 4, 1, 3, 1, 3, 5, 2, 3, 1, 5, 1, 2, 4, 4, 1, 2, 2, 5, 4, 3, 2, 1, 3, 1, 3, 2, 2, 5, 5, 5, 2, 4, 1, 3, 1, 2, 4, 3, 3, 2, 2, 1, 3, 1, 4, 1, 5, 1, 5, 2, 2, 3, 5, 3, 1, 3, 1, 4, 5, 2, 2, 1, 4, 4, 2, 1, 5, 1, 3, 2, 5, 3, 4, 3, 1, 4, 1, 5, 1, 2, 4, 4, 3, 2, 2, 1, 3, 1, 2, 1, 4, 1, 2, 2, 5, 5, 4, 5, 1, 4, 1, 5, 1, 2, 3, 5, 4, 1, 2, 1] : Array Nat).getD i 0
def baseA1 : List (Nat × Nat) := [(1, 538), (3, 536), (8, 531), (10, 529), (12, 527), (19, 520), (21, 518), (23, 516), (25, 514), (32, 507), (34, 505), (36, 503), (43, 496), (45, 494), (49, 490), (54, 485), (56, 483), (63, 476), (65, 474), (67, 472), (69, 470), (76, 463), (78, 461), (87, 452), (89, 450), (96, 443), (100, 439), (102, 437), (107, 432), (109, 430), (111, 428), (120, 419), (122, 417), (129, 410), (131, 408), (133, 406), (140, 399), (142, 397), (144, 395), (146, 393), (153, 386), (155, 384), (157, 382), (162, 377), (164, 375), (166, 373), (168, 371), (173, 366), (175, 364), (177, 362), (179, 360), (186, 353), (188, 351), (190, 349), (197, 342), (199, 340), (201, 338), (212, 327), (223, 316), (234, 305)]
def baseA2 : List (Nat × Nat) := [(2, 537), (7, 532), (17, 522), (18, 521), (22, 517), (26, 513), (27, 512), (31, 508), (41, 498), (46, 493), (50, 489), (51, 488), (60, 479), (61, 478), (70, 469), (71, 468), (75, 464), (80, 459), (84, 455), (85, 454), (90, 449), (94, 445), (95, 444), (99, 440), (114, 425), (118, 421), (119, 420), (123, 416), (124, 415), (127, 412), (128, 411), (139, 400), (143, 396), (148, 391), (152, 387), (163, 376), (167, 372), (172, 367), (176, 363), (192, 347), (216, 323), (225, 314)]
def baseA3 : List (Nat × Nat) := [(6, 533), (24, 515), (28, 511), (37, 502), (39, 500), (42, 497), (55, 484), (57, 482), (59, 480), (68, 471), (72, 467), (73, 466), (77, 462), (86, 453), (88, 451), (91, 448), (103, 436), (106, 433), (108, 431), (117, 422), (121, 418), (126, 413), (137, 402), (138, 401), (151, 388), (170, 369), (200, 339), (249, 290)]
def baseA4 : List (Nat × Nat) := [(4, 535), (11, 528), (14, 525), (20, 519), (29, 510), (30, 509), (35, 504), (38, 501), (47, 492), (48, 491), (53, 486), (66, 473), (74, 465), (79, 460), (92, 447), (97, 442), (98, 441), (110, 429), (115, 424), (116, 423), (125, 414), (134, 405), (141, 398), (147, 392), (149, 390), (156, 383), (159, 380), (165, 374), (174, 365), (180, 359), (183, 356), (198, 341), (205, 334)]
def baseA5 : List (Nat × Nat) := [(5, 534), (9, 530), (13, 526), (15, 524), (16, 523), (33, 506), (40, 499), (44, 495), (52, 487), (58, 481), (62, 477), (64, 475), (81, 458), (82, 457), (83, 456), (93, 446), (101, 438), (105, 434), (112, 427), (113, 426), (130, 409), (132, 407), (136, 403), (150, 389), (154, 385), (158, 381), (161, 378), (181, 358), (185, 354), (203, 336), (207, 332)]
def baseA6 : List (Nat × Nat) := [(145, 394), (169, 370), (171, 368), (178, 361), (182, 357), (187, 352), (189, 350), (191, 348), (193, 346), (194, 345), (195, 344), (196, 343), (202, 337), (204, 335), (206, 333), (209, 330), (213, 326), (214, 325), (215, 324), (217, 322), (218, 321), (220, 319), (222, 317), (224, 315), (226, 313), (227, 312), (228, 311), (229, 310), (231, 308), (233, 306), (235, 304), (236, 303), (237, 302), (238, 301), (239, 300), (240, 299), (242, 297), (243, 296), (244, 295), (245, 294), (246, 293), (247, 292), (248, 291), (250, 289), (251, 288), (253, 286), (255, 284), (256, 283), (257, 282), (258, 281), (259, 280), (260, 279), (261, 278), (262, 277), (263, 276), (264, 275), (265, 274), (266, 273), (267, 272), (268, 271), (269, 270)]
def extraA3_68_1 : List (Nat × Nat) := [(34, 34), (1, 67), (3, 65), (8, 68), (10, 68), (12, 56), (19, 49), (21, 68), (23, 45), (25, 43), (32, 36)]
theorem caseA3_68_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 68 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 68 1 baseA3 extraA3_68_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_68_2 : List (Nat × Nat) := [(2, 68), (7, 61), (17, 51), (18, 50), (22, 46), (26, 68), (27, 41), (31, 68), (60, 68), (68, 71), (68, 75)]
theorem caseA3_68_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 68 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 68 2 baseA3 extraA3_68_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_68_4 : List (Nat × Nat) := [(11, 68), (20, 48), (29, 68), (30, 38), (47, 68), (66, 68), (68, 356), (68, 374), (68, 392), (68, 405), (68, 423)]
theorem caseA3_68_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 68 = 4) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 68 4 baseA3 extraA3_68_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_68_5 : List (Nat × Nat) := [(68, 68), (13, 68), (15, 68), (16, 52), (33, 68), (44, 68), (62, 68), (64, 68), (68, 82), (68, 93), (68, 113)]
theorem caseA3_68_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 68 = 5) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 68 5 baseA3 extraA3_68_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_68_6 : List (Nat × Nat) := [(68, 145), (68, 169), (68, 171), (68, 178), (68, 182), (68, 187), (68, 189), (68, 191), (68, 193), (68, 194), (68, 195)]
theorem caseA3_68_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 68 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 68 6 baseA3 extraA3_68_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_471_1 : List (Nat × Nat) := [(1, 470), (3, 471), (8, 463), (10, 461), (12, 471), (19, 452), (21, 450), (23, 471), (25, 471), (32, 439), (34, 437)]
theorem caseA3_471_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 471 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 471 1 baseA3 extraA3_471_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_471_2 : List (Nat × Nat) := [(2, 469), (7, 464), (17, 454), (18, 471), (22, 449), (26, 445), (27, 444), (31, 440), (41, 471), (46, 425), (50, 421)]
theorem caseA3_471_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 471 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 471 2 baseA3 extraA3_471_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_471_4 : List (Nat × Nat) := [(11, 460), (20, 471), (29, 442), (30, 441), (38, 471), (47, 424), (48, 423), (66, 405), (79, 392), (97, 374), (115, 356)]
theorem caseA3_471_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 471 = 4) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 471 4 baseA3 extraA3_471_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_471_5 : List (Nat × Nat) := [(13, 458), (15, 456), (16, 471), (33, 438), (44, 427), (52, 471), (62, 409), (64, 407), (82, 389), (93, 378), (113, 358)]
theorem caseA3_471_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 471 = 5) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 471 5 baseA3 extraA3_471_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA3_471_6 : List (Nat × Nat) := [(145, 326), (169, 302), (171, 300), (178, 293), (182, 289), (187, 284), (189, 282), (191, 280), (193, 278), (194, 277), (195, 276)]
theorem caseA3_471_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 471 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 3 471 6 baseA3 extraA3_471_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_20_1 : List (Nat × Nat) := [(10, 10), (1, 19), (3, 20), (8, 12), (20, 25), (20, 34)]
theorem caseA4_20_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 20 1 baseA4 extraA4_20_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_20_2 : List (Nat × Nat) := [(2, 18), (7, 20), (20, 26), (20, 31), (20, 41), (20, 50)]
theorem caseA4_20_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 20 2 baseA4 extraA4_20_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_20_3 : List (Nat × Nat) := [(20, 37), (20, 39), (20, 68), (20, 86), (20, 117), (20, 402)]
theorem caseA4_20_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 3) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 20 3 baseA4 extraA4_20_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_20_5 : List (Nat × Nat) := [(20, 20), (5, 15), (13, 20), (20, 44), (20, 62), (20, 81)]
theorem caseA4_20_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 5) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 20 5 baseA4 extraA4_20_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_20_6 : List (Nat × Nat) := [(20, 169), (20, 171), (20, 182), (20, 193), (20, 194), (20, 195)]
theorem caseA4_20_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 20 6 baseA4 extraA4_20_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_519_1 : List (Nat × Nat) := [(1, 518), (3, 516), (8, 519), (10, 519), (12, 507), (19, 519)]
theorem caseA4_519_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 519 1 baseA4 extraA4_519_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_519_2 : List (Nat × Nat) := [(2, 517), (7, 512), (18, 519), (26, 493), (31, 488), (41, 478)]
theorem caseA4_519_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 519 2 baseA4 extraA4_519_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_519_3 : List (Nat × Nat) := [(37, 482), (39, 480), (57, 462), (68, 451), (86, 433), (88, 431)]
theorem caseA4_519_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 3) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 519 3 baseA4 extraA4_519_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_519_5 : List (Nat × Nat) := [(5, 519), (13, 506), (15, 519), (44, 475), (62, 457), (81, 438)]
theorem caseA4_519_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 5) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 519 5 baseA4 extraA4_519_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA4_519_6 : List (Nat × Nat) := [(169, 350), (171, 348), (182, 337), (189, 330), (191, 328), (193, 326)]
theorem caseA4_519_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 4 519 6 baseA4 extraA4_519_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_33_1 : List (Nat × Nat) := [(1, 32), (3, 33), (8, 25), (10, 23), (12, 21), (33, 34), (33, 43), (33, 45)]
theorem caseA5_33_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 33 1 baseA5 extraA5_33_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_33_2 : List (Nat × Nat) := [(2, 31), (7, 26), (17, 33), (18, 33), (27, 33), (33, 61), (33, 85), (33, 90)]
theorem caseA5_33_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 33 2 baseA5 extraA5_33_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_33_3 : List (Nat × Nat) := [(6, 33), (24, 33), (33, 55), (33, 73), (33, 104), (33, 369), (33, 418), (33, 433)]
theorem caseA5_33_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 3) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 33 3 baseA5 extraA5_33_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_33_4 : List (Nat × Nat) := [(33, 33), (4, 29), (14, 33), (20, 33), (33, 92), (33, 116), (33, 141), (33, 147)]
theorem caseA5_33_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 4) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 33 4 baseA5 extraA5_33_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_33_6 : List (Nat × Nat) := [(33, 145), (33, 169), (33, 171), (33, 182), (33, 187), (33, 189), (33, 191), (33, 193)]
theorem caseA5_33_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 33 6 baseA5 extraA5_33_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_506_1 : List (Nat × Nat) := [(1, 505), (3, 503), (8, 506), (10, 496), (12, 494), (21, 485), (23, 483), (25, 506)]
theorem caseA5_506_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 1) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 506 1 baseA5 extraA5_506_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_506_2 : List (Nat × Nat) := [(2, 506), (7, 506), (17, 489), (18, 488), (26, 506), (27, 479), (31, 506), (51, 455)]
theorem caseA5_506_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 2) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 506 2 baseA5 extraA5_506_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_506_3 : List (Nat × Nat) := [(6, 500), (24, 482), (39, 467), (55, 451), (73, 433), (88, 418), (104, 402), (137, 369)]
theorem caseA5_506_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 3) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 506 3 baseA5 extraA5_506_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_506_4 : List (Nat × Nat) := [(4, 506), (14, 492), (20, 486), (29, 506), (92, 414), (116, 390), (141, 365), (147, 359)]
theorem caseA5_506_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 4) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 506 4 baseA5 extraA5_506_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraA5_506_6 : List (Nat × Nat) := [(253, 253), (145, 361), (169, 337), (171, 335), (178, 328), (182, 324), (187, 319), (189, 317)]
theorem caseA5_506_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 6) : 39 ≤ (Edits oldA new 539).length := by
  have h := packed oldA new 539 5 506 6 baseA5 extraA5_506_6 hf hc hd (by decide) (by decide) (by decide)
  exact h

theorem wallA (new : Nat → Nat) (hf : SchurFree new 539)
    (hRange : ∀ i : Nat, 0 < i → i ≤ 539 → 1 ≤ new i ∧ new i ≤ 6) :
    39 ≤ (Edits oldA new 539).length := by
  have hr := hRange 539 (by decide) (by decide)
  have hc : new 539 = 1 ∨ new 539 = 2 ∨ new 539 = 3 ∨ new 539 = 4 ∨ new 539 = 5 ∨ new 539 = 6 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc
  · have h := packed oldA new 539 1 539 1 baseA1 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 39 ≤ baseA1.length) h
  · have h := packed oldA new 539 2 539 2 baseA2 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 39 ≤ baseA2.length) h
  · have hbad : ¬ (new 68 = new 471 ∧ new 471 = new 539) := hf 68 471 (by decide) (by decide) (by decide)
    by_cases hu : new 68 = 3
    · have hv : new 471 ≠ 3 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 471 (by decide) (by decide)
      have hd : new 471 = 1 ∨ new 471 = 2 ∨ new 471 = 4 ∨ new 471 = 5 ∨ new 471 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA3_471_1 new hf hc hd
      · exact caseA3_471_2 new hf hc hd
      · exact caseA3_471_4 new hf hc hd
      · exact caseA3_471_5 new hf hc hd
      · exact caseA3_471_6 new hf hc hd
    · have hr' := hRange 68 (by decide) (by decide)
      have hd : new 68 = 1 ∨ new 68 = 2 ∨ new 68 = 4 ∨ new 68 = 5 ∨ new 68 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA3_68_1 new hf hc hd
      · exact caseA3_68_2 new hf hc hd
      · exact caseA3_68_4 new hf hc hd
      · exact caseA3_68_5 new hf hc hd
      · exact caseA3_68_6 new hf hc hd
  · have hbad : ¬ (new 20 = new 519 ∧ new 519 = new 539) := hf 20 519 (by decide) (by decide) (by decide)
    by_cases hu : new 20 = 4
    · have hv : new 519 ≠ 4 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 519 (by decide) (by decide)
      have hd : new 519 = 1 ∨ new 519 = 2 ∨ new 519 = 3 ∨ new 519 = 5 ∨ new 519 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA4_519_1 new hf hc hd
      · exact caseA4_519_2 new hf hc hd
      · exact caseA4_519_3 new hf hc hd
      · exact caseA4_519_5 new hf hc hd
      · exact caseA4_519_6 new hf hc hd
    · have hr' := hRange 20 (by decide) (by decide)
      have hd : new 20 = 1 ∨ new 20 = 2 ∨ new 20 = 3 ∨ new 20 = 5 ∨ new 20 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA4_20_1 new hf hc hd
      · exact caseA4_20_2 new hf hc hd
      · exact caseA4_20_3 new hf hc hd
      · exact caseA4_20_5 new hf hc hd
      · exact caseA4_20_6 new hf hc hd
  · have hbad : ¬ (new 33 = new 506 ∧ new 506 = new 539) := hf 33 506 (by decide) (by decide) (by decide)
    by_cases hu : new 33 = 5
    · have hv : new 506 ≠ 5 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 506 (by decide) (by decide)
      have hd : new 506 = 1 ∨ new 506 = 2 ∨ new 506 = 3 ∨ new 506 = 4 ∨ new 506 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA5_506_1 new hf hc hd
      · exact caseA5_506_2 new hf hc hd
      · exact caseA5_506_3 new hf hc hd
      · exact caseA5_506_4 new hf hc hd
      · exact caseA5_506_6 new hf hc hd
    · have hr' := hRange 33 (by decide) (by decide)
      have hd : new 33 = 1 ∨ new 33 = 2 ∨ new 33 = 3 ∨ new 33 = 4 ∨ new 33 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseA5_33_1 new hf hc hd
      · exact caseA5_33_2 new hf hc hd
      · exact caseA5_33_3 new hf hc hd
      · exact caseA5_33_4 new hf hc hd
      · exact caseA5_33_6 new hf hc hd
  · have h := packed oldA new 539 6 539 6 baseA6 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 39 ≤ baseA6.length) h

#print axioms wallA

def oldB (i : Nat) : Nat := (#[0, 1, 2, 1, 4, 5, 3, 2, 1, 5, 1, 4, 1, 5, 4, 5, 5, 2, 2, 1, 4, 1, 2, 1, 3, 1, 2, 2, 3, 4, 4, 2, 1, 5, 1, 4, 1, 3, 4, 3, 5, 2, 3, 1, 5, 1, 2, 4, 4, 1, 2, 2, 5, 4, 1, 3, 1, 3, 5, 3, 2, 2, 5, 1, 5, 1, 4, 1, 3, 1, 2, 2, 3, 3, 4, 2, 1, 3, 1, 4, 2, 5, 5, 5, 2, 2, 3, 1, 3, 1, 2, 3, 4, 5, 2, 2, 1, 4, 4, 2, 1, 5, 1, 3, 3, 5, 3, 1, 3, 1, 4, 1, 5, 5, 2, 4, 4, 3, 2, 2, 1, 3, 1, 2, 2, 4, 3, 2, 2, 1, 5, 1, 5, 1, 4, 3, 5, 3, 3, 2, 1, 4, 1, 2, 1, 6, 1, 4, 2, 4, 5, 3, 2, 1, 5, 1, 4, 1, 5, 4, 6, 5, 1, 2, 1, 4, 1, 2, 1, 6, 3, 6, 2, 1, 4, 1, 2, 1, 6, 1, 4, 5, 2, 4, 1, 5, 1, 6, 1, 6, 1, 6, 2, 6, 6, 6, 6, 1, 4, 1, 3, 1, 6, 5, 6, 4, 6, 5, 1, 6, 1, 6, 6, 6, 6, 6, 2, 6, 6, 1, 6, 6, 6, 1, 6, 2, 6, 6, 6, 4, 1, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 1, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 1, 6, 6, 5, 6, 6, 6, 5, 6, 1, 6, 5, 4, 6, 6, 6, 2, 6, 1, 6, 1, 6, 1, 6, 6, 2, 6, 6, 6, 1, 4, 1, 5, 1, 5, 2, 4, 6, 5, 6, 1, 3, 5, 4, 1, 6, 6, 6, 6, 2, 6, 1, 5, 1, 6, 1, 5, 1, 4, 2, 5, 4, 5, 6, 1, 2, 1, 4, 1, 2, 6, 3, 6, 1, 2, 1, 4, 1, 2, 1, 5, 5, 4, 5, 1, 4, 1, 5, 1, 2, 3, 5, 4, 2, 4, 1, 6, 1, 2, 1, 4, 1, 2, 3, 3, 5, 3, 4, 1, 5, 1, 5, 1, 2, 2, 3, 4, 3, 2, 3, 3, 1, 2, 2, 3, 4, 4, 2, 5, 5, 5, 4, 1, 3, 1, 3, 5, 3, 3, 1, 5, 1, 2, 4, 4, 1, 2, 2, 5, 4, 3, 2, 1, 3, 1, 3, 2, 2, 5, 5, 5, 2, 4, 1, 3, 1, 2, 4, 3, 3, 2, 2, 1, 3, 1, 4, 1, 5, 1, 5, 2, 2, 3, 5, 3, 1, 3, 1, 4, 5, 2, 2, 1, 4, 4, 2, 1, 5, 1, 3, 2, 5, 3, 4, 3, 1, 4, 5, 5, 1, 2, 4, 4, 3, 2, 2, 1, 3, 1, 2, 1, 4, 1, 2, 2, 5, 5, 4, 5, 1, 4, 3, 5, 1, 2, 3, 5, 4, 1, 2, 1] : Array Nat).getD i 0
def baseB1 : List (Nat × Nat) := [(1, 538), (3, 536), (8, 531), (12, 527), (19, 520), (21, 518), (23, 516), (25, 514), (32, 507), (36, 503), (43, 496), (45, 494), (49, 490), (54, 485), (56, 483), (63, 476), (65, 474), (67, 472), (69, 470), (76, 463), (78, 461), (87, 452), (89, 450), (96, 443), (100, 439), (102, 437), (107, 432), (109, 430), (120, 419), (129, 410), (131, 408), (133, 406), (140, 399), (142, 397), (144, 395), (146, 393), (153, 386), (155, 384), (157, 382), (162, 377), (164, 375), (166, 373), (168, 371), (173, 366), (175, 364), (177, 362), (184, 355), (186, 353), (188, 351), (190, 349), (197, 342), (201, 338), (208, 331), (210, 329), (219, 320), (223, 316), (241, 298)]
def baseB2 : List (Nat × Nat) := [(2, 537), (7, 532), (17, 522), (18, 521), (22, 517), (26, 513), (27, 512), (31, 508), (41, 498), (46, 493), (50, 489), (51, 488), (60, 479), (61, 478), (70, 469), (71, 468), (75, 464), (80, 459), (84, 455), (85, 454), (90, 449), (94, 445), (95, 444), (99, 440), (114, 425), (118, 421), (119, 420), (123, 416), (127, 412), (128, 411), (139, 400), (143, 396), (148, 391), (152, 387), (163, 376), (167, 372), (172, 367), (176, 363), (182, 357), (192, 347), (216, 323), (225, 314)]
def baseB3 : List (Nat × Nat) := [(6, 533), (24, 515), (28, 511), (37, 502), (39, 500), (42, 497), (55, 484), (57, 482), (59, 480), (68, 471), (72, 467), (73, 466), (77, 462), (86, 453), (88, 451), (91, 448), (103, 436), (104, 435), (106, 433), (108, 431), (117, 422), (121, 418), (126, 413), (135, 404), (137, 402), (138, 401), (151, 388), (170, 369), (200, 339), (249, 290)]
def baseB4 : List (Nat × Nat) := [(4, 535), (11, 528), (14, 525), (20, 519), (29, 510), (30, 509), (35, 504), (38, 501), (47, 492), (48, 491), (53, 486), (66, 473), (74, 465), (79, 460), (92, 447), (97, 442), (98, 441), (110, 429), (115, 424), (116, 423), (125, 414), (134, 405), (141, 398), (147, 392), (149, 390), (156, 383), (159, 380), (165, 374), (174, 365), (180, 359), (183, 356), (198, 341), (205, 334), (229, 310)]
def baseB5 : List (Nat × Nat) := [(5, 534), (9, 530), (13, 526), (15, 524), (16, 523), (33, 506), (40, 499), (44, 495), (52, 487), (58, 481), (62, 477), (64, 475), (81, 458), (82, 457), (83, 456), (93, 446), (101, 438), (105, 434), (112, 427), (113, 426), (130, 409), (132, 407), (136, 403), (150, 389), (154, 385), (158, 381), (161, 378), (181, 358), (185, 354), (203, 336), (207, 332), (234, 305)]
def baseB6 : List (Nat × Nat) := [(145, 394), (169, 370), (171, 368), (178, 361), (187, 352), (191, 348), (193, 346), (194, 345), (195, 344), (196, 343), (202, 337), (204, 335), (213, 326), (214, 325), (215, 324), (217, 322), (218, 321), (220, 319), (222, 317), (224, 315), (226, 313), (227, 312), (228, 311), (231, 308), (233, 306), (235, 304), (236, 303), (237, 302), (239, 300), (240, 299), (242, 297), (243, 296), (244, 295), (245, 294), (246, 293), (247, 292), (248, 291), (250, 289), (251, 288), (253, 286), (254, 285), (255, 284), (257, 282), (258, 281), (259, 280), (261, 278), (262, 277), (264, 275), (265, 274), (266, 273), (267, 272), (268, 271), (269, 270)]
def extraB3_24_1 : List (Nat × Nat) := [(12, 12), (1, 23), (3, 21), (8, 24), (10, 24), (19, 24), (24, 25), (24, 45), (24, 54), (24, 63), (24, 65)]
theorem caseB3_24_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 24 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 24 1 baseB3 extraB3_24_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_24_2 : List (Nat × Nat) := [(2, 22), (7, 17), (24, 26), (24, 27), (24, 46), (24, 60), (24, 61), (24, 71), (24, 75), (24, 90), (24, 94)]
theorem caseB3_24_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 24 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 24 2 baseB3 extraB3_24_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_24_4 : List (Nat × Nat) := [(24, 24), (4, 20), (11, 24), (14, 24), (24, 29), (24, 74), (24, 92), (24, 110), (24, 125), (24, 141), (24, 156)]
theorem caseB3_24_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 24 = 4) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 24 4 baseB3 extraB3_24_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_24_5 : List (Nat × Nat) := [(9, 15), (16, 24), (24, 58), (24, 81), (24, 112), (24, 130), (24, 161), (24, 330), (24, 336), (24, 379), (24, 385)]
theorem caseB3_24_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 24 = 5) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 24 5 baseB3 extraB3_24_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_24_6 : List (Nat × Nat) := [(24, 145), (24, 171), (24, 178), (24, 187), (24, 189), (24, 191), (24, 193), (24, 194), (24, 196), (24, 204), (24, 209)]
theorem caseB3_24_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 24 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 24 6 baseB3 extraB3_24_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_515_1 : List (Nat × Nat) := [(1, 514), (3, 515), (8, 507), (12, 503), (19, 496), (21, 494), (23, 515), (25, 490), (32, 483), (43, 472), (45, 470)]
theorem caseB3_515_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 515 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 515 1 baseB3 extraB3_515_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_515_2 : List (Nat × Nat) := [(2, 513), (7, 508), (17, 498), (22, 493), (26, 489), (27, 488), (46, 469), (51, 464), (60, 455), (61, 454), (70, 445)]
theorem caseB3_515_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 515 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 515 2 baseB3 extraB3_515_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_515_4 : List (Nat × Nat) := [(4, 515), (11, 504), (14, 501), (20, 515), (29, 486), (74, 441), (92, 423), (110, 405), (125, 390), (141, 374), (156, 359)]
theorem caseB3_515_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 515 = 4) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 515 4 baseB3 extraB3_515_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_515_5 : List (Nat × Nat) := [(9, 506), (15, 515), (16, 499), (40, 475), (58, 457), (81, 434), (112, 403), (130, 385), (136, 379), (161, 354), (185, 330)]
theorem caseB3_515_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 515 = 5) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 515 5 baseB3 extraB3_515_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB3_515_6 : List (Nat × Nat) := [(145, 370), (169, 346), (171, 344), (178, 337), (189, 326), (191, 324), (193, 322), (194, 321), (196, 319), (202, 313), (204, 311)]
theorem caseB3_515_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 3) (hd : new 515 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 3 515 6 baseB3 extraB3_515_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_20_1 : List (Nat × Nat) := [(10, 10), (1, 19), (3, 20), (8, 12), (20, 25), (20, 34), (20, 36)]
theorem caseB4_20_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 20 1 baseB4 extraB4_20_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_20_2 : List (Nat × Nat) := [(2, 18), (7, 20), (20, 26), (20, 31), (20, 41), (20, 50), (20, 60)]
theorem caseB4_20_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 20 2 baseB4 extraB4_20_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_20_3 : List (Nat × Nat) := [(20, 37), (20, 39), (20, 68), (20, 86), (20, 117), (20, 402), (20, 413)]
theorem caseB4_20_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 3) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 20 3 baseB4 extraB4_20_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_20_5 : List (Nat × Nat) := [(20, 20), (5, 15), (13, 20), (20, 44), (20, 62), (20, 81), (20, 93)]
theorem caseB4_20_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 5) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 20 5 baseB4 extraB4_20_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_20_6 : List (Nat × Nat) := [(20, 169), (20, 171), (20, 193), (20, 194), (20, 195), (20, 202), (20, 204)]
theorem caseB4_20_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 20 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 20 6 baseB4 extraB4_20_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_519_1 : List (Nat × Nat) := [(1, 518), (3, 516), (8, 519), (12, 507), (19, 519), (23, 496), (25, 494)]
theorem caseB4_519_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 519 1 baseB4 extraB4_519_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_519_2 : List (Nat × Nat) := [(2, 517), (7, 512), (18, 519), (26, 493), (31, 488), (41, 478), (50, 469)]
theorem caseB4_519_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 519 2 baseB4 extraB4_519_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_519_3 : List (Nat × Nat) := [(37, 482), (39, 480), (57, 462), (68, 451), (86, 433), (88, 431), (104, 415)]
theorem caseB4_519_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 3) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 519 3 baseB4 extraB4_519_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_519_5 : List (Nat × Nat) := [(5, 519), (13, 506), (15, 519), (44, 475), (62, 457), (81, 438), (93, 426)]
theorem caseB4_519_5 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 5) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 519 5 baseB4 extraB4_519_5 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB4_519_6 : List (Nat × Nat) := [(171, 348), (193, 326), (194, 325), (195, 324), (202, 317), (204, 315), (206, 313)]
theorem caseB4_519_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 4) (hd : new 519 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 4 519 6 baseB4 extraB4_519_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_33_1 : List (Nat × Nat) := [(1, 32), (3, 33), (8, 25), (10, 23), (12, 21), (33, 34), (33, 43), (33, 45), (33, 54)]
theorem caseB5_33_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 33 1 baseB5 extraB5_33_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_33_2 : List (Nat × Nat) := [(2, 31), (7, 26), (17, 33), (18, 33), (27, 33), (33, 61), (33, 85), (33, 90), (33, 95)]
theorem caseB5_33_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 33 2 baseB5 extraB5_33_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_33_3 : List (Nat × Nat) := [(6, 33), (24, 33), (33, 55), (33, 73), (33, 104), (33, 369), (33, 415), (33, 418), (33, 433)]
theorem caseB5_33_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 3) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 33 3 baseB5 extraB5_33_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_33_4 : List (Nat × Nat) := [(33, 33), (4, 29), (14, 33), (20, 33), (33, 92), (33, 116), (33, 141), (33, 147), (33, 165)]
theorem caseB5_33_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 4) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 33 4 baseB5 extraB5_33_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_33_6 : List (Nat × Nat) := [(33, 145), (33, 160), (33, 169), (33, 171), (33, 187), (33, 189), (33, 191), (33, 194), (33, 195)]
theorem caseB5_33_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 33 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 33 6 baseB5 extraB5_33_6 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_506_1 : List (Nat × Nat) := [(1, 506), (3, 503), (8, 506), (10, 496), (12, 494), (21, 485), (23, 483), (25, 506), (32, 474)]
theorem caseB5_506_1 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 1) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 506 1 baseB5 extraB5_506_1 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_506_2 : List (Nat × Nat) := [(2, 506), (7, 506), (17, 489), (18, 488), (26, 506), (27, 479), (31, 506), (51, 455), (61, 445)]
theorem caseB5_506_2 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 2) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 506 2 baseB5 extraB5_506_2 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_506_3 : List (Nat × Nat) := [(6, 500), (24, 482), (39, 467), (55, 451), (73, 433), (88, 418), (91, 415), (104, 402), (137, 369)]
theorem caseB5_506_3 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 3) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 506 3 baseB5 extraB5_506_3 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_506_4 : List (Nat × Nat) := [(4, 506), (14, 492), (20, 486), (29, 506), (92, 414), (116, 390), (141, 365), (147, 359), (165, 341)]
theorem caseB5_506_4 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 4) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 506 4 baseB5 extraB5_506_4 hf hc hd (by decide) (by decide) (by decide)
  exact h
def extraB5_506_6 : List (Nat × Nat) := [(253, 253), (145, 361), (160, 346), (169, 337), (171, 335), (187, 319), (189, 317), (191, 315), (193, 313)]
theorem caseB5_506_6 (new : Nat → Nat) (hf : SchurFree new 539)
    (hc : new 539 = 5) (hd : new 506 = 6) : 41 ≤ (Edits oldB new 539).length := by
  have h := packed oldB new 539 5 506 6 baseB5 extraB5_506_6 hf hc hd (by decide) (by decide) (by decide)
  exact h

theorem wallB (new : Nat → Nat) (hf : SchurFree new 539)
    (hRange : ∀ i : Nat, 0 < i → i ≤ 539 → 1 ≤ new i ∧ new i ≤ 6) :
    41 ≤ (Edits oldB new 539).length := by
  have hr := hRange 539 (by decide) (by decide)
  have hc : new 539 = 1 ∨ new 539 = 2 ∨ new 539 = 3 ∨ new 539 = 4 ∨ new 539 = 5 ∨ new 539 = 6 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc
  · have h := packed oldB new 539 1 539 1 baseB1 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 41 ≤ baseB1.length) h
  · have h := packed oldB new 539 2 539 2 baseB2 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 41 ≤ baseB2.length) h
  · have hbad : ¬ (new 24 = new 515 ∧ new 515 = new 539) := hf 24 515 (by decide) (by decide) (by decide)
    by_cases hu : new 24 = 3
    · have hv : new 515 ≠ 3 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 515 (by decide) (by decide)
      have hd : new 515 = 1 ∨ new 515 = 2 ∨ new 515 = 4 ∨ new 515 = 5 ∨ new 515 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB3_515_1 new hf hc hd
      · exact caseB3_515_2 new hf hc hd
      · exact caseB3_515_4 new hf hc hd
      · exact caseB3_515_5 new hf hc hd
      · exact caseB3_515_6 new hf hc hd
    · have hr' := hRange 24 (by decide) (by decide)
      have hd : new 24 = 1 ∨ new 24 = 2 ∨ new 24 = 4 ∨ new 24 = 5 ∨ new 24 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB3_24_1 new hf hc hd
      · exact caseB3_24_2 new hf hc hd
      · exact caseB3_24_4 new hf hc hd
      · exact caseB3_24_5 new hf hc hd
      · exact caseB3_24_6 new hf hc hd
  · have hbad : ¬ (new 20 = new 519 ∧ new 519 = new 539) := hf 20 519 (by decide) (by decide) (by decide)
    by_cases hu : new 20 = 4
    · have hv : new 519 ≠ 4 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 519 (by decide) (by decide)
      have hd : new 519 = 1 ∨ new 519 = 2 ∨ new 519 = 3 ∨ new 519 = 5 ∨ new 519 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB4_519_1 new hf hc hd
      · exact caseB4_519_2 new hf hc hd
      · exact caseB4_519_3 new hf hc hd
      · exact caseB4_519_5 new hf hc hd
      · exact caseB4_519_6 new hf hc hd
    · have hr' := hRange 20 (by decide) (by decide)
      have hd : new 20 = 1 ∨ new 20 = 2 ∨ new 20 = 3 ∨ new 20 = 5 ∨ new 20 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB4_20_1 new hf hc hd
      · exact caseB4_20_2 new hf hc hd
      · exact caseB4_20_3 new hf hc hd
      · exact caseB4_20_5 new hf hc hd
      · exact caseB4_20_6 new hf hc hd
  · have hbad : ¬ (new 33 = new 506 ∧ new 506 = new 539) := hf 33 506 (by decide) (by decide) (by decide)
    by_cases hu : new 33 = 5
    · have hv : new 506 ≠ 5 := by
        intro he
        exact hbad ⟨hu.trans he.symm, he.trans hc.symm⟩
      have hr' := hRange 506 (by decide) (by decide)
      have hd : new 506 = 1 ∨ new 506 = 2 ∨ new 506 = 3 ∨ new 506 = 4 ∨ new 506 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB5_506_1 new hf hc hd
      · exact caseB5_506_2 new hf hc hd
      · exact caseB5_506_3 new hf hc hd
      · exact caseB5_506_4 new hf hc hd
      · exact caseB5_506_6 new hf hc hd
    · have hr' := hRange 33 (by decide) (by decide)
      have hd : new 33 = 1 ∨ new 33 = 2 ∨ new 33 = 3 ∨ new 33 = 4 ∨ new 33 = 6 := by omega
      rcases hd with hd | hd | hd | hd | hd
      · exact caseB5_33_1 new hf hc hd
      · exact caseB5_33_2 new hf hc hd
      · exact caseB5_33_3 new hf hc hd
      · exact caseB5_33_4 new hf hc hd
      · exact caseB5_33_6 new hf hc hd
  · have h := packed oldB new 539 6 539 6 baseB6 [] hf hc hc (by decide) (by decide) (by decide)
    exact Nat.le_trans (by decide : 41 ≤ baseB6.length) h

#print axioms wallB

end SchurRepair

