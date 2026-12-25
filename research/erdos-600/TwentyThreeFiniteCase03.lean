import TwentyThreeFinite

namespace Erdos600.TwentyThreeFinite.Case03
open Erdos600.TwentyThreeFinite
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

def s : Scenario := {
  R := 6
  special := 6
  missing := [3,3,12,12,48,48]
  neighbors := [3840,3840,3264,3264,960,960,60,60,51,51,15,15]
  options := [[0],[64,128,256,512,1024,2048],[192,320,384,576,640,768,1088,1152,1280,1536,2112,2176,2304,2560,3072],[448,704,832,896,1216,1344,1408,1600,1664,1792,2240,2368,2432,2624,2688,2816,3136,3200,3328,3584],[960,1472,1728,1856,1920,2496,2752,2880,2944,3264,3392,3456,3648,3712,3840],[1984,3008,3520,3776,3904,3968],[4032],[],[],[],[1,2,4,8,16,32],[65,129,66,130,260,516,264,520,1040,2064,1056,2080],[193,194,772,776,3088,3104],[],[],[],[],[],[],[],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[67,131,268,524,1072,2096],[195,780,3120],[],[],[],[],[],[],[],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56],[],[],[],[],[],[],[],[],[],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60],[],[],[],[],[],[],[],[],[],[31,47,55,59,61,62],[],[],[],[],[],[],[],[],[],[63],[],[],[],[],[],[]]
  highTypes := [0,4,12,21,22,40,50,60]
  lowTypes := [1,4,5,6,10,12,21,22,40,50,60]
  lowTenTypes := [2,4,5,6,11,12,20,21,22,40,50,60]
  allCompat := [0,0,0,0,4194304,6291456,1152921504613138432,0,0,0,0,0,1154047404513689600,0,0,0,0,0,0,0,0,96,1154048504029511792,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4194304,0,0,0,0,0,0,0,0,0,4198400,0,0,0,0,0,0,0,0,0,4198464,0,0,0,0,0,0]
  highCompat := [0,0,0,0,0,0,1152921504606846976,0,0,0,0,0,1154047404513689600,0,0,0,0,0,0,0,0,0,1154048504025317376,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4194304,0,0,0,0,0,0,0,0,0,4198400,0,0,0,0,0,0,0,0,0,4198464,0,0,0,0,0,0]
}

def candidates : List (List Nat) := [[0,22,22,22,22,22,6,6,22,60],[0,22,22,22,22,40,4,6,6,60],[0,22,22,22,22,40,5,5,6,60],[0,22,22,22,22,60,4,6,6,40],[0,22,22,22,22,60,6,6,22,22],[21,22,22,22,22,40,5,5,5,40],[21,22,22,22,40,40,5,5,5,22],[22,22,22,22,22,22,4,4,4,60],[22,22,22,22,22,22,4,6,22,40],[22,22,22,22,22,22,5,5,22,40],[22,22,22,22,22,22,6,22,22,22],[22,22,22,22,22,40,4,4,6,40],[22,22,22,22,22,40,4,5,5,40],[22,22,22,22,22,40,4,6,22,22],[22,22,22,22,22,40,5,5,22,22],[22,22,22,22,22,40,5,6,21,22],[22,22,22,22,22,50,6,6,10,22],[22,22,22,22,22,60,1,5,6,22],[22,22,22,22,22,60,4,4,4,22],[22,22,22,22,40,40,4,4,6,22],[22,22,22,22,40,40,4,5,5,22],[22,22,22,22,40,40,4,5,6,21],[22,22,22,22,40,40,5,5,5,21]]

def blocks (start : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => List.range' start 64 :: blocks (start+64) n

theorem blocks_cover (start n : Nat) :
    (blocks start n).flatten=List.range' start (n*64) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [blocks,List.flatten_cons,ih]
    symm
    apply List.range'_eq_append_iff.mpr
    refine ⟨64,by omega,rfl,?_⟩
    congr 1
    omega

def optBlocks : List (List Nat) := blocks 0 64
def pairBlocks : List (List Nat) := [[0,64,128,256,512,1024,2048,192],[320,384,576,640,768,1088,1152,1280],[1536,2112,2176,2304,2560,3072,448,704],[832,896,1216,1344,1408,1600,1664,1792],[2240,2368,2432,2624,2688,2816,3136,3200],[3328,3584,960,1472,1728,1856,1920,2496],[2752,2880,2944,3264,3392,3456,3648,3712],[3840,1984,3008,3520,3776,3904,3968,4032],[1,2,4,8,16,32,65,129],[66,130,260,516,264,520,1040,2064],[1056,2080,193,194,772,776,3088,3104],[3,5,6,9,10,12,17,18],[20,24,33,34,36,40,48,67],[131,268,524,1072,2096,195,780,3120],[7,11,13,14,19,21,22,25],[26,28,35,37,38,41,42,44],[49,50,52,56,15,23,27,29],[30,39,43,45,46,51,53,54],[57,58,60,31,47,55,59,61],[62,63]]

theorem optBlocks_cover : optBlocks.flatten=List.range 4096 := by
  unfold optBlocks
  rw [blocks_cover,List.range_eq_range']
#print axioms optBlocks_cover
theorem pairBlocks_cover : pairBlocks.flatten=s.options.flatten := by decide
theorem opt0 : (List.range' 0 64).all (optionGood s)=true := by decide
theorem opt1 : (List.range' 64 64).all (optionGood s)=true := by decide
theorem opt2 : (List.range' 128 64).all (optionGood s)=true := by decide
theorem opt3 : (List.range' 192 64).all (optionGood s)=true := by decide
theorem opt4 : (List.range' 256 64).all (optionGood s)=true := by decide
theorem opt5 : (List.range' 320 64).all (optionGood s)=true := by decide
theorem opt6 : (List.range' 384 64).all (optionGood s)=true := by decide
theorem opt7 : (List.range' 448 64).all (optionGood s)=true := by decide
theorem opt8 : (List.range' 512 64).all (optionGood s)=true := by decide
theorem opt9 : (List.range' 576 64).all (optionGood s)=true := by decide
theorem opt10 : (List.range' 640 64).all (optionGood s)=true := by decide
theorem opt11 : (List.range' 704 64).all (optionGood s)=true := by decide
theorem opt12 : (List.range' 768 64).all (optionGood s)=true := by decide
theorem opt13 : (List.range' 832 64).all (optionGood s)=true := by decide
theorem opt14 : (List.range' 896 64).all (optionGood s)=true := by decide
theorem opt15 : (List.range' 960 64).all (optionGood s)=true := by decide
theorem opt16 : (List.range' 1024 64).all (optionGood s)=true := by decide
theorem opt17 : (List.range' 1088 64).all (optionGood s)=true := by decide
theorem opt18 : (List.range' 1152 64).all (optionGood s)=true := by decide
theorem opt19 : (List.range' 1216 64).all (optionGood s)=true := by decide
theorem opt20 : (List.range' 1280 64).all (optionGood s)=true := by decide
theorem opt21 : (List.range' 1344 64).all (optionGood s)=true := by decide
theorem opt22 : (List.range' 1408 64).all (optionGood s)=true := by decide
theorem opt23 : (List.range' 1472 64).all (optionGood s)=true := by decide
theorem opt24 : (List.range' 1536 64).all (optionGood s)=true := by decide
theorem opt25 : (List.range' 1600 64).all (optionGood s)=true := by decide
theorem opt26 : (List.range' 1664 64).all (optionGood s)=true := by decide
theorem opt27 : (List.range' 1728 64).all (optionGood s)=true := by decide
theorem opt28 : (List.range' 1792 64).all (optionGood s)=true := by decide
theorem opt29 : (List.range' 1856 64).all (optionGood s)=true := by decide
theorem opt30 : (List.range' 1920 64).all (optionGood s)=true := by decide
theorem opt31 : (List.range' 1984 64).all (optionGood s)=true := by decide
theorem opt32 : (List.range' 2048 64).all (optionGood s)=true := by decide
theorem opt33 : (List.range' 2112 64).all (optionGood s)=true := by decide
theorem opt34 : (List.range' 2176 64).all (optionGood s)=true := by decide
theorem opt35 : (List.range' 2240 64).all (optionGood s)=true := by decide
theorem opt36 : (List.range' 2304 64).all (optionGood s)=true := by decide
theorem opt37 : (List.range' 2368 64).all (optionGood s)=true := by decide
theorem opt38 : (List.range' 2432 64).all (optionGood s)=true := by decide
theorem opt39 : (List.range' 2496 64).all (optionGood s)=true := by decide
theorem opt40 : (List.range' 2560 64).all (optionGood s)=true := by decide
theorem opt41 : (List.range' 2624 64).all (optionGood s)=true := by decide
theorem opt42 : (List.range' 2688 64).all (optionGood s)=true := by decide
theorem opt43 : (List.range' 2752 64).all (optionGood s)=true := by decide
theorem opt44 : (List.range' 2816 64).all (optionGood s)=true := by decide
theorem opt45 : (List.range' 2880 64).all (optionGood s)=true := by decide
theorem opt46 : (List.range' 2944 64).all (optionGood s)=true := by decide
theorem opt47 : (List.range' 3008 64).all (optionGood s)=true := by decide
theorem opt48 : (List.range' 3072 64).all (optionGood s)=true := by decide
theorem opt49 : (List.range' 3136 64).all (optionGood s)=true := by decide
theorem opt50 : (List.range' 3200 64).all (optionGood s)=true := by decide
theorem opt51 : (List.range' 3264 64).all (optionGood s)=true := by decide
theorem opt52 : (List.range' 3328 64).all (optionGood s)=true := by decide
theorem opt53 : (List.range' 3392 64).all (optionGood s)=true := by decide
theorem opt54 : (List.range' 3456 64).all (optionGood s)=true := by decide
theorem opt55 : (List.range' 3520 64).all (optionGood s)=true := by decide
theorem opt56 : (List.range' 3584 64).all (optionGood s)=true := by decide
theorem opt57 : (List.range' 3648 64).all (optionGood s)=true := by decide
theorem opt58 : (List.range' 3712 64).all (optionGood s)=true := by decide
theorem opt59 : (List.range' 3776 64).all (optionGood s)=true := by decide
theorem opt60 : (List.range' 3840 64).all (optionGood s)=true := by decide
theorem opt61 : (List.range' 3904 64).all (optionGood s)=true := by decide
theorem opt62 : (List.range' 3968 64).all (optionGood s)=true := by decide
theorem opt63 : (List.range' 4032 64).all (optionGood s)=true := by decide
theorem pair0 : [0,64,128,256,512,1024,2048,192].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair1 : [320,384,576,640,768,1088,1152,1280].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair2 : [1536,2112,2176,2304,2560,3072,448,704].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair3 : [832,896,1216,1344,1408,1600,1664,1792].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair4 : [2240,2368,2432,2624,2688,2816,3136,3200].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair5 : [3328,3584,960,1472,1728,1856,1920,2496].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair6 : [2752,2880,2944,3264,3392,3456,3648,3712].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair7 : [3840,1984,3008,3520,3776,3904,3968,4032].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair8 : [1,2,4,8,16,32,65,129].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair9 : [66,130,260,516,264,520,1040,2064].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair10 : [1056,2080,193,194,772,776,3088,3104].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair11 : [3,5,6,9,10,12,17,18].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair12 : [20,24,33,34,36,40,48,67].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair13 : [131,268,524,1072,2096,195,780,3120].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair14 : [7,11,13,14,19,21,22,25].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair15 : [26,28,35,37,38,41,42,44].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair16 : [49,50,52,56,15,23,27,29].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair17 : [30,39,43,45,46,51,53,54].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair18 : [57,58,60,31,47,55,59,61].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide
theorem pair19 : [62,63].all (fun m=>s.options.flatten.all (pairGood s m))=true := by decide

theorem table_checked : matchingTables s=true := by
  unfold matchingTables
  have ho : optBlocks.all (fun b=>b.all (optionGood s))=true := by
    simp [optBlocks,blocks,opt0,opt1,opt2,opt3,opt4,opt5,opt6,opt7,opt8,opt9,opt10,opt11,opt12,opt13,opt14,opt15,opt16,opt17,opt18,opt19,opt20,opt21,opt22,opt23,opt24,opt25,opt26,opt27,opt28,opt29,opt30,opt31,opt32,opt33,opt34,opt35,opt36,opt37,opt38,opt39,opt40,opt41,opt42,opt43,opt44,opt45,opt46,opt47,opt48,opt49,opt50,opt51,opt52,opt53,opt54,opt55,opt56,opt57,opt58,opt59,opt60,opt61,opt62,opt63]
  have hp : pairBlocks.all (fun b=>b.all (fun m=>s.options.flatten.all (pairGood s m)))=true := by
    apply List.all_eq_true.mpr
    intro b hb
    simp only [pairBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb0|hb1|hb2|hb3|hb4|hb5|hb6|hb7|hb8|hb9|hb10|hb11|hb12|hb13|hb14|hb15|hb16|hb17|hb18|hb19
    · subst b
      exact pair0
    · subst b
      exact pair1
    · subst b
      exact pair2
    · subst b
      exact pair3
    · subst b
      exact pair4
    · subst b
      exact pair5
    · subst b
      exact pair6
    · subst b
      exact pair7
    · subst b
      exact pair8
    · subst b
      exact pair9
    · subst b
      exact pair10
    · subst b
      exact pair11
    · subst b
      exact pair12
    · subst b
      exact pair13
    · subst b
      exact pair14
    · subst b
      exact pair15
    · subst b
      exact pair16
    · subst b
      exact pair17
    · subst b
      exact pair18
    · subst b
      exact pair19
  have a := all_flatten_true optBlocks (optionGood s) ho
  have b := all_flatten_true pairBlocks (fun m=>s.options.flatten.all (pairGood s m)) hp
  rw [optBlocks_cover] at a
  rw [pairBlocks_cover] at b
  exact Bool.and_eq_true.mpr ⟨a,b⟩

#print axioms table_checked

def highHead (t : Nat) : List (List Nat) :=
  if 0≤t ∧ t/10≤18 ∧ t%10≤yTotal s then
     (chooseTypes s.highTypes 5 t (18-t/10) (yTotal s-t%10)).map (fun l=>t::l)
  else []

def appendLow (h : List Nat) : List (List Nat) :=
  if 6*(s.R-5)≤xsum h then
      (lowCandidates s (18-xsum h) (yTotal s-ysum h)).map (fun l=>h++l)
    else []

def branch (t : Nat) : Bool :=
  (((highHead t).flatMap appendLow).filter (profileOK s)).all (fun p=>candidates.contains p)

theorem branch0 : branch 0=true := by decide
theorem branch1 : branch 4=true := by decide
theorem branch2 : branch 12=true := by decide
theorem branch3 : branch 21=true := by decide
theorem branch4 : branch 22=true := by decide
theorem branch5 : branch 40=true := by decide
theorem branch6 : branch 50=true := by decide
theorem branch7 : branch 60=true := by decide

theorem all_profiles_covered : (profiles s).all (fun p=>candidates.contains p)=true := by
  change (((s.highTypes.flatMap highHead).flatMap appendLow).filter (profileOK s)).all
    (fun p=>candidates.contains p)=true
  rw [List.flatMap_assoc,List.filter_flatMap,List.all_flatMap]
  change s.highTypes.all branch=true
  apply List.all_eq_true.mpr
  intro a ha
  simp only [s,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha0|ha1|ha2|ha3|ha4|ha5|ha6|ha7
  · subst a
    exact branch0
  · subst a
    exact branch1
  · subst a
    exact branch2
  · subst a
    exact branch3
  · subst a
    exact branch4
  · subst a
    exact branch5
  · subst a
    exact branch6
  · subst a
    exact branch7


#print axioms all_profiles_covered

theorem check0 : explore s [0,22,22,22,22,22,6,6,22,60] [0,22,22,22,22,22,6,6,22,60] []=false := by decide

theorem check1 : explore s [0,22,22,22,22,40,4,6,6,60] [0,22,22,22,22,40,4,6,6,60] []=false := by decide

theorem check2 : explore s [0,22,22,22,22,40,5,5,6,60] [0,22,22,22,22,40,5,5,6,60] []=false := by decide

theorem check3 : explore s [0,22,22,22,22,60,4,6,6,40] [0,22,22,22,22,60,4,6,6,40] []=false := by decide

theorem check4 : explore s [0,22,22,22,22,60,6,6,22,22] [0,22,22,22,22,60,6,6,22,22] []=false := by decide

theorem check5 : explore s [21,22,22,22,22,40,5,5,5,40] [21,22,22,22,22,40,5,5,5,40] []=false := by decide

theorem check6 : explore s [21,22,22,22,40,40,5,5,5,22] [21,22,22,22,40,40,5,5,5,22] []=false := by decide

theorem check7 : explore s [22,22,22,22,22,22,4,4,4,60] [22,22,22,22,22,22,4,4,4,60] []=false := by decide

theorem check8 : explore s [22,22,22,22,22,22,4,6,22,40] [22,22,22,22,22,22,4,6,22,40] []=false := by decide

theorem check9 : explore s [22,22,22,22,22,22,5,5,22,40] [22,22,22,22,22,22,5,5,22,40] []=false := by decide

theorem check10 : explore s [22,22,22,22,22,22,6,22,22,22] [22,22,22,22,22,22,6,22,22,22] []=false := by decide

theorem check11 : explore s [22,22,22,22,22,40,4,4,6,40] [22,22,22,22,22,40,4,4,6,40] []=false := by decide

theorem check12 : explore s [22,22,22,22,22,40,4,5,5,40] [22,22,22,22,22,40,4,5,5,40] []=false := by decide

theorem check13 : explore s [22,22,22,22,22,40,4,6,22,22] [22,22,22,22,22,40,4,6,22,22] []=false := by decide

theorem check14 : explore s [22,22,22,22,22,40,5,5,22,22] [22,22,22,22,22,40,5,5,22,22] []=false := by decide

theorem check15 : explore s [22,22,22,22,22,40,5,6,21,22] [22,22,22,22,22,40,5,6,21,22] []=false := by decide

theorem check16 : explore s [22,22,22,22,22,50,6,6,10,22] [22,22,22,22,22,50,6,6,10,22] []=false := by decide

theorem check17 : explore s [22,22,22,22,22,60,1,5,6,22] [22,22,22,22,22,60,1,5,6,22] []=false := by decide

theorem check18 : explore s [22,22,22,22,22,60,4,4,4,22] [22,22,22,22,22,60,4,4,4,22] []=false := by decide

theorem check19 : explore s [22,22,22,22,40,40,4,4,6,22] [22,22,22,22,40,40,4,4,6,22] []=false := by decide

theorem check20 : explore s [22,22,22,22,40,40,4,5,5,22] [22,22,22,22,40,40,4,5,5,22] []=false := by decide

theorem check21 : explore s [22,22,22,22,40,40,4,5,6,21] [22,22,22,22,40,40,4,5,6,21] []=false := by decide

theorem check22 : explore s [22,22,22,22,40,40,5,5,5,21] [22,22,22,22,40,40,5,5,5,21] []=false := by decide

theorem all_candidates_closed : candidates.all (fun p=>!(explore s p p []))=true := by simp [candidates,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22]

#print axioms table_checked
#print axioms all_profiles_covered
#print axioms all_candidates_closed

end Erdos600.TwentyThreeFinite.Case03
