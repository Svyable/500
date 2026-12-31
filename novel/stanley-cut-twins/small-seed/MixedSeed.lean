/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import Seed
import MixedGraph

namespace SmallCutTwins

set_option maxRecDepth 100000

def thirdParents : Array Nat := #[0,0,0,0,3,4]
def fourthParents : Array Nat := #[0,0,1,0,3,3]

def maskCuts (p : Array Nat) (m : Nat) : List Nat :=
  ((List.range (p.size - 1)).filter (fun j => m.testBit j)).map (· + 1)

def localPartner (cert : Array (Nat × Nat)) (m : Nat) : Nat :=
  ((cert.toList.find? (fun x => x.1 == m)).map Prod.snd).getD 0

def flipCertificate (cert : Array (Nat × Nat)) : Array (Nat × Nat) :=
  cert.map Prod.swap

/-- A closed local transport statement: every admitted mask has a
same-grade, same-signature partner, and reversing recovers that mask. -/
def MaskTransport (n cap : Nat) (p q : Array Nat) (cert : Array (Nat × Nat)) : Prop :=
  ∀ m : Fin n, let xs := maskCuts p m.val
    xs.length ≤ cap →
    let y := localPartner cert m.val
    y < n ∧ (maskCuts q y).length = xs.length ∧
    signature p xs = signature q (maskCuts q y) ∧
    localPartner (flipCertificate cert) y = m.val

def matchedAB : Array (Nat × Nat) :=
  #[(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (8,16), 
     (9,17), (10,18), (12,20), (16,64), (17,96), (18,24), (20,66), (24,68), 
     (32,32), (33,33), (34,34), (36,36), (40,48), (48,65), (64,8), (65,40), 
     (66,10), (68,12), (72,72), (80,136), (96,9), (128,128), (129,129), (130,80), 
     (132,130), (136,132), (144,144), (160,160), (192,192), (256,256), (257,257), (258,258), 
     (260,260), (264,272), (272,320), (288,288), (320,264), (384,384), (512,512), (513,513), 
     (514,514), (516,516), (520,528), (528,576), (544,544), (576,520), (640,640), (768,768)]

def matchedCD : Array (Nat × Nat) :=
  #[(0,0), (1,2), (2,8), (4,4), (8,1), (16,16)]

set_option maxHeartbeats 4000000 in
theorem transport_AB : MaskTransport 1024 2 leftParents rightParents matchedAB := by
  unfold MaskTransport
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem transport_BA : MaskTransport 1024 2 rightParents leftParents (flipCertificate matchedAB) := by
  unfold MaskTransport
  decide +kernel

theorem transport_CD : MaskTransport 32 1 thirdParents fourthParents matchedCD := by
  unfold MaskTransport
  decide +kernel

theorem transport_DC : MaskTransport 32 1 fourthParents thirdParents (flipCertificate matchedCD) := by
  unfold MaskTransport
  decide +kernel

#print axioms transport_AB
#print axioms transport_BA
#print axioms transport_CD
#print axioms transport_DC

end SmallCutTwins
