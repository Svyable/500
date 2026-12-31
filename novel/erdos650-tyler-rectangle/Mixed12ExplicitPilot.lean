import Mixed12CatalogReplay
import Mixed12ExplicitReplay
namespace Tyler650.Mixed12
def pilotC : List Cand := [(0,6,3),(0,6,4),(0,6,5),(1,6,5),(4,6,3),(4,6,4),(4,6,5),(5,6,5),(8,0,4),(8,0,6),(8,6,3),(8,6,4),(8,6,5),(9,0,6),(9,6,5),(10,0,6),(11,0,6),(12,0,3),(12,0,6),(12,1,3),(12,1,6),(12,3,4),(12,3,5),(12,3,6),(12,6,3),(12,6,4),(12,6,5),(13,0,6),(13,1,5),(13,1,6),(13,3,6),(13,6,5),(14,0,6),(14,1,6),(14,3,6),(15,0,6),(15,1,6),(15,3,6)]
def pilotK : List (Cand×Cand) := [((5,6,5),(12,0,3)),((5,6,5),(12,1,3)),((8,0,4),(9,6,5)),((8,0,4),(12,1,6)),((8,0,4),(12,3,6)),((8,0,4),(13,3,6)),((8,6,3),(13,1,5)),((8,6,4),(12,3,5)),((9,0,6),(13,1,5)),((9,6,5),(8,0,4)),((10,0,6),(12,3,4)),((10,0,6),(12,3,5)),((12,0,3),(5,6,5)),((12,0,3),(13,1,6)),((12,1,3),(5,6,5)),((12,1,6),(8,0,4)),((12,3,4),(10,0,6)),((12,3,5),(8,6,4)),((12,3,5),(10,0,6)),((12,3,6),(8,0,4)),((12,6,3),(13,1,5)),((12,6,4),(13,1,5)),((13,1,5),(8,6,3)),((13,1,5),(9,0,6)),((13,1,5),(12,6,3)),((13,1,5),(12,6,4)),((13,1,6),(12,0,3)),((13,3,6),(8,0,4))]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand0 : candCoverAt pattern35 pilotC 0=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand1 : candCoverAt pattern35 pilotC 1=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand2 : candCoverAt pattern35 pilotC 2=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand3 : candCoverAt pattern35 pilotC 3=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand4 : candCoverAt pattern35 pilotC 4=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand5 : candCoverAt pattern35 pilotC 5=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand6 : candCoverAt pattern35 pilotC 6=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand7 : candCoverAt pattern35 pilotC 7=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand8 : candCoverAt pattern35 pilotC 8=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand9 : candCoverAt pattern35 pilotC 9=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand10 : candCoverAt pattern35 pilotC 10=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand11 : candCoverAt pattern35 pilotC 11=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand12 : candCoverAt pattern35 pilotC 12=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand13 : candCoverAt pattern35 pilotC 13=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand14 : candCoverAt pattern35 pilotC 14=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotCand15 : candCoverAt pattern35 pilotC 15=true := by
  decide +kernel
theorem pilotCandCover : candCover pattern35 pilotC=true := by
  apply candCover_of_at
  intro a
  fin_cases a
  · exact pilotCand0
  · exact pilotCand1
  · exact pilotCand2
  · exact pilotCand3
  · exact pilotCand4
  · exact pilotCand5
  · exact pilotCand6
  · exact pilotCand7
  · exact pilotCand8
  · exact pilotCand9
  · exact pilotCand10
  · exact pilotCand11
  · exact pilotCand12
  · exact pilotCand13
  · exact pilotCand14
  · exact pilotCand15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotPairCover : pairCover pattern35 pilotC pilotK=true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilotTripleCover : tripleCover pattern35 pilotC pilotK=true := by
  decide +kernel
theorem pilot_translate_no_triple : tripleBad pattern35=true :=
  tripleBad_of_explicit pilotCandCover pilotPairCover pilotTripleCover
#print axioms pilotCandCover
#print axioms pilotPairCover
#print axioms pilotTripleCover
#print axioms pilot_translate_no_triple
end Tyler650.Mixed12
