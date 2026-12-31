import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t018 : (thirdOutputs ⟨18,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t024 : (thirdOutputs ⟨24,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t035 : (thirdOutputs ⟨35,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t192 : (thirdOutputs ⟨192,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t018
#print axioms t024
#print axioms t035
#print axioms t192
end Tyler650.Rank546Coverage
