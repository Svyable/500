import Rank546ShardsReplay

namespace Tyler650.Rank546Coverage

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t006 : (thirdOutputs ⟨6,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t027 : (thirdOutputs ⟨27,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t036 : (thirdOutputs ⟨36,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t047 : (thirdOutputs ⟨47,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem t230 : (thirdOutputs ⟨230,by decide⟩).all (fun a => decide (a∈survivorRanks))=true := by decide +kernel

#print axioms t006
#print axioms t027
#print axioms t036
#print axioms t047
#print axioms t230
end Tyler650.Rank546Coverage
