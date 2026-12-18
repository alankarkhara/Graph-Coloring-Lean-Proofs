import Rows
import Values
open Census Boundary
-- Export only the RHS of the proved equality, plus the source graph and witnesses.
def payload := [expected,[pent0,pent1,pent2],edges0.map (fun e => [e.1,e.2]),
                edges1.map (fun e => [e.1,e.2])]
theorem payloadChecked : payload.head? = some report := by rw [certified]; rfl
#print axioms payloadChecked
#print axioms Census.saneBlocks
#print axioms Census.contextSpec
#print axioms Census.normalWords
#print axioms Census.uniqueWords
#print axioms Census.exhaustive
#print axioms Census.exactPath
#print axioms Census.unique
#print axioms Census.neighbor
#print axioms Census.properComplete
#print axioms Census.cutComplete
#print axioms Census.tallyMap
def main : IO Unit := IO.println (reprStr payload)
