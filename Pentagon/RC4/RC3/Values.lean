import Census
namespace Census
def expected : List (List Nat) :=
  [[24,45,35,22,6,23],[30,54,31,25,12,28],
   [16,16,3],[1536,7,3],[16,60,5],[1098,22452,96,16,9408],
   [138,276,190,139],[0,5,243],[1,3,27],[2,1,3],[3,0,1]]
theorem certified : report = expected := by native_decide
#print axioms certified
end Census
