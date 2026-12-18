import Lean
import Counting
import Structure
import Boundary
import Contexts
import Chain
import Pentagon
import Geometry
import Multiplicity
import CutSearch
import Cuts
import RankBase
import BlockRank
import Span
import Width
import Girth
import Graph
import Connected
import Affine
import Solver
import Compile
import Coloring
import Results
import Dual
import Construct
import Witness
import Main
import Linear
import Selected
import Triangular
import Assembly
import Kernel
import Dimension
import Sharp
import Deficit
import Neighbors
import Recover
import Incidence
import Proposition
import Cost
import Inventory
import BlockSpace
import EdgeList
import Isolation
import BlockGeometry
import Paper
import Minimum
import Fast
import ChainSolver
import Tests
import Recognition
import Cover
import Recognize
import Census
import Complete
import Extra
import Words
import Rows
import Values
import Export
import Interpret
import CutSets
import Orientation
open Lean
def targets : List String := ["Counting", "Structure", "Boundary", "Contexts", "Chain", "Pentagon", "Geometry", "Multiplicity", "CutSearch", "Cuts", "RankBase", "BlockRank", "Span", "Width", "Girth", "Graph", "Connected", "Affine", "Solver", "Compile", "Coloring", "Results", "Dual", "Construct", "Witness", "Main", "Linear", "Selected", "Triangular", "Assembly", "Kernel", "Dimension", "Sharp", "Deficit", "Neighbors", "Recover", "Incidence", "Proposition", "Cost", "Inventory", "BlockSpace", "EdgeList", "Isolation", "BlockGeometry", "Paper", "Minimum", "Fast", "ChainSolver", "Tests", "Recognition", "Cover", "Recognize", "Census", "Complete", "Extra", "Words", "Rows", "Values", "Export","Interpret","CutSets","Orientation"]
run_cmd do
  let env ← getEnv
  let mut entries := #[]
  let mut seen : List String := []
  for (n, ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let md := env.header.moduleNames[i.toNat]!.toString
    unless targets.contains md do continue
    if !seen.contains md then seen := md :: seen
    match ci with
    | .axiomInfo info => unless info.isUnsafe do throwError "project axiom {n}"
    | .thmInfo _ =>
      let axs ← collectAxioms n
      for a in axs do
        unless [`propext,`Classical.choice,`Quot.sound,`Lean.ofReduceBool].contains a do
          throwError "unexpected dependency {a} of {n}"
      let deps := (axs.map (·.toString)).qsort (· < ·)
      entries := entries.push (md ++ "\t" ++ n.toString ++ "\t" ++ String.intercalate "," deps.toList)
    | _ => pure ()
  unless targets.all seen.contains do throwError "missing module"
  for s in entries.qsort (· < ·) do IO.println s
