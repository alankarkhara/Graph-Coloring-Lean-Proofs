import Lean
import Wide
import Interface
import Cuts
import Boundary7
import Overlap
import Join
import Color
import GridPeel
import Scan
import Search7
import Schedule
import Verified9
import Patch
import Targets
import Faces
import Width7
import ExactGrid
import EndRank
import Transport
import Five
import Belts
import Product7
import Full
import Short
import Placement
import Witness7
import Marks
import Normal
import Bridge
import Order7
import Connected7
import Slots
import Channels
import Regular
import Degree
import Separation
import CoreSmall
import Girth7
import Family7
import CountWords
import Pairing
import EdgeCount
import SmallCut
import Eliminate
import Forest
import Shore
import Uniform
import NoFlip
import Axes
import RimCut
import StripCut
import SplitCost
import Round
import AllCuts
import FullMarks
import Orientation
import Inventory7
import Supports
import GlobalBounds
import Seams7
import Integrate7
import Linear7
import Dimension7
import Basis7
import Rank7
import WalkCount
import Minima7
import WidthMin
import LabelCost
import Theorem8
import Plan9
import Replay9
import Undirected
import DeltaMin
import Correspondence
open Lean
def targets : List String := ["Wide", "Interface", "Cuts", "Boundary7", "Overlap", "Join", "Color", "GridPeel", "Scan", "Search7", "Schedule", "Verified9", "Patch", "Targets", "Faces", "Width7", "ExactGrid", "EndRank", "Transport", "Five", "Belts", "Product7", "Full", "Short", "Placement", "Witness7", "Marks", "Normal", "Bridge", "Order7", "Connected7", "Slots", "Channels", "Regular", "Degree", "Separation", "CoreSmall", "Girth7", "Family7", "CountWords", "Pairing", "EdgeCount", "SmallCut", "Eliminate", "Forest", "Shore", "Uniform", "NoFlip", "Axes", "RimCut", "StripCut", "SplitCost", "Round", "AllCuts", "FullMarks", "Orientation", "Inventory7", "Supports", "GlobalBounds", "Seams7", "Integrate7", "Linear7", "Dimension7", "Basis7", "Rank7", "WalkCount", "Minima7", "WidthMin", "LabelCost", "Theorem8", "Plan9", "Replay9", "Undirected", "DeltaMin", "Correspondence"]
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
