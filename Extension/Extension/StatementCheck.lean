import Splice
import Repair
import Switch
import Examples
import Regimes
import Breadth
import Tally
import Pieces
import Expansion
import Cubic
import Critical
import Girth
import Boundary
import Audit
import Block
import Branch
import Core
import FiniteCost
import Gap
import Kernels
import Locality
import Obstacle
import Partial
import Quartic
import Regular
import Star
import Tree

#check Obstacle.low
#print axioms Obstacle.low
#check Obstacle.pair
#print axioms Obstacle.pair
#check Partial.extension
#print axioms Partial.extension
#check Regular.scope
#print axioms Regular.scope
#check FiniteCost.exactCost
#print axioms FiniteCost.exactCost
#check Extension.blockEveryShape
#print axioms Extension.blockEveryShape
#check Extension.soundPaint
#print axioms Extension.soundPaint
#check Exterior.singleton
#print axioms Exterior.singleton
#check Exterior.oddEnds
#print axioms Exterior.oddEnds
#check Girth.component
#print axioms Girth.component
#check Girth.independent
#print axioms Girth.independent
#check Girth.uniqueContact
#print axioms Girth.uniqueContact
#check Girth.labels
#print axioms Girth.labels
#check Girth.oneMissing
#print axioms Girth.oneMissing
#check Girth.glue
#print axioms Girth.glue
#check Girth.singleton
#print axioms Girth.singleton
#check Girth.reduction
#print axioms Girth.reduction
#check Critical.obtainCore
#print axioms Critical.obtainCore
#check Critical.distinct
#print axioms Critical.distinct
#check Critical.closed
#print axioms Critical.closed
#check Critical.slide
#print axioms Critical.slide
#check Critical.travel
#print axioms Critical.travel
#check Critical.exchange
#print axioms Critical.exchange
#check Critical.matching
#print axioms Critical.matching
#check Critical.linked
#print axioms Critical.linked
#check Critical.noncut
#print axioms Critical.noncut
#check Critical.noThree
#print axioms Critical.noThree
#check Critical.fourLists
#print axioms Critical.fourLists
#check Critical.fourObstruction
#print axioms Critical.fourObstruction
#check Cubic.endSet
#print axioms Cubic.endSet
#check Cubic.step
#print axioms Cubic.step
#check Cubic.contact
#print axioms Cubic.contact
#check Cubic.equalColor
#print axioms Cubic.equalColor
#check Cubic.fourPath
#print axioms Cubic.fourPath
#check Cubic.adjacent
#print axioms Cubic.adjacent
#check Cubic.cubicLists
#print axioms Cubic.cubicLists
#check Cubic.freshLabels
#print axioms Cubic.freshLabels
#check Cubic.obstruction
#print axioms Cubic.obstruction
#check Cubic.girthBound
#print axioms Cubic.girthBound
#check Expansion.charge
#print axioms Expansion.charge
#check Expansion.sumCharge
#print axioms Expansion.sumCharge
#check Expansion.strictExpansion
#print axioms Expansion.strictExpansion
#check Expansion.iterate
#print axioms Expansion.iterate
#check Expansion.radiusLarge
#print axioms Expansion.radiusLarge
#check Expansion.splitEdges
#print axioms Expansion.splitEdges
#check Expansion.capacity
#print axioms Expansion.capacity
#check Expansion.layer
#print axioms Expansion.layer
#check Expansion.grow
#print axioms Expansion.grow
#check Expansion.escapes
#print axioms Expansion.escapes
#check Expansion.columns
#print axioms Expansion.columns
#check Expansion.packing
#print axioms Expansion.packing
#check Expansion.account
#print axioms Expansion.account
#check Expansion.smallSafe
#print axioms Expansion.smallSafe
#check Pieces.swapPair
#print axioms Pieces.swapPair
#check Pieces.approach
#print axioms Pieces.approach
#check Pieces.noExit
#print axioms Pieces.noExit
#check Pieces.universal
#print axioms Pieces.universal
#check Pieces.triangleClique
#print axioms Pieces.triangleClique
#check Pieces.dichotomy
#print axioms Pieces.dichotomy
#check Pieces.coreOfFailure
#print axioms Pieces.coreOfFailure
#check Pieces.safe
#print axioms Pieces.safe
#check Pieces.joinRobust
#print axioms Pieces.joinRobust
#check Pieces.saturated
#print axioms Pieces.saturated
#check Pieces.merge
#print axioms Pieces.merge
#check Pieces.cliqueShort
#print axioms Pieces.cliqueShort
#check Pieces.enlarge
#print axioms Pieces.enlarge
#check Pieces.shape
#print axioms Pieces.shape
#check Pieces.disjoint
#print axioms Pieces.disjoint
#check Pieces.splitPieces
#print axioms Pieces.splitPieces
#check Breadth.build
#print axioms Breadth.build
#check Breadth.climb
#print axioms Breadth.climb
#check Breadth.simplifyTrip
#print axioms Breadth.simplifyTrip
#check Breadth.cycleRobust
#print axioms Breadth.cycleRobust
#check Breadth.seeds
#print axioms Breadth.seeds
#check Breadth.top
#print axioms Breadth.top
#check Tally.fit
#print axioms Tally.fit
#check Tally.validity
#print axioms Tally.validity
#check Tally.poolUnique
#print axioms Tally.poolUnique
#check Tally.owner
#print axioms Tally.owner
#check Tally.enumerate
#print axioms Tally.enumerate
#check Tally.decompose
#print axioms Tally.decompose
#check Tally.index
#print axioms Tally.index
#check Tally.smallRegion
#print axioms Tally.smallRegion
#check Switch.addLong
#print axioms Switch.addLong
#check Switch.switching
#print axioms Switch.switching
#check Switch.high
#print axioms Switch.high
#check Switch.volume
#print axioms Switch.volume
#check Switch.regular
#print axioms Switch.regular
#check Examples.takeComponent
#print axioms Examples.takeComponent
#check Examples.construction
#print axioms Examples.construction
#check Examples.lower
#print axioms Examples.lower
#check Regimes.roomRadius
#print axioms Regimes.roomRadius
#check Regimes.bracket
#print axioms Regimes.bracket
#check Regimes.logarithmic
#print axioms Regimes.logarithmic
#check Regimes.singleton
#print axioms Regimes.singleton
#check Regimes.below
#print axioms Regimes.below
#check Obstacle.pairPatch
#print axioms Obstacle.pairPatch
#check Repair.lowPatch
#print axioms Repair.lowPatch
#check Repair.density
#print axioms Repair.density
#check Repair.moore
#print axioms Repair.moore
#check Repair.pack
#print axioms Repair.pack
#check Repair.overlap
#print axioms Repair.overlap
#check Repair.assemble
#print axioms Repair.assemble
#check Repair.centerPatch
#print axioms Repair.centerPatch
#check Repair.proportional
#print axioms Repair.proportional
#check Repair.cycleTests
#print axioms Repair.cycleTests
#check Repair.uniform
#print axioms Repair.uniform
#check Splice.changes
#print axioms Splice.changes
#check Splice.swapDelta
#print axioms Splice.swapDelta
#check Splice.preserve
#print axioms Splice.preserve
#check Splice.connect
#print axioms Splice.connect
#check Splice.decay
#print axioms Splice.decay
#check Splice.connectedRepair
#print axioms Splice.connectedRepair
