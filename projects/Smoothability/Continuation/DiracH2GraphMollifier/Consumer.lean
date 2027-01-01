import Continuation.DiracH2GraphMollifier.All
import Continuation.DiracH2GraphMollifier.NonzeroScalarConsumer
import Continuation.DiracH2LocalGraph.Consumer

/-! Independent native downstream consumers use one mollifier for every graph jet.
The downstream local producers discharge the weak input/output first and second derivatives and
the native graph equation; the final consumers discharge that equation on actual smooth pairs.
This checks the full six-family route through the unchanged original H2 graph endpoint. -/
