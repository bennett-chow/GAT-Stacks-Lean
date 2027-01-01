/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalDelta

/-! # Axiom audit: local survival of Theorem 15.60 over leaves at `Δ ≥ 3` -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms thm1560RegularSliceDelta_of_windowNull
#print axioms thm1560NoEarlyDeath_of_regularSliceDelta
#print axioms thm1560LocalSurvival_of_children_delta
#print axioms thm1560LocalSurvival_of_leaves_delta
#print axioms thm1560KernelTranslation
