/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import FromLocal
import ProjectiveGenericTransfer

/-! # Zariski connectedness from the original scheme hypotheses -/

open AlgebraicGeometry CategoryTheory

namespace MMPCheck

/-- Apply the local projective argument to the projective embedding
supplied over the actual target. -/
theorem zariski_fiber_preconnected : ZariskiFiberPreconnected := by
  apply zariski_from_local_graph
  intro M X hX r n j hj p hp x hno hd hc κ hk he
  exact @projective_generic_transfer ℂ (Fin (n + 1)) X.functionField _ _ _ _ M X
    r j hj p hp x hno hd hc _ _ κ hk he

end MMPCheck
