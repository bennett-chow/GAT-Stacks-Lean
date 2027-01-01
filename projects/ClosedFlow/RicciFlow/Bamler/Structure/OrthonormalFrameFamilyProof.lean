/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.OrthonormalFrameFamily
import RicciFlow.Bamler.Structure.Box218ChartDefectLowerSemicontSplit

/-! # Box 2.18, child (Ls-1): continuous Gram–Schmidt, proved

Bamler III, arXiv:2009.03243v2, Theorem 2.18 via Theorem 15.69 (second paragraph, l.5607–5614).
`OrthonormalFrameFamilyStatement` (`Box218ChartDefectLowerSemicontSplit.lean:63`, frozen) is the
generic `RicciFlow.Analysis.Manifold.exists_orthonormalFrameFamily`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

universe u v

/-- **(Ls-1) proved:** continuous Gram–Schmidt for a family of symmetric bilinear forms that is
separately continuous at `x₀`. -/
theorem orthonormalFrameFamily : OrthonormalFrameFamilyStatement.{u, v} := by
  intro X _ E _ _ _ d G x₀ hsymm hG e₀ h₀
  exact RicciFlow.Analysis.Manifold.exists_orthonormalFrameFamily G x₀ hsymm hG e₀ h₀

end RicciFlow.Bamler.Structure
