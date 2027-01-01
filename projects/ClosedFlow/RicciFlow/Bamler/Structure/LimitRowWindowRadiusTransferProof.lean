/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStar
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowWindowSmoothRadius

/-! # The window radius transfer, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (b) (l.5245)
and Corollary `Cor_RRstar_RR` (l.5264); Bamler II, Definition 9.20, Theorem 9.21 and
Lemma 9.23.

`limitRowWindowRadiusTransfer` proves the frozen `LimitRowWindowRadiusTransferStatement E`
(`LimitRowRegularStar.lean`) with no hypotheses, as the composite of two proved theorems:

* `limitRowRegularStar` (`LimitRowRegularStarProved.lean`): `ℛ ⊆ ℛ*` on the windows of limit
  rows, from Theorem 15.45(c)′ at `Δ = 1` (the chart Gaussian `chartKernelNashLocalU`). It
  uses neither this statement nor the Theorem 15.28 cover, so the route is not circular.
* `limitRowWindowSmoothRadius` (`LimitRowWindowSmoothRadius.lean`): at a point of `ℛ*` of a
  window, the row curvature radii along every family converging within the window
  correspondence have positive `liminf` (witness independence of Definition 9.20).

The Nash-entropy transfer route (`limitRowWindowRadiusTransfer_of_nashTransferCore'`) is not
needed.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The window radius transfer** (Bamler III `Thm_NN_in_limit` (b), `Cor_RRstar_RR`), with
no open children: a regular limit point lies in `ℛ*` (`limitRowRegularStar`), and along every
family converging to a point of `ℛ*` the row curvature radii have positive `liminf`
(`limitRowWindowSmoothRadius`). -/
theorem limitRowWindowRadiusTransfer : LimitRowWindowRadiusTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS W hW hconv
  have hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (W o).time.2⟩
  exact limitRowWindowSmoothRadius Y Z hlim φ R C hX a M hS hIn W
    (limitRowRegularStar E Y Z hlim φ R C hX a M hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' hW) hconv

end RicciFlow.Bamler.Structure
