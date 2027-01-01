/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # Proposition 17.3 at unit scale in dimension four (statement)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3, line ~6003): for `Y < ∞` and `0 < ε ≤ ε̄(Y)`, on a Ricci flow on
a compact manifold, if `𝒩_{x₀,t₀}(r²) ≥ -Y` and `(x₀,t₀)` is strongly
`(n-2, ε, r)`-split, `(ε, r)`-static and `(ε, r)`-selfsimilar, then
`r_Rm(x₀,t₀) ≥ ε r`.

Here `n = 4`, so `n - 2 = 2` strong coordinates, at the unit scale `r = 1` on the
actual closed connected source rows `ClosedUnitRicciSource` (the same rows as
`UnitOneSplitStaticRadiusBound`). `Y` is the entropy budget `A`. The general scale
`r` follows by the proved scale-normalized transport and is not part of this
statement. Statement only; nothing is proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

namespace ClosedUnitRicciSource
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two strong coordinates at the actual pole and unit scale (`n - 2` in dimension 4). -/
def twoSplit (X : ClosedUnitRicciSource.{u} E) (η : ℝ) : Prop :=
  IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint 2

/-- Literal almost selfsimilarity for the same original flow, kernel and pole. -/
def almostSelfsimilar (X : ClosedUnitRicciSource.{u} E) (η : ℝ) : Prop :=
  IsAlmostSelfsimilar X.data.S X.kernel X.time η 1 X.data.basepoint

end ClosedUnitRicciSource

/-- **Proposition 17.3 at unit scale for the entropy budget `A`.** One tolerance
`η₀` works for every closed row of the given model with entropy `≥ -A`: two strong
coordinates, staticity and selfsimilarity at tolerance `η ≤ η₀` force the curvature
radius at the pole to be at least `η`. -/
def UnitTwoSplitStaticSelfsimilarRadiusBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy → X.twoSplit η → X.almostStatic η → X.almostSelfsimilar η →
      ENNReal.ofReal η ≤ X.radius

/-- **Proposition 17.3 (`Prop_eps_reg_codim_4_weaker`), four-dimensional unit form,
every entropy budget.** -/
def Prop173Statement (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ A : ℝ, UnitTwoSplitStaticSelfsimilarRadiusBound.{u} E A

end RicciFlow.Bamler.Structure
