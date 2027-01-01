/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Statement

/-! # Proposition 17.3 at unit scale in dimension `n` (statement)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3, statement lines 6003–6009, proof lines 7150–7316, final assembly
lines 7302–7316): for `Y < ∞` and `0 < ε ≤ ε̄(Y)`, on a Ricci flow on a compact
manifold, if `𝒩_{x₀,t₀}(r²) ≥ -Y` and `(x₀,t₀)` is strongly `(n-2, ε, r)`-split,
`(ε, r)`-static and `(ε, r)`-selfsimilar, then `r_Rm(x₀,t₀) ≥ ε r`.

This is the dimension-`n` form of `Prop173Statement`: the two strong coordinates
(`twoSplit`) become `n - 2` strong coordinates (`kSplit (n - 2)`), at unit scale on the
closed connected source rows `ClosedUnitRicciSource`. The entropy budget `Y` is `A`.
Nothing else in `UnitTwoSplitStaticSelfsimilarRadiusBound` depends on the dimension.
`prop173StatementGen_four_iff` shows the statement at `n = 4` is `Prop173Statement`.
Statement only; this is a named open child.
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

/-- `k` strong coordinates at the actual pole and unit scale (Bamler III,
`RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_4_weaker`, line 6007, with `k = n - 2`). -/
def kSplit (X : ClosedUnitRicciSource.{u} E) (k : ℕ) (η : ℝ) : Prop :=
  IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint (k : ℤ)

/-- Two strong coordinates are `kSplit 2`. -/
theorem kSplit_two (X : ClosedUnitRicciSource.{u} E) (η : ℝ) :
    X.kSplit 2 η ↔ X.twoSplit η := Iff.rfl

end ClosedUnitRicciSource

/-- **Proposition 17.3 at unit scale for the entropy budget `A`, with `k` strong
coordinates** (Bamler III, `RF-30-arxiv-2.tex`, `Prop_eps_reg_codim_4_weaker`, lines
6003–6009, used with `k = n - 2`). One tolerance `η₀` works for every closed row with
entropy `≥ -A`: `k` strong coordinates, staticity and selfsimilarity at tolerance
`η ≤ η₀` force the curvature radius at the pole to be at least `η`. -/
def UnitSplitStaticSelfsimilarRadiusBoundGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy → X.kSplit k η → X.almostStatic η → X.almostSelfsimilar η →
      ENNReal.ofReal η ≤ X.radius

/-- **Proposition 17.3 (`Prop_eps_reg_codim_4_weaker`) in dimension `n`, unit form,
every entropy budget** (Bamler III, `RF-30-arxiv-2.tex`, lines 6003–6009; proof lines
7150–7316). -/
def Prop173StatementGen (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → ∀ A : ℝ, UnitSplitStaticSelfsimilarRadiusBoundGen.{u} E (n - 2) A

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- With two coordinates the general radius bound is the four-dimensional one. -/
theorem unitSplitStaticSelfsimilarRadiusBoundGen_two_iff (A : ℝ) :
    UnitSplitStaticSelfsimilarRadiusBoundGen.{u} E 2 A ↔
      UnitTwoSplitStaticSelfsimilarRadiusBound.{u} E A := Iff.rfl

/-- **Compatibility at `n = 4`.** The dimension-`n` statement at `n = 4` is
`Prop173Statement`. -/
theorem prop173StatementGen_four_iff :
    Prop173StatementGen.{u} E 4 ↔ Prop173Statement.{u} E := Iff.rfl

end RicciFlow.Bamler.Structure
