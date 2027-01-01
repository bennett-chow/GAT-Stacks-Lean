/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WorkingAssumption

/-! # The working assumption at `Δ = 2` from `Prop_eps_reg_codim_2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition
`Prop_eps_reg_codim_2` (line 5862) and the Corollary after it (line 5873):
for every entropy bound `Y` and every `0 < ε ≤ ε̄(Y)`, a point of a Ricci flow
on a compact manifold with `N(r²) ≥ -Y` which is strongly `(n - 1, ε, r)`-split
has `r_Rm ≥ ε r`. No staticity is assumed.

`EpsRegCodimTwoStatement` records the proposition on the closed unit sources of
this directory, at every scale `r > 0`, with the supplied kernel slab containing
the splitting window exactly as in `WorkingAssumptionStatement`. It is not proved in this
file: the source proof is by contradiction and a limit argument (§16). The domain form
`EpsRegCodimTwoDomainStatement` is proved hypothesis-free as `epsRegCodimTwoDomain`
(`Prop161Proved.lean`), and the Corollary as `workingAssumptionTwo`
(`WorkingAssumptionTwoProved.lean`).

`workingAssumptionTwo_of_children` proves the Corollary in every dimension: at
`Δ = 2` alternative (i) asks for `n + 1` strong splitting coordinates and
alternative (ii) for staticity and `n - 1` coordinates; both contain `n - 1`
coordinates by `IsStronglySplit.mono_dimension`, and staticity is discarded.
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **DEPRECATED: false as stated.** Bamler III, `Prop_eps_reg_codim_2`, on closed unit
sources, for every scale `r` and every tolerance below the threshold. It omits the
source's window condition `[t₀ - ε⁻¹ r², t₀] ⊂ I` (`Def_strong_splitting_map`, TeX
line 2049): `kernelStart` is not tied to `domain` and `IsStronglySplit` does not
require it, so a flow whose domain begins just before the pole, extended arbitrarily
and nearly flat outside its domain, violates it. Use `EpsRegCodimTwoDomainStatement`.
Kept, deprecated, for reference only; nothing consumes it. -/
def EpsRegCodimTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ Y : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ X : ClosedUnitRicciSource.{u} E,
    ∀ r : ℝ, 0 < r → X.kernelStart ≤ splittingStart X.time ε r →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
      ((Module.finrank ℝ E : ℤ) - 1) →
    ENNReal.ofReal (ε * r) ≤ X.radius

/-- Bamler III, `Prop_eps_reg_codim_2` (TeX line 5862), on closed unit sources, for every
scale `r` and every tolerance below the threshold, WITH the source's window condition
`Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier`: strong
`(n - 1, ε, r)`-splitting and the entropy bound give `r_Rm ≥ ε r`. -/
def EpsRegCodimTwoDomainStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ Y : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ X : ClosedUnitRicciSource.{u} E,
    ∀ r : ℝ, 0 < r → X.kernelStart ≤ splittingStart X.time ε r →
    Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
      ((Module.finrank ℝ E : ℤ) - 1) →
    ENNReal.ofReal (ε * r) ≤ X.radius

/-- Bamler III, Corollary after `Prop_eps_reg_codim_2` (line 5873): the working
assumption holds at `Δ = 2`, in every dimension. -/
theorem workingAssumptionTwo_of_children (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    WorkingAssumptionStatement.{u} E 2 := by
  intro Y
  obtain ⟨ε₀, hε₀, hbound⟩ := hCodim2 Y
  refine ⟨ε₀, hε₀, fun ε hε X r hr hstart hdom hN hsplit =>
    hbound ε hε X r hr hstart hdom hN ?_⟩
  rcases hsplit with h | ⟨-, h⟩
  · exact h.mono_dimension (by push_cast; omega)
  · exact h.mono_dimension (by push_cast; omega)

end RicciFlow.Bamler.Structure
