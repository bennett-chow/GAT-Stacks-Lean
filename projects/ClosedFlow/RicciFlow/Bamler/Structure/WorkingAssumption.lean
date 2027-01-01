/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic

/-! # Bamler III's working assumption at codimension `Δ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Assumption
`Aspt_working_ass` (line 4581): for every entropy bound `Y` there is `ε' > 0`
such that a point of a Ricci flow on a compact manifold with `N(r²) ≥ -Y` and
`[t - ε'⁻¹ r², t]` in the time domain has `r_Rm ≥ ε' r` once it is either
(i) strongly `(n + 3 - Δ, ε', r)`-split, or (ii) `(ε', r)`-static and
strongly `(n + 1 - Δ, ε', r)`-split.

The statement below is recorded on the closed unit sources of this directory,
with the supplied kernel slab containing the splitting window and the window
`[t - ε⁻¹ r², t]` inside the time domain (the source's `[t - ε'⁻¹ r², t] ⊂ I`;
without it alternative (i) fails for `Δ ≥ 3`, since splitting alone does not
constrain the flow outside its domain). It is phrased
for every tolerance `ε ≤ ε₀`, as `UnitOneSplitStaticRadiusBound` is; given the
monotonicity of both splitting and staticity in the tolerance, this agrees with
the source form at `ε = ε₀` whenever `ε₀ < 1`. The paper proves it for `Δ = 1`
(line 4595) and `Δ = 2` (Corollary after `Prop_eps_reg_codim_2`, line 5873);
`Δ = 4` is `Prop_reg_codim_4`. In the shared cone-limit engine,
`Thm_limit_from_almost_cone` takes it as a named hypothesis: `Δ = 3` for one
splitting coordinate and `Δ = 2` for two (coordination log 2026-11-28).
Staticity in alternative (ii) is `IsScaleNormalizedAlmostStatic`, whose scalar
mean carries the factor `r²`. The literal `IsAlmostStatic` (as printed) bounds
the unnormalized scalar mean by `ε` at every radius, which is weaker than the
scale-invariant condition for `r > 1` while the conclusion `ε r` is scale
covariant; the two agree at `r = 1` (`isScaleNormalizedAlmostStatic_one_iff`).
This file states it and checks that `Δ = 4` gives the native unit radius bound.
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

/-- Bamler III, `Aspt_working_ass`, at codimension `Δ`, on closed unit sources,
for every scale `r` and every tolerance below the threshold. -/
def WorkingAssumptionStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Δ : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ X : ClosedUnitRicciSource.{u} E,
    ∀ r : ℝ, 0 < r → X.kernelStart ≤ splittingStart X.time ε r →
    Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    (IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
        ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
      (IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time ε r X.data.basepoint ∧
        IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
          ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
    ENNReal.ofReal (ε * r) ≤ X.radius

/-- In dimension four the working assumption at `Δ = 4` gives the native unit
radius bound of the one-coordinate static branch, for every entropy budget. -/
theorem unitOneSplitStaticRadiusBound_of_workingAssumption_four
    (hdim : Module.finrank ℝ E = 4) (hW : WorkingAssumptionStatement.{u} E 4) (A : ℝ) :
    UnitOneSplitStaticRadiusBound.{u} E A := by
  obtain ⟨ε₀, hε₀, hbound⟩ := hW A
  refine ⟨ε₀, hε₀, fun η hη X hstart hN hsplit hstatic => ?_⟩
  have hk : (Module.finrank ℝ E : ℤ) + 1 - ((4 : ℕ) : ℤ) = 1 := by rw [hdim]; norm_num
  have hN' : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1 ^ 2) X.time
      X.data.basepoint := by
    rw [one_pow]
    exact hN
  have hstatic' := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mpr hstatic
  have h := hbound η hη X 1 one_pos hstart hstatic.time_domain hN'
    (Or.inr ⟨hstatic', by rw [hk]; exact hsplit⟩)
  rwa [mul_one] at h

end RicciFlow.Bamler.Structure
