/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketIdentification

/-! # Global unit-age mean of the entropy-calibrated tangent potential

The same source constant used in the chart soliton identity calibrates the
literal distinguished unit-age potential. Its mean is n/2, with genuine L²
integrability supplied by the full-mass original atlas proof.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Subtracting the actual original Nash limit gives a globally L² potential
with unit-age mean n/2. The explicit closed regularity inputs are retained. -/
theorem unitNashAnchor_limit_calibrated_potential_mean
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let τ : Q.times := ⟨-1, full.ge (by norm_num)⟩
    let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
    let F := distinguishedUnitPotential (Module.finrank ℝ E) full
    MemLp (fun y => F y - W) 2 μ ∧
      (∫ y, (F y - W) ∂μ) = (Module.finrank ℝ E : ℝ)/2 := by
  intro τ μ F
  have moments := P.unitNashAnchor_limit_eq_distinguished_mean hdim full hpole hH h17 hthree hW
  change MemLp F 2 μ ∧ W = (∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ)/2 ∧ _ at moments
  refine ⟨moments.1.sub (memLp_const W), ?_⟩
  rw [integral_sub (moments.1.integrable (by norm_num)) (integrable_const W),
    integral_const, probReal_univ, one_smul]
  linarith [moments.2.1]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
