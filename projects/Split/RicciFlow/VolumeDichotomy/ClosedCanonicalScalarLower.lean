/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityCanonicalCoordinate
import RicciFlow.VolumeDichotomy.CurvatureAtScalarScale

/-! # Appendix A scalar lower bound from the centered canonical heat test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open RicciFlow.Bamler.Entropy
open ProbabilityTheory
open scoped ENNReal

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- The fixed-radius contradiction for Proposition 2.1 uses only the
centered canonical coordinate and a single tolerance on the given model. -/
theorem scalar_lower_bound_of_canonical_heat_test
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hcyl : ∀ (x : M) (r : ℝ),
      SingleHeatCoordinateTest hn (μ x) ε r (scalarCanonicalCoordinate hn x) →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε*r → AdmissibleCurvatureCylinder hn x ρ)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hzero : ∀ o, BallVolumeRatioLimit g o 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x := by
  let r := 3/ε
  have hr : 0 < r := div_pos (by norm_num) hε
  have hscale : ε * r = 3 := by dsimp [r]; field_simp
  obtain ⟨A, hA, htest⟩ := singleHeatCoordinateTest_of_moments hn hdim hε hε1 hr
  let c := min 1 (ε/r^2)
  have hc : 0 < c := lt_min zero_lt_one (div_pos hε (sq_pos_of_pos hr))
  have hnonemptyDim : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  apply uniform_positive_lower_bound_of_exterior
    (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn)
    (metricScalar_smooth g).continuous (scalar_pos_of_zero_avr_cylinder_exclusion hn hexclude hzero)
  refine ⟨A, c, hc, ?_⟩
  intro x hAx
  by_contra! hlow
  have hs1 := hlow.le.trans (min_le_left (1 : ℝ) (ε/r^2))
  have hs2 : r^2 * metricScalarAt g x ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp (hlow.le.trans (min_le_right _ _))
  apply hexclude hzero x
  apply hcyl x r ?_ (5/2) (by norm_num) (by rw [hscale]; norm_num)
  apply htest x hAx hs1 hs2 (μ x) (hk.probability x)
    (scalarHeatSlice_of_comparison hn hdim μ hk.probability hk.comparison x)
    (fun s hs => (hk.duhamel x s hs).scalar_integrable)
    (fun s hs => (hk.duhamel x s hs).ricci_integrable)
    (fun s hs => (hk.duhamel x s hs).ricci_time_integrable)
    (fun s hs => (hk.duhamel x s hs).scalar_duhamel)
  apply hk.defect_time_measurable x (f x) _ _ (hA.trans_le hAx)
  · apply (div_le_iff₀ hε).2
    have he : ε^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr he)]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (sq_pos_of_pos hr)

end RicciFlow.VolumeDichotomy
