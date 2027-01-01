/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.NormalizedHeatPotential
import RicciFlow.CheegerJiangNaber.Heat.ConditionalReferenceMeasure
import RicciFlow.Geometry.Operator.MeanSquaredDistanceDefect

/-! Reference-measure normalization cancels exactly in the mean-corrected
heat potential. This does not assert heat-kernel or gradient-energy convergence. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
/-- A constant change of reference measure shifts the uncorrected potential
by the corresponding time-dependent spatial constant. -/
theorem PositiveHeatKernel.heatPotential_renormalized (K : PositiveHeatKernel g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {s : ℝ} (hs : 0 < s) (x y : M) :
    heatPotential n (K.renormalizedDensity c) s x y =
      heatPotential n K.density s x y - 4 * s * Real.log c := by
  unfold heatPotential
  rw [K.heatLogDensity_renormalized hc n hs x y]
  ring

/-- The quarter-mean correction cancels the logarithmic reference constant.
The normalization ball and the heat time are unchanged. -/
theorem PositiveHeatKernel.normalizedHeatPotential_renormalizedDensity
    (K : PositiveHeatKernel g) (hg : RiemannianMetricComplete g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {s : ℝ} (hs : 0 < s) (x : M) :
    normalizedHeatPotential g n (K.renormalizedDensity c) s x =
      normalizedHeatPotential g n K.density s x := by
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g x (4 * Real.sqrt s)
  let h := heatPotential n K.density s x
  let a := -(4 * s * Real.log c)
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h :=
    contMDiff_const.mul (K.heatLogDensity_smooth n hs x)
  have hB := riemannianBall_volume_ne_zero_ne_top g hg x
    (show 0 < 4 * Real.sqrt s by positivity)
  let : IsProbabilityMeasure μ[|B] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB.1 hB.2
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hi : Integrable (squaredDistanceDefect g h) μ[|B] := by
    have hrestrict : IntegrableOn (squaredDistanceDefect g h) B μ :=
      (((squaredDistanceDefect_smooth g hh).continuous.continuousOn).integrableOn_compact
        (hg.closedEBall_isCompact x (4 * Real.sqrt s))).mono_set
          (fun y hy => (show riemannianEDistOf g x y <
            ENNReal.ofReal (4 * Real.sqrt s) from hy).le)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hrestrict.to_average
  have he : heatPotential n (K.renormalizedDensity c) s x = (fun y => h y + a) := by
    funext y
    simpa only [h, a, sub_eq_add_neg] using K.heatPotential_renormalized hc n hs x y
  have hmean := integral_squaredDistanceDefect_add_const g μ[|B]
    (hh.mdifferentiable (by simp)) hi a
  funext y
  unfold normalizedHeatPotential
  rw [he]
  change (h y + a) + (∫ z, squaredDistanceDefect g (fun w => h w + a) z ∂μ[|B]) / 4 =
    h y + (∫ z, squaredDistanceDefect g h z ∂μ[|B]) / 4
  rw [hmean]
  ring

/-- The potential normalized using the rescaled density and its own rescaled
reference volume is exactly the original normalized potential. -/
theorem PositiveHeatKernel.normalizedHeatPotential_renormalizedReference
    (K : PositiveHeatKernel g) (hg : RiemannianMetricComplete g)
    {c : ℝ} (hc : 0 < c) (n : ℕ) {s : ℝ} (hs : 0 < s) (x : M) :
    normalizedPotential (heatPotential n (K.renormalizedDensity c) s x)
      (∫ y, squaredDistanceDefect g (heatPotential n (K.renormalizedDensity c) s x) y
        ∂(renormalizedRiemannianVolume g c)[|riemannianBallOf g x (4 * Real.sqrt s)]) =
      normalizedHeatPotential g n K.density s x := by
  rw [renormalizedRiemannianVolume_cond g hc]
  exact K.normalizedHeatPotential_renormalizedDensity hg hc n hs x

end CheegerJiangNaber
