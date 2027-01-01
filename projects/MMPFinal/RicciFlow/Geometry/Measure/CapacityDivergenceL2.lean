/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.WeightedDivergenceIntegral
import RicciFlow.Geometry.Measure.CutoffTransportL2

/-!
# Zero total weighted divergence for an L2 field

Fixed-source capacity cutoffs remove the boundary of a smooth field with
finite metric energy and integrable weighted divergence. The measure is
the actual smooth positive weighted Riemannian volume; it need not be
finite. No existence or source-uniform rate for the cutoffs is asserted.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Capacity cutoffs force zero total weighted divergence for an L2 field. -/
theorem integral_weightedDivergence_eq_zero_of_capacity_l2
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    (hv : Integrable (fun x => g.inner x (v x) (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    (∫ x, weightedDivergence g m v x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) = 0 := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hconv := tendsto_integral_abs_weightedDivergence_cutoff_sub_of_l2
    g m χ v μ hχ0 hχ1 hlim he he0 hv hdiv
  have hc := fun j => integral_weightedDivergence_eq_zero_of_hasCompactSupport g hm hmpos
    (multiplySmoothVectorField (χ j) v)
    (isCompact_tsupport_multiplySmoothVectorField (χ j) (hχc j) v)
  have hb (j : ℕ) : |∫ x, weightedDivergence g m v x ∂μ| ≤
      ∫ x, |weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x| ∂μ := by
    have hn := norm_integral_le_integral_norm (μ := μ)
      (fun x => weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x)
    rw [integral_sub (hc j).1 hdiv, (hc j).2, zero_sub] at hn
    simpa only [Real.norm_eq_abs, abs_neg] using hn
  exact abs_nonpos_iff.mp (ge_of_tendsto hconv.2 (Filter.Eventually.of_forall hb))
end DifferentialGeometry.Integral.Measure
