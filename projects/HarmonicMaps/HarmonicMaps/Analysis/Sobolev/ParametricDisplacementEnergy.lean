/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricWeakDifferential
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.Analysis.Integration.ParametricL2Bounds


/-! # Integrated displacement under the same actual parametrization

Radial cancellation is integrated using the retained original metric gradients
and the positive Jacobian lower bound. Both image integrals remain literal.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual integrated coordinate displacement costs only the comparison-direction
energy and the squared geometric field error, on the same chart image. -/
theorem integral_parametric_weakDifferential_displacement_sq_le
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source)
    (hgrad : ∀ a z i, (hv a).weakGrad z i = g.inner (Ψ z) (G a (Ψ z))
      (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1)))
    {r c C : ℝ} (hc : 0 < c) (hball : Metric.ball (0 : E) r ⊆ Ψ.source)
    (hJ : ∀ z ∈ Metric.ball (0 : E) r, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (ξ : E) (X Y : (q : M) → TangentSpace I q)
    (hrad : ∀ z ∈ Metric.ball (0 : E) r, mfderiv 𝓘(ℝ, E) I Ψ z z = X (Ψ z))
    (herr : ∀ z ∈ Metric.ball (0 : E) r, Real.sqrt (g.inner (Ψ z)
      (X (Ψ z) - Y (Ψ z) - mfderiv 𝓘(ℝ, E) I Ψ z ξ)
      (X (Ψ z) - Y (Ψ z) - mfderiv 𝓘(ℝ, E) I Ψ z ξ)) ≤ C)
    (hY : IntegrableOn (fun q => ∑ a, (g.inner q (G a q) (Y q)) ^ 2)
      (Ψ '' Metric.ball (0 : E) r) (riemannianVolumeMeasure I M g))
    (hE : IntegrableOn (fun q => ∑ a, g.inner q (G a q) (G a q))
      (Ψ '' Metric.ball (0 : E) r) (riemannianVolumeMeasure I M g)) :
    IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
      (Metric.ball (0 : E) r) volume ∧
    (∫ z in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
      (2 / c) * (∫ q in Ψ '' Metric.ball (0 : E) r,
        ∑ a, (g.inner q (G a q) (Y q)) ^ 2 ∂riemannianVolumeMeasure I M g) +
      (2 * C ^ 2 / c) * (∫ q in Ψ '' Metric.ball (0 : E) r,
        ∑ a, g.inner q (G a q) (G a q) ∂riemannianVolumeMeasure I M g) := by
  let B := Metric.ball (0 : E) r
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let R := fun q => ∑ a, (g.inner q (G a q) (Y q)) ^ 2
  let A := fun q => ∑ a, g.inner q (G a q) (G a q)
  let F := fun q => 2 * R q + 2 * C ^ 2 * A q
  have hF : IntegrableOn F (Ψ '' B) (riemannianVolumeMeasure I M g) :=
    (hY.const_mul 2).add (hE.const_mul (2 * C ^ 2))
  have hFnonneg (q : M) : 0 ≤ F q := by
    apply add_nonneg
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun a _ => metric_inner_self_nonneg g q (G a q))
  have hcomp := integrableOn_comp_parametrization_of_density_lower_bound g Ψ₁ b
    measurableSet_ball hball hc hJ hF
  have hchange := integral_comp_parametrization_le_of_density_lower_bound g Ψ₁ b
    measurableSet_ball hball hc hJ hF (fun q _ => hFnonneg q)
  have hfixed := (DeGiorgi.memLp_weakDifferential_apply hv ξ).mono_measure
    (Measure.restrict_mono hball le_rfl)
  have hlinear := DeGiorgi.memLp_weakDifferential_apply_linear_sub_on_ball
    hv 0 hball (ContinuousLinearMap.id ℝ E)
  have hres : MemLp (fun z => DeGiorgi.weakDifferential hv z (ξ - z)) 2
      (volume.restrict B) := by
    convert hfixed.sub hlinear using 1
    funext z
    simp only [map_sub, ContinuousLinearMap.id_apply, sub_zero, Pi.sub_apply]
  have hi := hres.norm.integrable_sq
  refine ⟨hi, ?_⟩
  calc (∫ z in B, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
      ≤ ∫ z in B, F (Ψ z) := by
        apply integral_mono_ae hi hcomp
        exact ae_restrict_of_forall_mem measurableSet_ball fun z hz =>
          norm_parametric_weakDifferential_displacement_sq_le Ψ hv hgrad z ξ
            (X (Ψ z)) (Y (Ψ z)) (hrad z hz) (herr z hz)
    _ ≤ (∫ q in Ψ '' B, F q ∂riemannianVolumeMeasure I M g) / c := hchange
    _ = _ := by
      rw [integral_add (hY.const_mul 2) (hE.const_mul (2 * C ^ 2)),
        integral_const_mul, integral_const_mul]
      ring

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
