/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import RicciFlow.VolumeDichotomy.ClosedInvariantHeatCovariance
import RicciFlow.VolumeDichotomy.ClosedLineGaussianMixedModes
import RicciFlow.VolumeDichotomy.ClosedLineFactorKernel

/-! # Identification of one native product heat measure by compact chart covariance -/
noncomputable section
open Set Function MeasureTheory ProbabilityTheory DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff BoundedContinuousFunction
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (F : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ F.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- A directional estimate for compact smooth tests on the earlier full-mass atlas
identifies the joint kernel at this later pole, with its actual transverse law at height zero. -/
theorem closedLine_product_row_of_compact_chart_covariance
    (indep : ClosedLineFactorProjectedIndependence F X e) (s t : I) (before : s < t)
    (p : F.Slice t) {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (m : M → F.Slice s) (hm : Continuous m) (emb : MeasurableEmbedding m)
    (g : SmoothRiemannianMetric (𝓡 d) M) (w : M → ℝ) (sw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w)
    (φ : ℝ → M → M) (smooth : ContMDiff (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) ∞ (uncurry φ))
    (zero : ∀ x, φ 0 x = x) (add : ∀ a b x, φ a (φ b x) = φ (a + b) x)
    (traj : ∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g w))
    (height : ∀ a x, w (φ a x) = w x + a) (agree : ∀ x, closedLineFactorReal F X e s (m x) = w x)
    (invariant : ∀ a x, closedLineFactorProjection F X e s (m (φ a x)) =
      closedLineFactorProjection F X e s (m x))
    (mass : F.kernel s t before.le p (range m) = 1) :
    let μ := (F.kernel s t before.le p).comap m
    let G := gaussianReal (closedLineFactorReal F X e t p) (2 * Real.toNNReal ((t : ℝ) - s))
    (∀ k θ : ℝ, ∀ f : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      |(∫ x, f x ∂μ)*(∫ v, Real.cos (k*v-θ) ∂G) - ∫ x, f x*Real.cos (k*w x-θ) ∂μ| ≤
        (2 * |k| * ((t : ℝ) - s)) * ∫ x, |g.inner x (gradientFun g w x) (gradientFun g f x)| ∂μ) →
      closedLineZeroSectionProductRow F X e s t before.le p =
        F.kernelProbability s t before.le p := by
  intro μ G est
  let ν := F.kernel s t before.le p
  let π := closedLineFactorProjection F X e s
  have meas := (closedLineFactorProjection_lipschitz F X e s).continuous.measurable
  let : IsProbabilityMeasure ν := (F.kernelProbability s t before.le p).property
  have map : μ.map m = ν := (emb.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one emb.measurableSet_range).mpr mass))
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff emb.measurable.aemeasurable).mp
      (map.symm ▸ (inferInstance : IsProbabilityMeasure ν))
  have projected : ν.map π = (closedLineZeroSectionProbability F X e s t before.le
      (closedLineFactorProjection F X e t p) : Measure (X s)) := by
    exact (closedLineFactor_projected_row F X e indep s t before.le p).trans
      (closedLineFactorKernel_apply F X e s t before.le _)
  apply closedLine_productRow_eq_of_mixed_gaussian_modes
  intro a k θ
  let b := a.compContinuous
    ⟨π ∘ m,(closedLineFactorProjection_lipschitz F X e s).continuous.comp hm⟩
  let c : M →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.cos (k*w x-θ),Real.continuous_cos.comp
      ((continuous_const.mul sw.continuous).sub continuous_const)⟩ 2 fun x y => by
        change dist (Real.cos (k*w x-θ)) (Real.cos (k*w y-θ)) ≤ 2
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [Real.cos_le_one (k*w x-θ),Real.neg_one_le_cos (k*w x-θ),
          Real.cos_le_one (k*w y-θ),Real.neg_one_le_cos (k*w y-θ)]
  have hst : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr before.le
  have factor := closedLine_invariant_covariance_of_compact_directional_estimate μ g w sw φ
    smooth zero add traj height c (∫ v, Real.cos (k*v-θ) ∂G) (2 * |k| * ((t : ℝ) - s))
    (by positivity) (est k θ) b (fun a' x => congrArg a (invariant a' x))
  have pull (f : F.Slice s → ℝ) : (∫ x, f x ∂ν) = ∫ x, f (m x) ∂μ := by
    rw [← map,emb.integral_map]
  rw [← projected,integral_map meas.aemeasurable a.continuous.aestronglyMeasurable]
  change (∫ x, a (π x) * Real.cos (k*closedLineFactorReal F X e s x-θ) ∂ν) =
    (∫ x, a (π x) ∂ν) * ∫ v, Real.cos (k*v-θ) ∂G
  rw [pull,pull (fun x => a (π x))]
  simp only [agree]
  exact factor.symm

end RicciFlow.VolumeDichotomy
