/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalAverageRestriction
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Actual original harmonic Gram errors vanish on the unit interior ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B2 squared Gram bounds and a vanishing Ricci error imply
vanishing normalized B1 errors for every coordinate pair, also under collapse. -/
theorem tendsto_original_unit_gram_errors
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    {k : ℕ} (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 2,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    ∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 1,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG α β
  let F (i : ℕ) (x : M i) :=
    ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
      (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
  have hRic1 : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    filter_upwards [hδzero.eventually (gt_mem_nhds zero_lt_one)] with i hi
    intro x hx v
    have hc : -((1 : ℝ) ^ 2) ≤ -δ i := by linarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Module.finrank ℝ E - 1)))
      (metric_inner_self_nonneg (g i) x v)).trans (hRic i x hx v)
  have hlarge : Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 2,
      F i x ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 2))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun i => div_nonneg (integral_nonneg (fun x => sq_nonneg _))
      measureReal_nonneg) ?_ (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hδzero.pow 2)
    intro i
    have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) < 2)
    exact (div_le_iff₀ (ENNReal.toReal_pos hv.1 hv.2)).mpr (hG i α β)
  exact tendsto_normalized_ball_integral_zero_of_larger_ball M g hg o
    zero_le_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
    hRic1 F (fun i => hGi i α β) (fun i x => sq_nonneg _) hlarge
end DifferentialGeometry
