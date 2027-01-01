/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.HeatLaplacianMeanValue
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BoundedHeatBernsteinEnergy
import RicciFlow.Analysis.Integration.Measure.MovingCylinderLintegral
import RicciFlow.Geometry.Operator.HeatLaplacianBernstein
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Local actual heat Bernstein bound -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual local Bernstein bound from a local gradient bound. Both
reference volumes are retained, so later relative-volume cancellation needs no
noncollapse assumption. The energy and mean-value inputs are proved internally. -/
theorem local_heat_bernstein_bound
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {a b d : ℝ} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (o : M) {r Λ κ θ B S G : ℝ}
    (hr : 0 < r) (had : a < d - 8 * r ^ 2) (hdb : d < b)
    (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hbound : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      normGradSqFun (g t) (u t) x ≤ G)
    (hRm : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B)
    (hlower : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hscalar : ∀ t ∈ Ioo (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      -S ≤ metricScalarAt (g t) x)
    (hvol : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    let n := Module.finrank ℝ E
    let W := (n : ℝ) ^ 4 * B ^ 2 + 1
    let V := fun s => (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o s)
    let A := 4 * (Λ * r⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (4 * r ^ 2))
    (laplacian (LeviCivita (g d)) (g d) (u d) o) ^ 2 + W * normGradSqFun (g d) (u d) o ≤
      geometricMeanValueConstant n Λ (κ * r ^ 2) (θ * r ^ 2) (2 * r ^ 2) /
        (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
        ((n : ℝ) * (A * (8 * r ^ 2 * Real.sqrt (Λ ^ n) * G * V (4 * r))) +
          W * (4 * r ^ 2 * Real.sqrt (Λ ^ n) * G * V (2 * r))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let c := d - 8 * r ^ 2
  let τ := d - 4 * r ^ 2
  let W := (Module.finrank ℝ E : ℝ) ^ 4 * B ^ 2 + 1
  let P := fun t x => (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 +
    W * normGradSqFun (g t) (u t) x
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcτ : c < τ := by dsimp only [c, τ]; linarith
  have hτd : τ ≤ d := by dsimp only [τ]; linarith
  have hsub : Icc τ d ⊆ Icc c d := fun _ ht => ⟨hcτ.le.trans ht.1, ht.2⟩
  have hsubab : Icc τ d ⊆ Ioo a b :=
    fun _ ht => ⟨(had.trans hcτ).trans_le ht.1, ht.2.trans_lt hdb⟩
  have h24 : riemannianClosedBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hinner : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (2 * r) :=
    fun _ hx => (show riemannianEDistOf q o _ < ENNReal.ofReal (2 * r) from hx).le
  have henergy := bounded_heat_ball_bernstein_energy_le q g hflow had hcτ hτd hdb
    hΛ0 hΛ0 hS hG hW o (show 0 ≤ 2 * r by positivity)
    (show 2 * r < 3 * r by linarith) (show 3 * r < 4 * r by linarith)
    (hc.closedEBall_isCompact o (4 * r)) u hu heq hbound hlower hupper hscalar
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hL := RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg hu
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normGradSqFun (g p.1) (u p.1) p.2) (Ioo a b ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg hu
  have hP : ContinuousOn (Function.uncurry P)
      (Icc τ d ×ˢ riemannianClosedBallOf q o (2 * r)) :=
    (((hL.pow 2).add ((contMDiffOn_const (c := W)).mul hF)).continuousOn.mono
      (prod_mono hsubab (subset_univ _))).congr (fun _ _ => rfl)
  have hP0 (t : ℝ) (x : M) : 0 ≤ P t x :=
    add_nonneg (sq_nonneg _) (mul_nonneg hW (normGradSqFun_nonneg _ _ _))
  have hmass := Integration.Measure.moving_cylinder_lintegral_add_const_le q g hτd
    (hflow.metric_local_extension.mono (hsubab.trans Ioo_subset_Icc_self)) hΛ0
    (le_refl (0 : ℝ)) (hc.closedEBall_isCompact o (2 * r)) hinner P hP
    (fun t _ x _ => hP0 t x) (fun t ht x hx => hupper t (hsub ht) x (h24 hx)) henergy
  simp only [zero_add, zero_mul, add_zero] at hmass
  have hmean := heat_laplacian_bernstein_mean_value q hc hn g hflow o hr
    (had.trans hcτ) hdb (le_refl (r ^ 2)) hΛ hκ hθ hRic u hu heq hRm
    (fun t ht x hx => hlower t (hsub ht) x (h24 (hinner hx)))
    (fun t ht x hx => hupper t (hsub ht) x (h24 (hinner hx))) hvol
  have hcoef : 0 ≤ geometricMeanValueConstant (Module.finrank ℝ E) Λ
      (κ * r ^ 2) (θ * r ^ 2) (2 * r ^ 2) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) :=
    div_nonneg (geometricMeanValueConstant_pos _ hΛ0 _ _ _).le
      (mul_nonneg hr2.le measureReal_nonneg)
  have hh := hmean.trans (mul_le_mul_right hmass _)
  rw [← ENNReal.ofReal_mul hcoef] at hh
  have hD := timeCutoffDerivConstant_nonneg
  have hdc0 : 0 ≤ d - (d - 8 * r ^ 2) := by nlinarith [sq_nonneg r]
  have hdτ0 : 0 ≤ d - τ := sub_nonneg.mpr hτd
  have hτc0 : 0 ≤ τ - (d - 8 * r ^ 2) := sub_nonneg.mpr hcτ.le
  have hh' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hdc : d - c = 8 * r ^ 2 := by dsimp only [c]; ring
  have hdτ : d - τ = 4 * r ^ 2 := by dsimp only [τ]; ring
  have hτc : τ - c = 4 * r ^ 2 := by dsimp only [τ, c]; ring
  have hgap : 4 * r - 3 * r = r := by ring
  dsimp only [c, τ] at hdc hdτ hτc
  simpa only [c, τ, W, hdc, hdτ, hτc, hgap] using hh'

end RicciFlow.Analysis.Parabolic
