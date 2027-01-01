/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.GradientMeanValue
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BoundedBallGradientEnergy
import RicciFlow.Analysis.Integration.Measure.MovingCylinderLintegral

/-! # Preliminary pointwise gradient control from actual local geometry -/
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
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine pointwise gradient estimate for a bounded nonnegative heat
solution with potential. The Sobolev inequality, mean value and Caccioppoli
energy are produced internally from the actual local geometry. -/
theorem local_potential_gradient_bound
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ K Q G A : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hA : 0 < A)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 8 * r ^ 2) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 8 * r ^ 2) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hpos : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x, 0 ≤ u t x)
    (hbound : ∀ t ∈ Icc (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianClosedBallOf q o (4 * r), u t x ≤ A)
    (hcurv : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      S t x (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
        K * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hvlower : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianClosedBallOf q o (4 * r), -Q ≤ v t x)
    (hvgrad : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    let V := fun s => (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o s)
    let E₀ := Real.exp (2 * (Q + θ) * (8 * r ^ 2)) *
      (Λ * r⁻¹ ^ 2 + timeCutoffDerivConstant / (4 * r ^ 2)) *
      ((8 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) * (2 * A) ^ 2 * V (4 * r))
    (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) ≤
      (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * r ^ 2) (θ * r ^ 2) ((2 * K + 2 * Q + 1) * r ^ 2) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (E₀ + G * A ^ 2 * ((4 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) * V (2 * r))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let a := b - 8 * r ^ 2
  let c := b - 4 * r ^ 2
  have hac : a < c := by dsimp only [a, c]; linarith only [hr2]
  have hcb : c ≤ b := by dsimp only [c]; linarith only [hr2]
  have hab : a ≤ b := hac.le.trans hcb
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hsubo : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo_left hac.le
  have h24 : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
    fun _ hx => hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have h24c : riemannianClosedBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hdu : ContinuousOn (fun z : ℝ × M => deriv (fun t => u t z.2) z.1)
      (Ioo a b ×ˢ univ) := by
    intro z hz
    have hz' := (hu.mono (prod_mono_left Ioo_subset_Icc_self)).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    exact (DifferentialGeometry.Geometry.contMDiffAt_deriv_fst hz').continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t :=
    (heq t ht x).deriv.symm ▸ heq t ht x
  have hheat (t : ℝ) (ht : t ∈ Ioo a b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o (4 * r)) :
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x := by
    rw [(heq t ht x).deriv]
    have hh := mul_le_mul_of_nonneg_right (hvlower t ht x hx)
      (hpos t (Ioo_subset_Icc_self ht) x)
    change laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x ≤
      laplacian (metricCov (g t)) (g t) (u t) x + Q * u t x
    linarith only [hh]
  have henergy := bounded_subsolution_ball_gradient_energy_le q g hac hcb hg
    (zero_lt_one.trans_le hΛ) hΛ hθ hQ hA o
    (show 0 ≤ 2 * r by positivity) (show 2 * r < 3 * r by linarith)
    (show 3 * r < 4 * r by linarith) (hc.closedEBall_isCompact o (4 * r))
    u (fun t x => deriv (fun s => u s x) t) hu hdu hderiv hpos hbound
    hlower hupper hheat (fun t ht x hx => (le_abs_self _).trans (hvol t ht x hx))
  have hreg := RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
    g hg.contMDiffOn hu
  have hinner : riemannianBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (2 * r) := by
    intro x hx
    change riemannianEDistOf q o x < ENNReal.ofReal (2 * r) at hx
    change riemannianEDistOf q o x ≤ ENNReal.ofReal (2 * r)
    exact hx.le
  have hmass := Integration.Measure.moving_cylinder_lintegral_add_const_le q g hcb
    (hg.mono hsub) (zero_lt_one.trans_le hΛ) (mul_nonneg hG (sq_nonneg A))
    (hc.closedEBall_isCompact o (2 * r))
    hinner
    (fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hreg.continuousOn.mono (prod_mono hsub (subset_univ _)))
    (fun t _ x _ => metric_inner_self_nonneg (g t) x _)
    (fun t ht x hx => hupper t (hsub ht) x (h24c hx)) henergy
  have hmean := potential_gradient_mean_value q hc hn g o hr (le_refl (r ^ 2)) hΛ
    hκ hθ hK hQ hG hRic (hg.mono hsub) u v S
    (hu.mono (prod_mono_left hsub)) (fun t ht => hv t (hsubo ht))
    (fun t ht => hmetric t (hsubo ht)) (fun t ht => heq t (hsubo ht))
    (fun t ht x hx => by
      rw [abs_of_nonneg (hpos t (hsub (Ioo_subset_Icc_self ht)) x)]
      exact hbound t (hsub (Ioo_subset_Icc_self ht)) x (h24 hx))
    (fun t ht => hcurv t (hsubo ht))
    (fun t ht x hx => hvlower t (hsubo ht) x (h24 hx))
    (fun t ht => hvgrad t (hsubo ht))
    (fun t ht x hx => hlower t (hsub ht) x (h24 hx))
    (fun t ht x hx => hupper t (hsub ht) x (h24 hx))
    (fun t ht x hx => hvol t (hsubo ht) x (h24 hx))
  have hcoef : 0 ≤ geometricMeanValueConstant (Module.finrank ℝ E) Λ
      (κ * r ^ 2) (θ * r ^ 2) ((2 * K + 2 * Q + 1) * r ^ 2) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) :=
    div_nonneg (geometricMeanValueConstant_pos _ (zero_lt_one.trans_le hΛ) _ _ _).le
      (mul_nonneg hr2.le (measureReal_nonneg))
  have hh := hmean.trans (mul_le_mul_right hmass _)
  rw [← ENNReal.ofReal_mul hcoef] at hh
  have hnorm : 0 ≤ (g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o) :=
    metric_inner_self_nonneg (g b) o _
  have hba : b - a = 8 * r ^ 2 := by dsimp only [a]; ring
  have hca : c - a = 4 * r ^ 2 := by dsimp only [a, c]; ring
  have hbc : b - c = 4 * r ^ 2 := by dsimp only [c]; ring
  have hgap : 4 * r - 3 * r = r := by ring
  simp only [hba, hca, hbc, hgap] at hh
  dsimp only
  have hn' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hnorm, ENNReal.toReal_ofReal] at hn'
  · exact hn'
  · apply mul_nonneg hcoef
    have htime := timeCutoffDerivConstant_nonneg
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
    positivity

end RicciFlow.Analysis.Parabolic
