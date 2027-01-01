/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.Geometry.Curvature.LocalRicciLower
import RicciFlow.Geometry.Metric.Distance.BallContainment

/-! # Propagate one base-ball mass to all centers in a fixed inner ball -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Curvature RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison

/-- The exact coarse coefficient from the local relative-volume argument. -/
def localVolumePropagationConstant (n : ℕ) (K L rho v0 : ℝ) : ℝ :=
  v0 * Real.exp (-(Real.sqrt K * ((n : ℝ) - 1) * (L + rho))) /
    (2 * (L + rho)) ^ n

/-- Positive base mass and positive comparison radius give a positive
propagation coefficient, including K=0. -/
theorem localVolumePropagationConstant_pos (n : ℕ) (K : ℝ)
    {L rho v0 : ℝ} (hR : 0 < L + rho) (hv0 : 0 < v0) :
    0 < localVolumePropagationConstant n K L rho v0 := by
  exact div_pos (mul_pos hv0 (Real.exp_pos _)) (pow_pos (mul_pos (by norm_num) hR) _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive base mass and full-curvature control only on B(p,2L+1)
produce the exact uniform small-ball lower bound at every center in B(p,L).
The base radius rho, mass v0 and coefficient are unchanged across centers. -/
theorem volume_lower_on_inner_ball_of_base_volume
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    {K L rho v0 : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hv0 : 0 < v0)
    (hbase : ENNReal.ofReal v0 ≤
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p rho))
    (hcurv : ∀ y ∈ riemannianBallOf g p (2 * L + 1),
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ K) :
    0 < localVolumePropagationConstant (Module.finrank ℝ E) K L rho v0 ∧
      ∀ x ∈ riemannianBallOf g p L, ∀ r ∈ Ioc 0 (min 1 (L + rho)),
      ENNReal.ofReal (localVolumePropagationConstant (Module.finrank ℝ E) K L rho v0 *
        r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g x r) := by
  have hR : 0 < L + rho := add_pos hL hrho
  refine ⟨localVolumePropagationConstant_pos _ K hR hv0, ?_⟩
  intro x hx r hr
  have hxrev : p ∈ riemannianBallOf g x L := by
    change riemannianEDistOf g x p < ENNReal.ofReal L
    rw [riemannianEDistOf_comm]
    exact hx
  have hbaseSub := ball_subset_of_center_mem g x p hL.le hrho.le hxrev
  have houter : riemannianBallOf g x (L + rho) ⊆ riemannianBallOf g p (2 * L + 1) := by
    intro y hy
    have hy' := ball_subset_of_center_mem g p x hL.le hR.le hx hy
    exact hy'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hRic : ∀ y ∈ riemannianBallOf g x (L + rho), ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E : ℝ) - 1) * (Real.sqrt K) ^ 2) * g.inner y v v ≤
        ricciTensor g y v v := by
    intro y hy v
    rw [Real.sq_sqrt hK]
    exact ricci_lower_of_rmNorm_le g y
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) (hcurv y (houter hy)) v
  have hcomp := local_ball_volume_ratio g hcomplete x (Real.sqrt_nonneg K) hr.1
    (hr.2.trans (min_le_right _ _)) hRic
  have hmass := hbase.trans (measure_mono hbaseSub)
  let c := Real.exp (-(Real.sqrt K * ((Module.finrank ℝ E : ℝ) - 1) * (L + rho))) *
    (r / (2 * (L + rho))) ^ Module.finrank ℝ E
  have hr0 : 0 < r := hr.1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hprod := (mul_le_mul' (le_refl (ENNReal.ofReal c)) hmass).trans hcomp
  have heq : localVolumePropagationConstant (Module.finrank ℝ E) K L rho v0 *
      r ^ Module.finrank ℝ E = c * v0 := by
    simp only [localVolumePropagationConstant, c, div_eq_mul_inv]
    ring
  rw [heq, ENNReal.ofReal_mul hc]
  exact hprod

end RicciFlow.Geometry.Comparison
