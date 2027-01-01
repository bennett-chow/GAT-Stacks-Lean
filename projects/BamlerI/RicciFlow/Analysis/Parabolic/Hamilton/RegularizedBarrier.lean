/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.RegularizedEquation
import RicciFlow.Analysis.Parabolic.Hamilton.BarrierEvolution
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # The actual regularized Hamilton barrier and its regularity -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual information density of the positively regularized solution. -/
def regularizedInformation (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (ε : ℝ) : ℝ → M → ℝ :=
  fun t x => (g t).inner x (gradientFun (g t) (fun y => u t y + ε) x)
    (gradientFun (g t) (fun y => u t y + ε) x) / (u t x + ε)

/-- The Hamilton barrier for the exact effective potential after regularization. -/
def regularizedHamiltonBarrier (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (ε A K G Q T a : ℝ) : ℝ → M → ℝ :=
  hamiltonBarrier (2 * K + 1 + 2 * Q ^ 2) (2 * G) Q T a
    (regularizedInformation g u ε)
    (fun t x => hamiltonEntropy (A + ε) (u t x + ε)) (fun t x => u t x + ε)

variable [I.Boundaryless] [T2Space M]

/-- Joint smoothness of the actual information density on the same time set,
including any endpoints already present in that set. -/
theorem regularizedInformation_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hg : LocallySmoothOn g J)
    {u : ℝ → M → ℝ} (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ t ∈ J, ∀ x, 0 ≤ u t x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (regularizedInformation g u ε)) (J ×ˢ univ) := by
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => u t x + ε)) (J ×ˢ univ) :=
    hu.add contMDiffOn_const
  exact (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
    g hg.contMDiffOn hw).div₀ hw
      (fun p hp => (add_pos_of_nonneg_of_pos (hpos p.1 hp.1 p.2) hε).ne')

/-- Joint smoothness of the full actual barrier on its original closed slab. -/
theorem regularizedHamiltonBarrier_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hg : LocallySmoothOn g J)
    {u : ℝ → M → ℝ} (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ t ∈ J, ∀ x, 0 ≤ u t x) (A K G Q T a : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (regularizedHamiltonBarrier g u ε A K G Q T a)) (J ×ˢ univ) := by
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => u t x + ε)) (J ×ˢ univ) :=
    hu.add contMDiffOn_const
  have he := regularizedInformation_contMDiffOn g hg hu hε hpos
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hamiltonEntropy (A + ε) (u p.1 p.2 + ε)) (J ×ˢ univ) :=
    hw.mul ((contMDiffOn_const (c := Real.log (A + ε))).sub (hw.log
    (fun p hp => (add_pos_of_nonneg_of_pos (hpos p.1 hp.1 p.2) hε).ne')))
  have htime : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => p.1 - a) := contMDiff_fst.sub contMDiff_const
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hamiltonTimeWeight (2 * K + 1 + 2 * Q ^ 2) (p.1 - a)) :=
    htime.mul (Real.contDiff_exp.contMDiff.comp
      ((contMDiff_const (c := -(2 * K + 1 + 2 * Q ^ 2))).mul htime))
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => 1 + (Q + 2 * G * T) * (p.1 - a)) :=
    contMDiff_const.add (contMDiff_const.mul htime)
  exact ((hb.contMDiffOn.mul he).sub hs).sub (hc.contMDiffOn.mul hw)

omit [I.Boundaryless] [T2Space M] in
/-- The barrier starts nonpositive on the original lower face. -/
theorem regularizedHamiltonBarrier_initial
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {ε A : ℝ} (hε : 0 < ε) (K G Q T a : ℝ) (x : M)
    (hpos : 0 ≤ u a x) (hA : u a x ≤ A) :
    regularizedHamiltonBarrier g u ε A K G Q T a a x ≤ 0 := by
  have hw : 0 < u a x + ε := add_pos_of_nonneg_of_pos hpos hε
  have hs := hamiltonEntropy_nonneg hw (add_le_add hA le_rfl)
  simp only [regularizedHamiltonBarrier, hamiltonBarrier, hamiltonTimeWeight,
    sub_self, mul_zero, Real.exp_zero, zero_mul, zero_sub, add_zero, one_mul]
  linarith only [hs, hw]

omit [I.Boundaryless] [T2Space M] in
/-- A preliminary gradient bound makes the regularized Hamilton barrier bounded
above, with no lower bound on the original positive solution. -/
theorem regularizedHamiltonBarrier_bounded
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {ε A K G Q T a t B : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (ht : t - a ∈ Icc 0 T) (x : M)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hpos : 0 ≤ u t x) (hA : u t x ≤ A)
    (hB : (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) ≤ B) :
    regularizedHamiltonBarrier g u ε A K G Q T a t x ≤ T * (B / ε) := by
  have hw : 0 < u t x + ε := add_pos_of_nonneg_of_pos hpos hε
  have hgrad : gradientFun (g t) (fun y => u t y + ε) x =
      gradientFun (g t) (u t) x := by
    rw [gradientFun_add (g t) hu mdifferentiableAt_const, gradientFun_const, add_zero]
  have hB0 : 0 ≤ B := (metric_inner_self_nonneg (g t) x _).trans hB
  have he : regularizedInformation g u ε t x ≤ B / ε := by
    unfold regularizedInformation
    rw [hgrad]
    exact (div_le_div_of_nonneg_right hB hw.le).trans
      (div_le_div_of_nonneg_left hB0 hε (by linarith))
  have hs := hamiltonEntropy_nonneg hw (add_le_add hA le_rfl)
  have hc : 0 ≤ 2 * K + 1 + 2 * Q ^ 2 := by positivity
  have hb := hamiltonTimeWeight_bounds hc ht.1 ht.2
  have hT : 0 ≤ T := ht.1.trans ht.2
  have ht0 : 0 ≤ t - a := ht.1
  have halpha : 0 ≤ 1 + (Q + 2 * G * T) * (t - a) := by positivity
  have hbeta := (mul_le_mul_of_nonneg_left he hb.1).trans
    (mul_le_mul_of_nonneg_right hb.2.1 (div_nonneg hB0 hε.le))
  unfold regularizedHamiltonBarrier hamiltonBarrier
  exact (sub_le_self _ (mul_nonneg halpha hw.le)).trans
    ((sub_le_self _ hs).trans hbeta)

end RicciFlow.Analysis.Parabolic
