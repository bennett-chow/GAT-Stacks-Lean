/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSharpSliceSmoothing
import DifferentialGeometry.Topology.MetricSpace.Lipschitz
import DifferentialGeometry.Topology.PiecewiseLinear.SmoothedRampPath

/-! # Smooth bounded tests for the intrinsic distance on an incomplete slice

Truncation precedes passage from the extended distance to a real number.
The resulting test also separates points in different components. A shifted
smooth positive part preserves the spatial support and the slope bound.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- For every intrinsic radius, one can test the truncated distance smoothly
with arbitrary accuracy and slope loss. The test vanishes at all points at or
beyond that radius, including all the other intrinsic components. -/
theorem closedSlice_exists_supported_smooth_distance_test
    (g : SmoothRiemannianMetric I M) (p : M) (R : ℝ≥0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let f (y : M) := (R : ℝ) - (min (R : ℝ≥0∞) (riemannianEDistOf g p y)).toReal
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x, |v x - f x| ≤ ε) ∧
      (∀ x, (R : ℝ≥0∞) ≤ riemannianEDistOf g p x → v x = 0) ∧
      ∀ x, Real.sqrt (normGradSqFun g v x) ≤ 1 + η := by
  intro f
  let δ := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have δeq : 4 * δ = ε := by dsimp [δ]; ring
  have lip : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let : RegularSpace M := inferInstance
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    intro x y
    have tr := lipschitzWith_truncateToReal_edist 1 R ENNReal.coe_ne_top p y x
    have same (a b : ℝ) : (R - a) - (R - b) = b - a := by ring
    have hd (a b : M) : edist a b = riemannianEDistOf g a b := rfl
    change edist (f x) (f y) ≤ edist x y
    simpa only [f,ENNReal.truncateToReal,ENNReal.coe_one,one_mul,edist_dist,Real.dist_eq,
      same,edist_comm y x,hd p x,hd p y] using tr
  obtain ⟨u,su,approx,slope⟩ := closedSlice_exists_smooth_test_of_intrinsic_lipschitz
    g f lip hδ hη
  let J (z : ℝ) := smoothRamp δ (z-2*δ)
  have sm : ContDiff ℝ ∞ J := (contDiff_smoothRamp δ).comp (contDiff_id.sub contDiff_const)
  refine ⟨J ∘ u,sm.contMDiff.comp su,?_,?_,?_⟩
  · intro x
    have pos : 0 ≤ f x := sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.coe_ne_top
      (min_le_left (R : ℝ≥0∞) (riemannianEDistOf g p x))).trans_eq (ENNReal.coe_toReal R))
    obtain ⟨lo,hi⟩ := abs_le.mp (approx x)
    obtain ⟨low,upper⟩ := abs_le.mp (abs_smoothRamp_sub_max_le hδ (u x-2*δ))
    change |smoothRamp δ (u x-2*δ) - f x| ≤ ε
    rw [abs_le]
    have small : max (u x - 2*δ) 0 ≤ f x := max_le (by linarith) pos
    constructor <;> linarith [le_max_left (u x-2*δ) 0]
  · intro x hx
    apply smoothRamp_of_le hδ
    have zero : f x = 0 := by simp [f,min_eq_left hx]
    have le := (abs_le.mp (approx x)).2
    rw [zero,sub_zero] at le
    linarith
  · intro x
    have dj := (hasDerivAt_smoothRamp δ (u x-2*δ)).comp (u x)
      ((hasDerivAt_id' (u x)).sub_const (2*δ))
    have formula : deriv J (u x) = 1 - Real.smoothTransition ((δ-(u x-2*δ))/(2*δ)) := by
      simpa only [Function.comp_def,mul_one] using dj.deriv
    have bounded : |deriv J (u x)| ≤ 1 := by
      rw [formula,abs_le]
      exact ⟨by linarith [Real.smoothTransition.le_one ((δ-(u x-2*δ))/(2*δ))],
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    change Real.sqrt (g.inner x (gradientFun g (fun y => J (u y)) x)
      (gradientFun g (fun y => J (u y)) x)) ≤ 1 + η
    rw [gradientFun_comp g (sm.differentiable (by simp) (u x))
      (su.mdifferentiableAt (by simp)),DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) bounded).trans (slope x)

end RicciFlow.VolumeDichotomy
