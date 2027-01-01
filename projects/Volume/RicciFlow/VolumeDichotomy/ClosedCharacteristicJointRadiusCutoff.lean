/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhase
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Joint radius cutoffs from the actual parabolic phase

The auxiliary smooth metric and intrinsic phase modulus remain geometric
inputs. The cutoff itself is constructed by the existing noncompact joint
smoothing engine. No time derivatives of a separately chosen slice cutoff
are inferred. Directional support uses the actual derivative and exact
plateaus, including boundary values of the radius shell.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Joint smoothing of the literal capped-square radius phase gives a single
smooth cutoff and bounds every genuine spacetime directional derivative.
The same auxiliary metric and phase modulus precede the chosen cutoff. -/
theorem exists_joint_radius_cutoff_of_intrinsic_phase
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (L : ℝ≥0) (hL : 1 ≤ (L : ℝ))
    (phase : ∀ x y, edist (characteristicRadiusPhase r (R x))
      (characteristicRadiusPhase r (R y)) ≤ (L : ℝ≥0∞) * riemannianEDistOf G x y) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ R x → η x = 1) ∧
      ∀ x (v : TangentSpace I x), |mvfderiv I η x v| ≤
        (Closing.splittingTrajectorySpatialCutoffConstant * L) * Real.sqrt (G.inner x v v) := by
  obtain ⟨η, smooth, _, range, low, high, grad⟩ :=
    Closing.splittingTrajectory_exists_uniform_capacity_cutoff G
      (fun x => characteristicRadiusPhase r (R x)) L hL phase
  refine ⟨η, smooth, range, ?_, ?_, ?_⟩
  · intro x hx
    exact low x (characteristicRadiusPhase_nonpos_of_radius_le hr hx)
  · intro x hx
    exact high x (le_of_eq (characteristicRadiusPhase_eq_one_of_radius_ge hr hx).symm)
  · intro x v
    rw [← inner_gradientFun G η x v]
    exact (G.abs_metric_inner_le_sqrt_metric_quadratic x (gradientFun G η x) v).trans
      (mul_le_mul_of_nonneg_right (grad x) (Real.sqrt_nonneg _))

/-- The canonical parabolic metric scale converts the constructed joint
cutoff's derivative into the required C/r² physical-clock bound. The clock
norm is structural metric data, rather than a cutoff-derivative hypothesis. -/
theorem exists_joint_radius_cutoff_with_clock_bound
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) {r A : ℝ}
    (hr : 0 < r) (small : r ≤ 1) (hA : 1 ≤ A)
    (phase : ∀ x y, edist (characteristicRadiusPhase r (R x))
      (characteristicRadiusPhase r (R y)) ≤ ENNReal.ofReal (A / r) * riemannianEDistOf G x y)
    (clock : (x : M) → TangentSpace I x)
    (clockNorm : ∀ x, Real.sqrt (G.inner x (clock x) (clock x)) ≤ 1 / r) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ R x → η x = 1) ∧
      ∀ x, |mvfderiv I η x (clock x)| ≤
        Closing.splittingTrajectorySpatialCutoffConstant * A / r ^ 2 := by
  let L : ℝ≥0 := ⟨A / r, div_nonneg (zero_le_one.trans hA) hr.le⟩
  have hL : 1 ≤ (L : ℝ) := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using small.trans hA)
  have lip : ∀ x y, edist (characteristicRadiusPhase r (R x))
      (characteristicRadiusPhase r (R y)) ≤ (L : ℝ≥0∞) * riemannianEDistOf G x y := by
    change ∀ x y, edist (characteristicRadiusPhase r (R x))
      (characteristicRadiusPhase r (R y)) ≤
        ENNReal.ofReal (L : ℝ) * riemannianEDistOf G x y at phase
    simpa only [ENNReal.ofReal_coe_nnreal] using phase
  obtain ⟨η, smooth, range, low, high, dir⟩ :=
    exists_joint_radius_cutoff_of_intrinsic_phase G R hr L hL lip
  refine ⟨η, smooth, range, low, high, fun x => (dir x (clock x)).trans ?_⟩
  calc
    _ ≤ (Closing.splittingTrajectorySpatialCutoffConstant * (L : ℝ)) * (1 / r) :=
      mul_le_mul_of_nonneg_left (clockNorm x)
        (mul_nonneg Closing.splittingTrajectorySpatialCutoffConstant_pos.le L.coe_nonneg)
    _ = _ := by
      change (Closing.splittingTrajectorySpatialCutoffConstant * (A / r)) * (1 / r) = _
      field_simp [hr.ne']

omit [T2Space M] [SigmaCompactSpace M] in
/-- A nonzero actual spacetime derivative lies strictly between the two
radius plateaus. No regularity of the raw radius is required for this fact. -/
theorem joint_radius_cutoff_directional_support
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) {r : ℝ}
    (η : M → ℝ) (smooth : ContMDiff I 𝓘(ℝ) ∞ η) (range : ∀ x, η x ∈ Icc 0 1)
    (low : ∀ x, R x ≤ ENNReal.ofReal r → η x = 0)
    (high : ∀ x, ENNReal.ofReal (2 * r) ≤ R x → η x = 1)
    (x : M) (v : TangentSpace I x) (nonzero : mvfderiv I η x v ≠ 0) :
    ENNReal.ofReal r < R x ∧ R x < ENNReal.ofReal (2 * r) := by
  have critical (h : gradientFun G η x = 0) : False := by
    apply nonzero
    rw [← inner_gradientFun G η x v, h]
    simp
  constructor
  · apply lt_of_not_ge
    intro hx
    have minAt : IsLocalMin η x := .of_forall fun y => by rw [low x hx]; exact (range y).1
    exact critical (gradientFun_eq_zero_of_isLocalMin G minAt
      (smooth.mdifferentiableAt (by simp)))
  · apply lt_of_not_ge
    intro hx
    have maxAt : IsLocalMax η x := .of_forall fun y => by rw [high x hx]; exact (range y).2
    exact critical (gradientFun_eq_zero_of_isLocalMax G maxAt
      (smooth.mdifferentiableAt (by simp)))

end RicciFlow.VolumeDichotomy
