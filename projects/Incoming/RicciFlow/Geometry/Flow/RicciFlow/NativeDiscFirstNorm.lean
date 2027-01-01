/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLocalOrders

/-! # Operator bounds for the metric and its inverse -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- Operator estimates in the very chart of the scalar
coefficient bounds, including the inverse derivative. -/
def nativeDiscFirstNormContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ x : M,
    let c := chartAt E x
    let H := pullbackMetricCoefficients g c.symm
    ∀ z ∈ c.target, ∀ R C : ℝ, 1 ≤ R → 0 ≤ C →
      (∀ u, ‖u‖ ^ 2 ≤ R * H z u u ∧ H z u u ≤ R * ‖u‖ ^ 2) →
      (∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
        |fderiv ℝ (fun p => H p a d) z v| ≤ C) →
      (H z).IsInvertible ∧ ‖H z‖ ≤ R ∧ ‖(H z).inverse‖ ≤ R ∧
      ‖fderiv ℝ H z‖ ≤ C ∧ ‖fderiv ℝ (fun p => (H p).inverse) z‖ ≤ R ^ 2 * C

open private metric_derivative metric_invertible from
  RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

private lemma first_inverse {H : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hs : ContDiffAt ℝ ∞ H z) (hi : ∀ᶠ p in 𝓝 z, (H p).IsInvertible)
    (R C : ℝ) (hr : 0 ≤ R) (hc : 0 ≤ C) (hn : ‖(H z).inverse‖ ≤ R)
    (hd : ‖fderiv ℝ H z‖ ≤ C) :
    ‖fderiv ℝ (fun p => (H p).inverse) z‖ ≤ R ^ 2 * C := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let A := fun p => (H p).inverse
  have h₀ := hi.self_of_nhds
  have ha : ContDiffAt ℝ ∞ A z := h₀.contDiffAt_map_inverse.comp z hs
  have he : (fun p => (H p).comp (A p)) =ᶠ[𝓝 z] fun _ => ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) := by
    filter_upwards [hi] with p hp
    ext l u
    rw [ContinuousLinearMap.comp_apply, show A p = (H p).inverse from rfl, hp.self_apply_inverse]
    rfl
  have h := ((hs.differentiableAt (by simp)).hasFDerivAt.clm_comp
    (ha.differentiableAt (by simp)).hasFDerivAt).fderiv.symm
  rw [he.fderiv_eq, fderiv_fun_const] at h
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro l hl
  have he' : H z (fderiv ℝ A z v l) + fderiv ℝ H z v (A z l) = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun h v) l
  have hi' := congrArg (H z).inverse (eq_neg_of_add_eq_zero_left he')
  rw [h₀.inverse_apply_self, map_neg] at hi'
  change ‖fderiv ℝ A z v l‖ ≤ _
  rw [hi', norm_neg]
  have hb : ‖A z l‖ ≤ R := by simpa only [hl, mul_one] using (H z).inverse.le_of_opNorm_le hn l
  have hv' : ‖fderiv ℝ H z v‖ ≤ C := by
    simpa only [hv, mul_one] using (fderiv ℝ H z).le_of_opNorm_le hd v
  calc
    _ ≤ R * ‖fderiv ℝ H z v (A z l)‖ := (H z).inverse.le_of_opNorm_le hn _
    _ ≤ R * (C * R) := mul_le_mul_of_nonneg_left
      (((fderiv ℝ H z v).le_of_opNorm_le hv' _).trans (mul_le_mul_of_nonneg_left hb hc)) hr
    _ = _ := by ring

omit [T2Space M] [SigmaCompactSpace M] in
/-- Use positivity in the sum and difference directions and
differentiate the inverse identity in the fixed chart. -/
theorem native_disc_first_norm (g : SmoothRiemannianMetric II M) :
    nativeDiscFirstNormContract g := by
  intro x c H z hz R C hr hc he hd
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  obtain ⟨_, hs, hp, _⟩ := native_disc_pullback_metric g c hm
  have hr₀ := zero_le_one.trans hr
  have hi : ∀ᶠ p in 𝓝 z, (H p).IsInvertible := by
    filter_upwards [c.open_target.mem_nhds hz] with p h using metric_invertible _ (hp _ h).2
  have h₀ := hi.self_of_nhds
  have hsm : ContDiffAt ℝ ∞ H z := hs.contDiffAt (c.open_target.mem_nhds hz)
  have hD : ‖fderiv ℝ H z‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
    intro a ha
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
    intro d hd'
    rw [← metric_derivative H z (hsm.differentiableAt (by simp)), Real.norm_eq_abs]
    exact hd a d v ha.le hd'.le hv.le
  have hA : ‖(H z).inverse‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hr₀
    intro l hl
    let u := (H z).inverse l
    have hu := (he u).1
    rw [show H z u = l from h₀.self_apply_inverse _] at hu
    have hb : l u ≤ ‖u‖ := (le_abs_self _).trans (by
      simpa only [hl, one_mul, Real.norm_eq_abs] using l.le_opNorm u)
    change ‖u‖ ≤ R
    nlinarith only [hr₀, hu.trans (mul_le_mul_of_nonneg_left hb hr₀)]
  refine ⟨h₀, ?_, hA, hD, first_inverse hsm hi R C hr₀ hc hA hD⟩
  have hn (u) : 0 ≤ H z u u := by
    by_cases h : u = 0
    · simp [h]
    exact ((hp z hz).2 u h).le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hr₀
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hr₀
  intro d hd'
  have h₁ := hn (a + d)
  have h₂ := hn (a - d)
  have h₃ := (he a).2
  have h₄ := (he d).2
  have he' : H z d a = H z a d := (hp z hz).1 d a
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, he'] at h₁ h₂
  rw [ha, one_pow, mul_one] at h₃
  rw [hd', one_pow, mul_one] at h₄
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

end DifferentialGeometry.PDE.RicciFlow
end
