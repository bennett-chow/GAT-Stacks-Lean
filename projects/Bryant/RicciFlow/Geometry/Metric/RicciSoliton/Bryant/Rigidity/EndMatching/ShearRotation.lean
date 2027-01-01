/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ShearTrace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationEnvelope

/-! # Tangential Ricci isotropy from first jets of the six rotation strains

A rotation in a tangent two-plane fixes the entire radial ray. Its metric strain
there compares two angular diagonal entries of the metric; the radial derivative
compares their radial derivatives. Normal variation converts the two estimates into
a Ricci estimate. A positive weighted trace and polarization complete the intrinsic
tensor bound.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem ricci_diagonal_estimate {s R r dG dD δ : ℝ} (hs : 1 ≤ s) (hR : |R| ≤ 1 / 2)
    (hE : 2 * s * (1 - R)⁻¹ * r = 2 * dG + s * dD) (hg : |dG| ≤ δ) (hd : |dD| ≤ δ) :
    |r| ≤ 3 * δ := by
  have hq : 0 < 1 - R := by linarith [(abs_le.mp hR).2]
  have hq₂ : 1 - R ≤ 2 := by linarith [(abs_le.mp hR).1]
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have he : r = (1 - R) * (dG / s + dD / 2) := by
    field_simp [hsp.ne', hq.ne'] at hE ⊢
    linarith only [hE]
  rw [he, abs_mul, abs_of_pos hq]
  have ha := abs_add_le (dG / s) (dD / 2)
  rw [abs_div, abs_of_pos hsp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  have hdiv : |dG| / s ≤ |dG| := div_le_self (abs_nonneg _) hs
  apply (mul_le_mul hq₂ ha (abs_nonneg _) (by norm_num)).trans
  linarith

/-- On a Cartesian orthonormal pair tangent to the level, the value and one radial
derivative of its stabilizer strain control the difference of shear diagonals. -/
theorem diagonal_shear_of_rotation (hsol : PositiveSolitonChart g f) {x : E}
    (hx : x ∈ C.chart.source) (hs : 1 ≤ ‖x‖) (hR : |metricScalarAt g (C.chart x)| ≤ 1 / 2)
    (u v : E) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {δ : ℝ}
    (hV : ‖rotationStrainForm C.gram x (planeGenerator u v) u v‖ ≤ δ)
    (hD : ‖rotationStrainDerivative C.gram x (radialDirection x) (planeGenerator u v) u v‖ ≤ δ) :
    |C.shearForm x v v - C.shearForm x u u| ≤ (3 + |C.levelRicciMean x|) * δ := by
  let A := planeGenerator u v
  let θ := radialDirection x
  have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hux : ⟪u, x⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hvx : ⟪v, x⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hAu : A u = v := by simp [A, hu, hvu]
  have hAv : A v = -u := by simp [A, hv, huv]
  have hAx : A x = 0 := by simp [A, hux, hvx]
  have hAθ : A θ = 0 := by simp only [θ, radialDirection, map_smul, hAx, smul_zero]
  let G := C.gram x
  let D := fderiv ℝ C.gram x θ
  have hGd : |G v v - G u u| ≤ δ := by
    simpa only [rotationStrainForm_apply, ← show A = planeGenerator u v from rfl, hAx, hAu, hAv,
      map_zero, zero_apply, zero_add, map_neg, ← sub_eq_add_neg, Real.norm_eq_abs] using hV
  have hDd : |D v v - D u u| ≤ δ := by
    simpa only [rotationStrainDerivative_apply, ← show A = planeGenerator u v from rfl,
      ← show θ = radialDirection x from rfl, hAx, hAθ, hAu, hAv, map_zero, zero_apply, zero_add,
      map_neg, ← sub_eq_add_neg, Real.norm_eq_abs] using hD
  let L : E →L[ℝ] TangentSpace I₄ (C.chart x) := mfderiv I₄ I₄ C.chart x
  let r (w : E) := ricciTensor g (C.chart x) (L w) (L w)
  let R := metricScalarAt g (C.chart x)
  have hR₁ : R < 1 := by linarith [(abs_le.mp hR).2]
  have he (w : E) (hw : ⟪x, w⟫_ℝ = 0) :
      2 * G w w + ‖x‖ * D w w = 2 * ‖x‖ * (1 - R)⁻¹ * r w := by
    have hz := C.gram_radial_evolution hsol hx hR₁ w w hw hw
    change 2 * G w w + fderiv ℝ C.gram x x w w = _ at hz
    have hX := norm_smul_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
    have hlin := congrArg (fun z => fderiv ℝ C.gram x z w w) hX
    change fderiv ℝ C.gram x (‖x‖ • θ) w w = fderiv ℝ C.gram x x w w at hlin
    rw [map_smul, smul_apply, smul_apply, smul_eq_mul] at hlin
    exact (congrArg (2 * G w w + ·) hlin).trans hz
  have hEd : 2 * ‖x‖ * (1 - R)⁻¹ * (r v - r u) =
      2 * (G v v - G u u) + ‖x‖ * (D v v - D u u) := by
    linarith only [he u hxu, he v hxv]
  have hr := ricci_diagonal_estimate hs hR hEd hGd hDd
  have hsplit : C.shearForm x v v - C.shearForm x u u =
      (r v - r u) - C.levelRicciMean x * (G v v - G u u) := by
    change (r v - _ * G v v) - (r u - _ * G u u) = _
    ring
  rw [hsplit]
  apply (abs_sub _ _).trans
  rw [abs_mul, add_mul]
  exact add_le_add hr (mul_le_mul_of_nonneg_left hGd (abs_nonneg _))

/-- Convert a Cartesian tangential tensor estimate back to the actual metric norm. -/
theorem intrinsic_shear_of_chart_bound {x : E} (hx : x ∈ C.chart.source)
    {J d : ℝ} (hJ : 0 ≤ J) (hd : 0 ≤ d)
    (hco : ∀ z : E, ‖z‖ ^ 2 ≤ J * C.gram x z z)
    (hS : ∀ z w : E, ⟪x, z⟫_ℝ = 0 → ⟪x, w⟫_ℝ = 0 → |C.shearForm x z w| ≤ d * ‖z‖ * ‖w‖)
    (u v : TangentSpace I₄ (C.chart x))
    (hu : g.inner _ (gradFun g f (C.chart x)) u = 0)
    (hv : g.inner _ (gradFun g f (C.chart x)) v = 0) :
    |C.tangentialShear x u v| ≤ J * d * √(g.inner _ u u) * √(g.inner _ v v) := by
  let L : E ≃L[ℝ] TangentSpace I₄ (C.chart x) :=
    (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).mfderivToContinuousLinearEquiv (by simp)
  let Z (w : TangentSpace I₄ (C.chart x)) : E := L.symm w
  have hZ (w : TangentSpace I₄ (C.chart x)) : mfderiv I₄ I₄ C.chart x (Z w) = w :=
    L.apply_symm_apply w
  have ht (w : TangentSpace I₄ (C.chart x))
      (hw : g.inner _ (gradFun g f (C.chart x)) w = 0) : ⟪x, Z w⟫_ℝ = 0 := by
    have he := C.gradient_chart hx (Z w)
    rw [hZ, hw, real_inner_smul_left] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (inv_ne_zero (C.start_pos.trans ((C.source_iff x).mp hx)).ne')
  have hn (w : TangentSpace I₄ (C.chart x)) : ‖Z w‖ ≤ √J * √(g.inner _ w w) := by
    have ha := hco (Z w)
    change ‖Z w‖ ^ 2 ≤ J * g.inner _ (L (L.symm w)) (L (L.symm w)) at ha
    rw [L.apply_symm_apply] at ha
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hJ] using Real.sqrt_le_sqrt ha
  have h := hS (Z u) (Z v) (ht u hu) (ht v hv)
  have he : C.shearForm x (Z u) (Z v) = C.tangentialShear x u v :=
    (C.shearForm_eq x (Z u) (Z v)).trans (congrArg₂ (C.tangentialShear x) (hZ u) (hZ v))
  rw [he] at h
  apply h.trans
  calc
    _ ≤ d * (√J * √(g.inner _ u u)) * (√J * √(g.inner _ v v)) := by
      gcongr <;> exact hn _
    _ = _ := by rw [← Real.sq_sqrt hJ]; ring_nf; simp [Real.sqrt_nonneg]

end BryantBlueprint.NormalEndChart
