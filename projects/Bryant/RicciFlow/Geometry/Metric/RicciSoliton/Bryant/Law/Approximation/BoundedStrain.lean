/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Stability

/-! # Intrinsic boundedness of the initial rotation strain

Combining the exact mixed components, the angular jet bound, and the radial decay
controls the Lie strain in the full Riemannian tensor norm on the original manifold.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : E → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E, (TangentSpace I₄ : M → Type _)⟯

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection

private theorem rotationStrainForm_symm (A : E →L[ℝ] E) {x : E} (hx : x ∈ C.chart.source)
    (v w : E) : rotationStrainForm C.gram x A v w = rotationStrainForm C.gram x A w v := by
  simp only [rotationStrainForm_apply]
  rw [C.gram_derivative_symm hx]
  have h (u v : E) : C.gram x u v = C.gram x v u := g.symm _ _ _
  rw [h (A v) w, h v (A w), add_comm (C.gram x w (A v))]

/-- Exact radial and angular decomposition of every Cartesian component of the rotation strain. -/
theorem rotationStrainForm_split (A : E →L[ℝ] E) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0)
    {x : E} (hx : x ∈ C.chart.source) (hRx : C.chartScalar x < 1) (u t : E) :
    let T := rotationStrainForm C.gram x A
    let θ := radialDirection x
    T u t = T (angularPart θ u) (angularPart θ t) + ⟪θ, u⟫_ℝ * ⟪θ, t⟫_ℝ * T θ θ := by
  let T := rotationStrainForm C.gram x A
  let θ := radialDirection x
  have hp := C.start_pos.trans ((C.source_iff x).mp hx)
  have hθ := norm_radialDirection hp
  have hxt : ‖x‖ • θ = x := norm_smul_radialDirection hp
  have hproj (u : E) : ⟪x, angularPart θ u⟫_ℝ = 0 := by
    conv_lhs => rw [← hxt]
    simp only [real_inner_smul_left, inner_angularPart θ u hθ, mul_zero]
  have hz (u : E) : T θ (angularPart θ u) = 0 :=
    C.rotationStrainForm_radial_tangent A hA hx hRx _ (hproj u)
  have hz' (u : E) : T (angularPart θ u) θ = 0 :=
    (C.rotationStrainForm_symm A hx _ _).trans (hz u)
  have hsplit (u : E) : angularPart θ u + ⟪θ, u⟫_ℝ • θ = u := sub_add_cancel _ _
  have hT (u t : E) : T u t = T (angularPart θ u) (angularPart θ t) +
      ⟪θ, u⟫_ℝ * ⟪θ, t⟫_ℝ * T θ θ := by
    conv_lhs => rw [← hsplit u, ← hsplit t]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hz, hz', mul_zero,
      add_zero, zero_add, mul_assoc]
    ring
  exact hT u t

variable [SigmaCompactSpace M]

/-- All Cartesian components of the true initial rotation strain decay at least as
`1/f`, for Euclidean test slots of unit size. -/
theorem rotation_strain_cartesian_bound (h : IntrinsicSphericalEndEstimates C) (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v w : E, ‖x‖ * |rotationStrainForm C.gram x A v w| ≤
      K * ‖v‖ * ‖w‖ := by
  have hAA (v : E) : ⟪v, A v⟫_ℝ = 0 := by
    linarith only [hA v v, real_inner_comm v (A v)]
  obtain ⟨B, hB, hb⟩ := h.angular_jets.rotation_tangential_bound A hA
  obtain ⟨J, hJ, hj⟩ :=
    h.curvature.rotation_radial_strain_decay C h.uniform_round h.scalar_leading A hAA
  refine ⟨4 * B + J, by positivity, ?_⟩
  have hN : Tendsto (norm : E → ℝ) L∞ atTop := tendsto_comap
  have hR : Tendsto C.chartScalar L∞ (𝓝 0) := C.scalar_zero_of_leading h.scalar_leading
  filter_upwards [hN.eventually hb, hj, hN.eventually (eventually_gt_atTop C.start),
    hR.eventually (gt_mem_nhds zero_lt_one)] with x htan hrad hxx hRx
  intro v w
  let θ := radialDirection x
  let T := rotationStrainForm C.gram x A
  have hx := (C.source_iff x).mpr hxx
  have hp := C.start_pos.trans hxx
  have hθ : ‖θ‖ = 1 := norm_radialDirection hp
  have hxt : ‖x‖ • θ = x := norm_smul_radialDirection hp
  have hT := C.rotationStrainForm_split A hA hx hRx
  have hTT := htan θ hθ v w
  rw [hxt, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ‖x‖ / 4)] at hTT
  have huv (u : E) : |⟪θ, u⟫_ℝ| ≤ ‖u‖ := by
    simpa only [hθ, one_mul] using abs_real_inner_le_norm θ u
  have hr' : ‖x‖ * |T θ θ| ≤ J := hrad
  change ‖x‖ * |T v w| ≤ _
  rw [hT]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hp.le).trans
  rw [mul_add, abs_mul, abs_mul]
  have hmix := mul_le_mul (mul_le_mul (huv v) (huv w) (abs_nonneg _) (norm_nonneg _))
    hr' (mul_nonneg hp.le (abs_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖x‖ / 4 * |T (angularPart θ v) (angularPart θ w)| ≤ B * ‖v‖ * ‖w‖ at hTT
  nlinarith only [hTT, hmix]

set_option maxHeartbeats 800000 in
-- Rewriting the transported orthonormal frame elaborates the manifold and model tangent spaces.
/-- Boundedness of the initial Lie strain in the full Riemannian tensor norm on the end. -/
theorem rotation_lift_strain_bounded (h : IntrinsicSphericalEndEstimates C) (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) (U : Vec)
    (hU : ∀ y : E, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    (H : Tensor0SField (I := I₄) (M := M) ∞ 2)
    (hH : ∀ y v w, H y (vec2 (I := I₄) v w) = lieDerivMetric g U y v w) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) 2 (H (C.chart x)) ≤ K := by
  obtain ⟨K, hK, hk⟩ := C.rotation_strain_cartesian_bound h A hA
  refine ⟨16 * K ^ 2, by positivity, ?_⟩
  have hell := h.uniform_round.inverse_ellipticity C (C.scalar_zero_of_leading h.scalar_leading)
  filter_upwards [hk, hell,
    tendsto_comap.eventually (eventually_gt_atTop (C.start + 2))] with x hKx hg hx
  let y := C.chart x
  let b := smoothOrthoFrameBasis g y
  have hb (i j) : g.inner y (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g y i j
  have hxs : x ∈ C.chart.source := (C.source_iff x).mpr (by linarith)
  let F := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hxs).mfderivToContinuousLinearEquiv (by simp)
  let v (i : Fin (Module.finrank ℝ E)) : E := F.symm (b i)
  have hv (i) : mfderiv I₄ I₄ C.chart x (v i) = b i := F.apply_symm_apply (b i)
  have hnorm (i) : ‖v i‖ ≤ √‖x‖ := by
    have h := hg (v i)
    have hunit : C.gram x (v i) (v i) = 1 := by
      change g.inner y (mfderiv I₄ I₄ C.chart x (v i)) (mfderiv I₄ I₄ C.chart x (v i)) = 1
      exact (congrArg₂ (fun a d => g.inner y a d) (hv i) (hv i)).trans (by simp [hb])
    rw [hunit, mul_one] at h
    exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr h
  have hp : 0 < ‖x‖ := by linarith [C.start_pos]
  have he (i j) : |H y (vec2 (I := I₄) (b i) (b j))| ≤ K := by
    rw [hH, ← hv i, ← hv j, C.lieDerivMetric_rotation_lift A U hU hx]
    have h₁ := hKx (v i) (v j)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (hnorm i) hK) (hnorm j)
      (norm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))
    rw [mul_assoc K (√‖x‖) (√‖x‖), Real.mul_self_sqrt (norm_nonneg x)] at h₂
    exact (mul_le_mul_iff_right₀ hp).mp ((h₁.trans h₂).trans_eq (mul_comm K ‖x‖))
  have hf := normSq0S_le_card_of_component_bound g y 2 b
    (metricInverseInBasis_of_orthonormal g b hb) (H y) K hK (fun slots => ?_)
  · have hcard : Fintype.card (Fin 2 → Fin (Module.finrank ℝ E)) = 16 := by
      norm_num [Fintype.card_fun, Euc]
    simpa only [hcard, Nat.cast_ofNat] using hf
  · rw [component0S_apply]
    have hslots : (fun i : Fin 2 => b (slots i)) = vec2 (I := I₄) (b (slots 0)) (b (slots 1)) :=
      funext fun i => by fin_cases i <;> rfl
    rw [hslots]
    exact he _ _


/-- Simultaneously construct the global cut-off vector and the actual smooth Lie strain.
The vector is the transported rotation on the exterior and its initial strain is
bounded there in the metric tensor norm. -/
theorem exists_rotation_lift_with_bounded_strain (h : IntrinsicSphericalEndEstimates C)
    (A : E →L[ℝ] E) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    ∃ (U : Vec) (H : Tensor0SField (I := I₄) (M := M) ∞ 2),
      (∀ y, f y ≤ C.start + 1 → U y = 0) ∧
      (∀ x : E, C.start + 2 ≤ ‖x‖ → C.chartField U x = A x) ∧
      (∀ y v w, H y (vec2 (I := I₄) v w) = lieDerivMetric g U y v w) ∧
      ∃ K ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) 2 (H (C.chart x)) ≤ K := by
  obtain ⟨U, hzero, hU⟩ := C.exists_smooth_rotation_lift A
  let D := DifferentialGeometry.PDE.RicciFlow.metricNabla0S g (metricDualOneForm g U)
  let H := D + transposeTwo D
  have hH (y : M) (v w : TangentSpace I₄ y) :
      H y (vec2 (I := I₄) v w) = lieDerivMetric g U y v w := by
    change (D y + transposeTwo D y) (vec2 (I := I₄) v w) = _
    rw [Tensor0SSpace.add_apply, transposeTwo_apply, lieDerivMetric_eq_symm_metricNabla]
  exact ⟨U, H, hzero, hU, hH, C.rotation_lift_strain_bounded h A hA U hU H hH⟩

end BryantBlueprint.NormalEndChart
