/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussLevel
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar

/-! # The second fundamental form of a soliton potential level

Differentiate the constant potential twice along curves in the level sphere.
This gives the scalar second fundamental form without extending tangent
vectors, or the normal, to vector fields on the ambient space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric Bundle BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem potential_level_comp (s : Ioi C.start) :
    f ∘ C.levelSphereMap s = fun _ => (s : ℝ) := by
  funext q
  exact C.potential_ray s.prop (norm_eq_of_mem_sphere q)

/-- The differential of the potential annihilates the image of the level immersion. -/
theorem levelSphereMap_df (s : Ioi C.start) (q : S) (X : TangentSpace (𝓡 3) q) :
    mvfderiv I₄ f (C.levelSphereMap s q) (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q X) = 0 := by
  have h := congrArg (fun F : S → ℝ => mvfderiv (𝓡 3) F q X) (C.potential_level_comp s)
  simpa only [mvfderiv_comp q (f.contMDiff.mdifferentiableAt (by simp))
    ((C.levelSphereMap_smooth s.prop).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    mvfderiv_const, zero_apply] using h

private theorem diagonal_shape [T2Space M] (s : Ioi C.start) (γ : ℝ → S)
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) :
    let q := γ 0
    let X := mfderiv 𝓘(ℝ) (𝓡 3) γ 0 1
    let dF := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
    mvfderiv I₄ f (C.levelSphereMap s q) (C.levelSecondFundamental s q X X) =
      - abstractHessian g f (C.levelSphereMap s q) (dF X) (dF X) := by
  dsimp only
  let η := C.levelSphereMap s ∘ γ
  have hη : ContMDiff 𝓘(ℝ) I₄ ∞ η := (C.levelSphereMap_smooth s.prop).comp hγ
  have hf := f.contMDiff.contMDiffAt (x := η 0) |>.of_le (m := 2) (by decide)
  have hσ : ContMDiffAt I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ)) 2 (T% (f : M → ℝ)) (η 0) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (η 0)).mpr hf
  have h := (CovariantDerivative.trivial I₄ M ℝ).derivAlongWithin_derivAlongWithin_section
    inferInstance (LeviCivita g) (J := univ) Filter.univ_mem
    (hη.contMDiffAt (x := 0) |>.of_le (m := 2) (by decide)) hσ
  dsimp only at h
  simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ, mfderivWithin_univ,
    CovariantDerivative.trivial_apply, CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf,
    derivAlongWithin_leviCivita_eq_covDerivAlong g _ _ Filter.univ_mem
      (hη.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint] at h
  have hconst : (f : M → ℝ) ∘ η = fun _ => (s : ℝ) := by
    funext t
    exact congrFun (C.potential_level_comp s) (γ t)
  have hz : deriv (deriv (f ∘ η)) 0 = 0 := by rw [hconst]; simp
  rw [levelSecondFundamental, secondFundamentalFormAmbientAt_diagonal_along_curve
    (C.inducedLevelMetric s) g (C.levelSphereMap_smooth s.prop) γ hγ,
    secondFundamentalFormDiagonalAlongCurve_def, map_sub, C.levelSphereMap_df, sub_zero]
  have hv : mfderiv 𝓘(ℝ) I₄ η 0 1 = mfderiv (𝓡 3) I₄ (C.levelSphereMap s) (γ 0)
      (mfderiv 𝓘(ℝ) (𝓡 3) γ 0 1) := by
    unfold η
    rw [mfderiv_comp _ ((C.levelSphereMap_smooth s.prop).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rw [← hv]
  change deriv (deriv (f ∘ η)) 0 = abstractHessian g f (η 0)
      (mfderiv 𝓘(ℝ) I₄ η 0 1) (mfderiv 𝓘(ℝ) I₄ η 0 1) +
    mvfderiv I₄ f (η 0) (covariantAcceleration g η 0) at h
  change mvfderiv I₄ f (η 0) (covariantAcceleration g η 0) = _
  rw [hz] at h
  apply eq_neg_of_add_eq_zero_left
  first | exact h.symm | exact (add_comm _ _).trans h.symm

/-- The normal component of the level second fundamental form is minus the ambient Hessian. -/
theorem levelSecondFundamental_df [T2Space M] (s : Ioi C.start) (q : S)
    (X Y : TangentSpace (𝓡 3) q) :
    let dF := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
    mvfderiv I₄ f (C.levelSphereMap s q) (C.levelSecondFundamental s q X Y) =
      - abstractHessian g f (C.levelSphereMap s q) (dF X) (dF Y) := by
  have diag (U : TangentSpace (𝓡 3) q) : mvfderiv I₄ f (C.levelSphereMap s q)
      (C.levelSecondFundamental s q U U) = -abstractHessian g f (C.levelSphereMap s q)
      (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q U) (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q U) := by
    obtain ⟨γ,hγ,_,hv⟩ := exists_contMDiff_curve_with_velocity_range_subset
      (I := 𝓡 3) BoundarylessManifold.isInteriorPoint U (Filter.univ_mem : univ ∈ 𝓝 q)
    let Q (a : TangentBundle (𝓡 3) S) := mvfderiv I₄ f (C.levelSphereMap s a.1)
      (C.levelSecondFundamental s a.1 a.2 a.2) = - abstractHessian g f (C.levelSphereMap s a.1)
      (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) a.1 a.2)
      (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) a.1 a.2)
    change Q ⟨q, U⟩
    exact Eq.mp (congrArg Q hv) (C.diagonal_shape s γ hγ)
  have hx := diag X
  have hy := diag Y
  have hxy := diag (X + Y)
  dsimp only [levelSecondFundamental] at hx hy hxy ⊢
  have hs := secondFundamentalFormAmbientAt_symmetric (C.inducedLevelMetric s) g
    ((C.levelSphereMap_smooth s.prop).contMDiffAt (x := q) |>.of_le (m := 2) (by decide)) Y X
  have hh := abstractHessian_symm g
    (f.contMDiff.contMDiffAt (x := C.levelSphereMap s q) |>.of_le (m := 2) (by decide))
    (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q Y) (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q X)
  simp only [map_add, add_apply, hs, hh] at hxy
  linarith only [hx, hy, hxy]

/-- At a regular level the differential of the immersion maps onto the full tangent
hyperplane of the potential. The proof uses the dimensions three and four. -/
theorem levelSphereMap_range_eq_ker (s : Ioi C.start) (q : S)
    (hG : 0 < g.inner (C.levelSphereMap s q) (gradFun g f (C.levelSphereMap s q))
      (gradFun g f (C.levelSphereMap s q))) :
    (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q).range =
      (mvfderiv I₄ f (C.levelSphereMap s q)).ker := by
  let p := C.levelSphereMap s q
  let D := (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q).toLinearMap
  let A := (mvfderiv I₄ f p).toLinearMap
  have hD : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv₀
    have h := (C.inducedLevelMetric s).pos q v hv₀
    rw [C.inducedLevelMetric_inner] at h
    change D v = 0 at hv
    simp only [show mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q v = 0 from hv, map_zero,
      lt_self_iff_false] at h
  have hA : A ≠ 0 := by
    intro h
    have h₀ : A (gradFun g f p) = 0 := by rw [h]; rfl
    exact hG.ne' ((inner_gradFun g f p _).trans h₀)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u,rfl⟩
    exact C.levelSphereMap_df s q u
  · change Module.finrank ℝ D.range = Module.finrank ℝ A.ker
    rw [LinearMap.finrank_range_of_inj hD]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    have h₃ : Module.finrank ℝ (TangentSpace (𝓡 3) q) = 3 := finrank_euclideanSpace_fin
    have h₄ : Module.finrank ℝ (TangentSpace I₄ p) = 4 := finrank_euclideanSpace_fin
    omega

/-- The full vector-valued second fundamental form of a regular level is the
gradient normal multiplied by minus the tangential Hessian over the squared speed. -/
theorem levelSecondFundamental_eq [T2Space M] (s : Ioi C.start) (q : S)
    (X Y : TangentSpace (𝓡 3) q)
    (hG : 0 < g.inner (C.levelSphereMap s q) (gradFun g f (C.levelSphereMap s q))
      (gradFun g f (C.levelSphereMap s q))) :
    let p := C.levelSphereMap s q
    let dF := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
    let G := gradFun g f p
    C.levelSecondFundamental s q X Y =
      (-(abstractHessian g f p (dF X) (dF Y)) / g.inner p G G) • G := by
  let p := C.levelSphereMap s q
  let D := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
  let G := gradFun g f p
  let B := C.levelSecondFundamental s q X Y
  let c := -abstractHessian g f p (D X) (D Y) / g.inner p G G
  change B = c • G
  have hdf : mvfderiv I₄ f p G = g.inner p G G := (inner_gradFun g f p G).symm
  have hB : mvfderiv I₄ f p B = -abstractHessian g f p (D X) (D Y) :=
    C.levelSecondFundamental_df s q X Y
  have hk : B - c • G ∈ (mvfderiv I₄ f p).ker := by
    change mvfderiv I₄ f p (B - c • G) = 0
    rw [map_sub, map_smul, hB, hdf, smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (show g.inner p G G ≠ 0 from hG.ne'), sub_self]
  rw [← C.levelSphereMap_range_eq_ker s q hG] at hk
  obtain ⟨U,hU⟩ := hk
  have hor : g.inner p B (D U) = 0 :=
    secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
      (C.levelSphereMap_smooth s.prop) (fun a u v => (C.inducedLevelMetric_inner s a u v).symm)
      q X Y U
  have htan : g.inner p G (D U) = 0 := (inner_gradFun g f p _).trans (C.levelSphereMap_df s q U)
  have hz : g.inner p (B - c • G) (B - c • G) = 0 := by
    change D U = B - c • G at hU
    nth_rw 2 [← hU]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hor, htan, mul_zero, sub_zero]
  by_contra hn
  exact (g.pos p _ (sub_ne_zero.mpr hn)).ne' hz

end BryantBlueprint.NormalEndChart
