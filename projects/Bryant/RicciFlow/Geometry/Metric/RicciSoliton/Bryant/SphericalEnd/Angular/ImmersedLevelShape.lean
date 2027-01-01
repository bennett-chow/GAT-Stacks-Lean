/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussLevel
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar

/-! # Second fundamental form of an immersed regular potential level -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [TopologicalSpace L] [ChartedSpace (Euc 3) L] [IsManifold I₃ ∞ L]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {h : SmoothRiemannianMetric I₃ L} {F : L → M}

/-- A smooth three-dimensional isometric immersion lying in one potential level. -/
structure IsPotentialLevelImmersion (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (h : SmoothRiemannianMetric I₃ L) (F : L → M) : Prop where
  smooth : ContMDiff I₃ I₄ ∞ F
  inner (q : L) (X Y : TangentSpace I₃ q) :
    h.inner q X Y = g.inner (F q) (mfderiv I₃ I₄ F q X) (mfderiv I₃ I₄ F q Y)
  constant : ∃ c : ℝ, (f : M → ℝ) ∘ F = fun _ => c

namespace IsPotentialLevelImmersion
variable (H : IsPotentialLevelImmersion g f h F)
include H
/-- The differential of the potential annihilates the image of the level immersion. -/
theorem df (q : L) (X : TangentSpace I₃ q) :
    mvfderiv I₄ f (F q) (mfderiv I₃ I₄ F q X) = 0 := by
  obtain ⟨c, hc⟩ := H.constant
  have h := congrArg (fun a : L → ℝ => mvfderiv I₃ a q X) hc
  simpa only [mvfderiv_comp q (f.contMDiff.mdifferentiableAt (by simp))
    (H.smooth.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    mvfderiv_const, zero_apply] using h

private theorem diagonal_shape [T2Space M] [T2Space L] (γ : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ) I₃ ∞ γ) :
    let q := γ 0
    let X := mfderiv 𝓘(ℝ) I₃ γ 0 1
    let dF := mfderiv I₃ I₄ F q
    mvfderiv I₄ f (F q) (secondFundamentalFormAmbientAt h g F q X X) =
      - abstractHessian g f (F q) (dF X) (dF X) := by
  dsimp only
  let η := F ∘ γ
  have hη : ContMDiff 𝓘(ℝ) I₄ ∞ η := H.smooth.comp hγ
  have hf := f.contMDiff.contMDiffAt (x := η 0) |>.of_le (m := 2) (by decide)
  have hσ : ContMDiffAt I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ)) 2 (T% (f : M → ℝ)) (η 0) :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) (η 0)).mpr hf
  have hh := (CovariantDerivative.trivial I₄ M ℝ).derivAlongWithin_derivAlongWithin_section
    inferInstance (LeviCivita g) (J := univ) Filter.univ_mem
    (hη.contMDiffAt (x := 0) |>.of_le (m := 2) (by decide)) hσ
  dsimp only at hh
  simp only [CovariantDerivative.derivAlongWithin_trivial, derivWithin_univ, mfderivWithin_univ,
    CovariantDerivative.trivial_apply, CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf,
    derivAlongWithin_leviCivita_eq_covDerivAlong g _ _ Filter.univ_mem
      (hη.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint] at hh
  obtain ⟨c, hc⟩ := H.constant
  have hconst : (f : M → ℝ) ∘ η = fun _ => c := by
    funext t
    exact congrFun hc (γ t)
  have hz : deriv (deriv (f ∘ η)) 0 = 0 := by rw [hconst]; simp
  rw [secondFundamentalFormAmbientAt_diagonal_along_curve
    h g H.smooth γ hγ,
    secondFundamentalFormDiagonalAlongCurve_def, map_sub, H.df, sub_zero]
  have hv : mfderiv 𝓘(ℝ) I₄ η 0 1 = mfderiv I₃ I₄ F (γ 0)
      (mfderiv 𝓘(ℝ) I₃ γ 0 1) := by
    unfold η
    rw [mfderiv_comp _ (H.smooth.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rw [← hv]
  change deriv (deriv (f ∘ η)) 0 = abstractHessian g f (η 0)
      (mfderiv 𝓘(ℝ) I₄ η 0 1) (mfderiv 𝓘(ℝ) I₄ η 0 1) +
    mvfderiv I₄ f (η 0) (covariantAcceleration g η 0) at hh
  change mvfderiv I₄ f (η 0) (covariantAcceleration g η 0) = _
  rw [hz] at hh
  apply eq_neg_of_add_eq_zero_left
  first | exact hh.symm | exact (add_comm _ _).trans hh.symm

/-- The normal component of the level second fundamental form is minus the ambient Hessian. -/
theorem normal_derivative [T2Space M] [T2Space L] (q : L)
    (X Y : TangentSpace I₃ q) :
    let dF := mfderiv I₃ I₄ F q
    mvfderiv I₄ f (F q) (secondFundamentalFormAmbientAt h g F q X Y) =
      - abstractHessian g f (F q) (dF X) (dF Y) := by
  have diag (U : TangentSpace I₃ q) : mvfderiv I₄ f (F q)
      (secondFundamentalFormAmbientAt h g F q U U) = -abstractHessian g f (F q)
      (mfderiv I₃ I₄ F q U) (mfderiv I₃ I₄ F q U) := by
    obtain ⟨γ,hγ,_,hv⟩ := exists_contMDiff_curve_with_velocity_range_subset
      (I := I₃) BoundarylessManifold.isInteriorPoint U (Filter.univ_mem : univ ∈ 𝓝 q)
    let Q (a : TangentBundle I₃ L) := mvfderiv I₄ f (F a.1)
      (secondFundamentalFormAmbientAt h g F a.1 a.2 a.2) = - abstractHessian g f (F a.1)
      (mfderiv I₃ I₄ F a.1 a.2)
      (mfderiv I₃ I₄ F a.1 a.2)
    change Q ⟨q, U⟩
    exact Eq.mp (congrArg Q hv) (H.diagonal_shape γ hγ)
  have hx := diag X
  have hy := diag Y
  have hxy := diag (X + Y)
  have hs := secondFundamentalFormAmbientAt_symmetric h g
    (H.smooth.contMDiffAt (x := q) |>.of_le (m := 2) (by decide)) Y X
  have hh := abstractHessian_symm g
    (f.contMDiff.contMDiffAt (x := F q) |>.of_le (m := 2) (by decide))
    (mfderiv I₃ I₄ F q Y) (mfderiv I₃ I₄ F q X)
  simp only [map_add, add_apply, hs, hh] at hxy
  linarith only [hx, hy, hxy]

/-- At a regular level the differential of the immersion maps onto the full tangent
hyperplane of the potential. The proof uses the dimensions three and four. -/
theorem range_eq_ker (q : L)
    (hG : 0 < g.inner (F q) (gradFun g f (F q))
      (gradFun g f (F q))) :
    (mfderiv I₃ I₄ F q).range =
      (mvfderiv I₄ f (F q)).ker := by
  let p := F q
  let D := (mfderiv I₃ I₄ F q).toLinearMap
  let A := (mvfderiv I₄ f p).toLinearMap
  have hD : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv₀
    have h := h.pos q v hv₀
    rw [H.inner] at h
    change D v = 0 at hv
    simp only [show mfderiv I₃ I₄ F q v = 0 from hv, map_zero,
      lt_self_iff_false] at h
  have hA : A ≠ 0 := by
    intro h
    have h₀ : A (gradFun g f p) = 0 := by rw [h]; rfl
    exact hG.ne' ((inner_gradFun g f p _).trans h₀)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u,rfl⟩
    exact H.df q u
  · change Module.finrank ℝ D.range = Module.finrank ℝ A.ker
    rw [LinearMap.finrank_range_of_inj hD]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    have h₃ : Module.finrank ℝ (TangentSpace I₃ q) = 3 := finrank_euclideanSpace_fin
    have h₄ : Module.finrank ℝ (TangentSpace I₄ p) = 4 := finrank_euclideanSpace_fin
    omega

/-- The full vector-valued second fundamental form of a regular level is the
gradient normal multiplied by minus the tangential Hessian over the squared speed. -/
theorem secondFundamental_eq [T2Space M] [T2Space L] (q : L)
    (X Y : TangentSpace I₃ q)
    (hG : 0 < g.inner (F q) (gradFun g f (F q))
      (gradFun g f (F q))) :
    let p := F q
    let dF := mfderiv I₃ I₄ F q
    let G := gradFun g f p
    secondFundamentalFormAmbientAt h g F q X Y =
      (-(abstractHessian g f p (dF X) (dF Y)) / g.inner p G G) • G := by
  let p := F q
  let D := mfderiv I₃ I₄ F q
  let G := gradFun g f p
  let B := secondFundamentalFormAmbientAt h g F q X Y
  let c := -abstractHessian g f p (D X) (D Y) / g.inner p G G
  change B = c • G
  have hdf : mvfderiv I₄ f p G = g.inner p G G := (inner_gradFun g f p G).symm
  have hB : mvfderiv I₄ f p B = -abstractHessian g f p (D X) (D Y) :=
    H.normal_derivative q X Y
  have hk : B - c • G ∈ (mvfderiv I₄ f p).ker := by
    change mvfderiv I₄ f p (B - c • G) = 0
    rw [map_sub, map_smul, hB, hdf, smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ (show g.inner p G G ≠ 0 from hG.ne'), sub_self]
  rw [← H.range_eq_ker q hG] at hk
  obtain ⟨U,hU⟩ := hk
  have hor : g.inner p B (D U) = 0 :=
    secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
      H.smooth (fun a u v => (H.inner a u v).symm)
      q X Y U
  have htan : g.inner p G (D U) = 0 := (inner_gradFun g f p _).trans (H.df q U)
  have hz : g.inner p (B - c • G) (B - c • G) = 0 := by
    change D U = B - c • G at hU
    nth_rw 2 [← hU]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hor, htan, mul_zero, sub_zero]
  by_contra hn
  exact (g.pos p _ (sub_ne_zero.mpr hn)).ne' hz

end IsPotentialLevelImmersion
end BryantBlueprint.SphericalEnd
