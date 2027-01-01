/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ProductDerivative
import RicciFlow.Geometry.Operator.Hessian.VectorField
import DifferentialGeometry.Geometry.Connection.Product
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

/-! # Restrictions of the product Hessian to either factor

For an arbitrary smooth function on a Riemannian product, each diagonal
Hessian block is the Hessian of the corresponding slice function. Mixed
blocks need not vanish; the function may depend jointly on both factors.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.VectorField

namespace DifferentialGeometry.Geometry.Operator
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

variable [I.Boundaryless] [J.Boundaryless]

/-- The horizontal Hessian block agrees with the Hessian on the first factor. -/
theorem hessFun_product_left
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u)
    (x : M × N) (v w : TangentSpace I x.1) :
    hessFun (g.prod h) u x (v, 0) (w, 0) =
      hessFun g (fun p => u (p, x.2)) x.1 v w := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x.1 w
  let Z : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) := 0
  let W := productVectorField Y Z
  have hWx : W x = ((w, 0) : TangentSpace (I.prod J) x) := Prod.ext hY rfl
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun p => u (p, x.2)) :=
    hu.comp (contMDiff_id.prodMk contMDiff_const)
  have hF := Realization.contMDiff_dual_apply_section (I.prod J) (M × N)
    ⟨mvfderiv (I.prod J) u, cotangentCov_mvfderiv_smooth hu⟩ W
  have hslice : (fun p : M => mvfderiv (I.prod J) u (p, x.2) (W (p, x.2))) =
      fun p : M => mvfderiv I (fun q => u (q, x.2)) p (Y p) := by
    funext p
    exact (mvfderiv_prod_mk_left (hu.mdifferentiableAt (by simp)) (Y p)).symm
  have hd := mvfderiv_prod_mk_left (x := x) (hF.mdifferentiableAt (by simp)) v
  change mvfderiv I (fun p => mvfderiv (I.prod J) u (p, x.2) (W (p, x.2))) x.1 v =
    mvfderiv (I.prod J) (fun q => mvfderiv (I.prod J) u q (W q)) x (v, 0) at hd
  rw [hslice] at hd
  have hc := leviCivita_productVectorField_apply g h Y Z x
    ((v, 0) : TangentSpace (I.prod J) x)
  rw [← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric] at hc
  have hc' : (LeviCivita (g.prod h)) W x (v, 0) =
      (((LeviCivita g) Y x.1 v, 0) : TangentSpace (I.prod J) x) := by
    exact hc.trans (Prod.ext rfl (map_zero _))
  have hp := hessFun_apply_field (g.prod h) hu W x
    ((v, 0) : TangentSpace (I.prod J) x)
  rw [hWx, hc', ← hd, ← mvfderiv_prod_mk_left (hu.mdifferentiableAt (by simp))] at hp
  have hm := hessFun_apply_field g hs Y x.1 v
  rw [hY] at hm
  exact hp.trans hm.symm

/-- The vertical Hessian block agrees with the Hessian on the second factor. -/
theorem hessFun_product_right
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u)
    (x : M × N) (v w : TangentSpace J x.2) :
    hessFun (g.prod h) u x (0, v) (0, w) =
      hessFun h (fun q => u (x.1, q)) x.2 v w := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := J) (F := F)
    (V := (TangentSpace J : N → Type _)) (n := (⊤ : ℕ∞)) x.2 w
  let Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := 0
  let W := productVectorField Z Y
  have hWx : W x = ((0, w) : TangentSpace (I.prod J) x) := Prod.ext rfl hY
  have hs : ContMDiff J 𝓘(ℝ) ∞ (fun q => u (x.1, q)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := Realization.contMDiff_dual_apply_section (I.prod J) (M × N)
    ⟨mvfderiv (I.prod J) u, cotangentCov_mvfderiv_smooth hu⟩ W
  have hslice : (fun p : N => mvfderiv (I.prod J) u (x.1, p) (W (x.1, p))) =
      fun p : N => mvfderiv J (fun q => u (x.1, q)) p (Y p) := by
    funext p
    exact (mvfderiv_prod_mk_right (hu.mdifferentiableAt (by simp)) (Y p)).symm
  have hd := mvfderiv_prod_mk_right (x := x) (hF.mdifferentiableAt (by simp)) v
  change mvfderiv J (fun p => mvfderiv (I.prod J) u (x.1, p) (W (x.1, p))) x.2 v =
    mvfderiv (I.prod J) (fun q => mvfderiv (I.prod J) u q (W q)) x (0, v) at hd
  rw [hslice] at hd
  have hc := leviCivita_productVectorField_apply g h Z Y x
    ((0, v) : TangentSpace (I.prod J) x)
  rw [← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric] at hc
  have hc' : (LeviCivita (g.prod h)) W x (0, v) =
      ((0, (LeviCivita h) Y x.2 v) : TangentSpace (I.prod J) x) := by
    exact hc.trans (Prod.ext (map_zero _) rfl)
  have hp := hessFun_apply_field (g.prod h) hu W x
    ((0, v) : TangentSpace (I.prod J) x)
  rw [hWx, hc', ← hd, ← mvfderiv_prod_mk_right (hu.mdifferentiableAt (by simp))] at hp
  have hm := hessFun_apply_field h hs Y x.2 v
  rw [hY] at hm
  exact hp.trans hm.symm

end DifferentialGeometry.Geometry.Operator
