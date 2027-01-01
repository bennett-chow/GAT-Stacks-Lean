/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.Pointwise
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! Naturality under open inclusion of the Chern vector characterization,
its divergence and the four-dimensional Euler density. -/
noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Geometry.Connection Geometry.Curvature Geometry.Operator
  Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
private theorem cov_restrict (g : SmoothRiemannianMetric I M) (U : Opens M) (X : Sec) (x : U) :
    (LeviCivita (g.restrictOpen U)) (restrictOpenTangentSection U X) x =
      (LeviCivita g) X (x : M) := by
  ext w
  exact metricCov_restrictOpen_globalSection g U X x w

/-- The pointwise angular vector condition is unchanged under an open restriction. -/
theorem isAngularVectorAt_restrictOpen_iff (g : SmoothRiemannianMetric I M) (U : Opens M)
    (N : Sec) (x : U) (z : TangentSpace I x) :
    IsAngularVectorAt (g.restrictOpen U) (restrictOpenTangentSection U N) x z ↔
      IsAngularVectorAt g N (x : M) z := by
  have hR (a c w : TangentSpace I x) : riemannOp (LeviCivita (g.restrictOpen U)) x a c w =
      riemannOp (LeviCivita g) (x : M) a c w := by
    simpa only [mfderiv_subtype_val_apply] using! riemannOp_restrictOpen g U x a c w
  unfold IsAngularVectorAt
  simp only [restrictOpenTangentSection_apply,cov_restrict,hR]
  rfl

/-- Trace of the covariant derivative commutes with restricting a smooth field. -/
theorem divergence_restrictOpen (g : SmoothRiemannianMetric I M) (U : Opens M)
    (X : Sec) (x : U) :
    divergenceG (g.restrictOpen U) (restrictOpenTangentSection U X) x =
      divergenceG g X (x : M) := by
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint _ _
    (by simp [I.interior_eq_univ]),divergence_g_eq_leviCivita_divergence_of_isInteriorPoint _ _
    (by simp [I.interior_eq_univ])]
  change LinearMap.trace ℝ (TangentSpace I x)
    ((LeviCivita (g.restrictOpen U)) (restrictOpenTangentSection U X) x).toLinearMap =
    LinearMap.trace ℝ (TangentSpace I (x : M)) ((LeviCivita g) X (x : M)).toLinearMap
  rw [cov_restrict]
  rfl

/-- The scalar Euler curvature density of an open submanifold is the original density. -/
theorem eulerCurvatureDensity_restrictOpen (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (U : Opens M) (x : U) :
    eulerCurvatureDensity (g.restrictOpen U) x = eulerCurvatureDensity g (x : M) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let b := (smoothOrthoFrameBasis g (x : M)).reindex (finCongr hdim)
  have ho (i j : Fin 4) : g.inner (x : M) (b i) (b j) = if i = j then 1 else 0 := by
    simp only [b,Module.Basis.reindex_apply,smoothOrthoFrameBasis_apply,
      smoothOrthoFrame_orthonormal_at_center,Equiv.apply_eq_iff_eq]
  rw [← normalized_frameCurvature_pfaffian hdim _ x b ho,
    ← normalized_frameCurvature_pfaffian hdim _ (x : M) b ho]
  have h : frameCurvature (g.restrictOpen U) (x := x) b = frameCurvature g (x := (x : M)) b := by
    funext i j k l
    have hr := metricRm04StandardAt_restrictOpen g U x (b i) (b j) (b k) (b l)
    erw [mfderiv_subtype_val (I := I) U x] at hr
    exact hr
  exact congrArg (fun A => curvaturePfaffianOnFrame A / (2 * Real.pi)^2) h

end DifferentialGeometry.FourManifold.Chern
