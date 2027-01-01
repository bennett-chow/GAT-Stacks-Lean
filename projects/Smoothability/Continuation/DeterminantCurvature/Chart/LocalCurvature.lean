import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def connectionFormCovDeriv (A : V → V →L[ℝ] E →L[ℝ] E)
    (s : V → E) (X : V) (x : V) : E :=
  fderiv ℝ s x X + A x X (s x)

def connectionFormCurvature (A : V → V →L[ℝ] E →L[ℝ] E)
    (x : V) (X Y : V) (u : E) : E :=
  fderiv ℝ A x X Y u - fderiv ℝ A x Y X u +
    A x X (A x Y u) - A x Y (A x X u)

private theorem fderiv_apply_const {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : V → F →L[ℝ] G} {x : V} (hL : DifferentiableAt ℝ L x)
    (u : F) (X : V) :
    fderiv ℝ (fun y => L y u) x X = fderiv ℝ L x X u := by
  have h := (hL.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  rw [h]
  simp

private theorem connectionFormCovDeriv_iterated
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormCovDeriv A (connectionFormCovDeriv A s Y) X x =
      fderiv ℝ (fderiv ℝ s) x X Y +
        fderiv ℝ A x X Y (s x) + A x Y (fderiv ℝ s x X) +
        A x X (fderiv ℝ s x Y + A x Y (s x)) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hAs : DifferentiableAt ℝ (fun y => A y Y (s y)) x :=
    (hA.clm_apply (differentiableAt_const Y)).clm_apply
      (hs.differentiableAt (by norm_num))
  have hAderiv := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  unfold connectionFormCovDeriv
  rw [fderiv_fun_add (hds.clm_apply (differentiableAt_const Y)) hAs,
    add_apply, fderiv_apply_const hds Y X, hAderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel_nf

theorem connectionFormCovDeriv_commutator
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormCovDeriv A (connectionFormCovDeriv A s Y) X x -
      connectionFormCovDeriv A (connectionFormCovDeriv A s X) Y x =
        connectionFormCurvature A x X Y (s x) := by
  rw [connectionFormCovDeriv_iterated hA hs X Y,
    connectionFormCovDeriv_iterated hA hs Y X,
    (hs.isSymmSndFDerivAt (by norm_num)).eq X Y]
  simp only [connectionFormCurvature, map_add]
  abel_nf

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def pullbackConnectionForm (C : E → E →L[ℝ] W →L[ℝ] W) (F : V → E)
    (x : V) : V →L[ℝ] W →L[ℝ] W :=
  (C (F x)).comp (fderiv ℝ F x)

private theorem fderiv_pullbackConnectionForm
    {C : E → E →L[ℝ] W →L[ℝ] W} {F : V → E} {x : V}
    (hC : DifferentiableAt ℝ C (F x)) (hF : ContDiffAt ℝ 2 F x)
    (X Y : V) (u : W) :
    fderiv ℝ (pullbackConnectionForm C F) x X Y u =
      fderiv ℝ C (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) u +
        C (F x) (fderiv ℝ (fderiv ℝ F) x X Y) u := by
  have hF' := hF.differentiableAt (by norm_num)
  have hdF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := (hC.hasFDerivAt.comp x hF'.hasFDerivAt).clm_comp hdF.hasFDerivAt
  simp only [Function.comp_apply] at hc
  rw [show pullbackConnectionForm C F =
    (fun y => (C (F y)).comp (fderiv ℝ F y)) from rfl, hc.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  abel_nf

theorem connectionFormCurvature_pullback
    {C : E → E →L[ℝ] W →L[ℝ] W} {F : V → E} {x : V}
    (hC : DifferentiableAt ℝ C (F x)) (hF : ContDiffAt ℝ 2 F x)
    (X Y : V) (u : W) :
    connectionFormCurvature (pullbackConnectionForm C F) x X Y u =
      connectionFormCurvature C (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) u := by
  rw [connectionFormCurvature,
    fderiv_pullbackConnectionForm hC hF X Y u,
    fderiv_pullbackConnectionForm hC hF Y X u,
    (hF.isSymmSndFDerivAt (by norm_num)).eq X Y]
  simp only [pullbackConnectionForm, ContinuousLinearMap.comp_apply, connectionFormCurvature]
  abel_nf

end DifferentialGeometry.Geometry.Connection

end
