/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.FirstJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The second derivative of a smooth isometric parameter change is determined by the
first derivatives of its two coefficient fields. -/
noncomputable section
open Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
open HarmonicRadius
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem differentiated_metric_germ
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {B : V → V →L[ℝ] V →L[ℝ] ℝ} {F : E → V} {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B (F x))
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, A y u v = B (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    (d u v : E) :
    let L := fderiv ℝ F x
    let H := fderiv ℝ (fderiv ℝ F) x
    fderiv ℝ A x d u v =
      fderiv ℝ B (F x) (L d) (L u) (L v) + B (F x) (H d u) (L v) + B (F x) (L u) (H d v) := by
  intro L H
  let D := fderiv ℝ F
  have hd := hF.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ D x := (hF.fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero
  have hdv (t : E) := hd'.clm_apply (differentiableAt_const (x := x) t)
  have hh : (fun y => A y u v) =ᶠ[𝓝 x] fun y => (B ∘ F) y (D y u) (D y v) :=
    h.mono fun _ hi => hi u v
  have he := DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) d
  rw [fderiv_apply_fixed (hA.clm_apply (differentiableAt_const _)), fderiv_apply_fixed hA,
    fderiv_clm_apply ((hB.comp _ hd).clm_apply (hdv u)) (hdv v),
    fderiv_clm_apply (hB.comp _ hd) (hdv u), fderiv_comp _ hB hd] at he
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_apply_fixed hd'] at he
  exact he.trans (by dsimp [L,H,D,Function.comp_def]; ring)

/-- Koszul's three-term identity in arbitrary Euclidean charts on an overlap. The equality
is local at one parameter, so a chosen lift need only represent the transition near it. -/
theorem second_derivative_transition_pairing
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {B : V → V →L[ℝ] V →L[ℝ] ℝ} {F : E → V} {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B (F x)) (hs : ∀ u v, B (F x) u v = B (F x) v u)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, A y u v = B (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    (d u v : E) :
    let L := fderiv ℝ F x
    let H := fderiv ℝ (fderiv ℝ F) x
    2 * B (F x) (H d u) (L v) =
      (fderiv ℝ A x d u v + fderiv ℝ A x u d v - fderiv ℝ A x v d u) -
      (fderiv ℝ B (F x) (L d) (L u) (L v) + fderiv ℝ B (F x) (L u) (L d) (L v) -
        fderiv ℝ B (F x) (L v) (L d) (L u)) := by
  intro L H
  let t := differentiated_metric_germ hF hA hB h
  have h₁ := t d u v
  have h₂ := t u d v
  have h₃ := t v d u
  have sym (a b : E) : H a b = H b a := hF.isSymmSndFDerivAt (by simp) a b
  change fderiv ℝ A x d u v = _ + B (F x) (H d u) (L v) + B (F x) (L u) (H d v) at h₁
  change fderiv ℝ A x u d v = _ + B (F x) (H u d) (L v) + B (F x) (L d) (H u v) at h₂
  change fderiv ℝ A x v d u = _ + B (F x) (H v d) (L u) + B (F x) (L d) (H v u) at h₃
  rw [sym u d] at h₂
  rw [sym v d,sym v u,hs (H d v) (L u)] at h₃
  linarith

end DifferentialGeometry.FourManifold
