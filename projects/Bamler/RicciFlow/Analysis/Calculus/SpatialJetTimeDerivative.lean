/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Time derivatives of actual spatial jets

At finite joint regularity, the time derivative of the order-n spatial jet
is the order-n spatial jet of the actual time derivative. The proof uses
C² symmetry and induction, retaining exactly n+1 derivatives on an open
product domain. No analytic or all-order smoothness assumption is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem fderiv_right_slice {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y => f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

private theorem deriv_time {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    deriv (fun r => f (r, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  have hh := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt.deriv
  exact hh

/-- Time differentiation and the actual spatial Frechet derivative commute at C² regularity. -/
theorem hasDerivAt_fderiv_spatial {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f (t, x)) :
    HasDerivAt (fun r => fderiv ℝ (fun y => f (r, y)) x)
      (fderiv ℝ (fun y => deriv (fun r => f (r, y)) t) x) t := by
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  let A : ((ℝ × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have ht : HasDerivAt (fun r => fderiv ℝ f (r, x))
      (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0)) t := by
    have hh := (hdf.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
    exact hh
  have hd := A.hasFDerivAt.comp_hasDerivAt t ht
  have he : (fun r => fderiv ℝ (fun y => f (r, y)) x) =ᶠ[𝓝 t]
      (fun r => A (fderiv ℝ f (r, x))) := by
    have hn := (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (hf.eventually (by norm_num))
    filter_upwards [hn] with r hr
    exact fderiv_right_slice (hr.differentiableAt (by norm_num))
  have he' : (fun y => deriv (fun r => f (r, y)) t) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f (t, y) (1, 0)) := by
    have hn := (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (hf.eventually (by norm_num))
    filter_upwards [hn] with y hy
    exact deriv_time (hy.differentiableAt (by norm_num))
  have hx : HasFDerivAt (fun y => fderiv ℝ f (t, y))
      ((fderiv ℝ (fderiv ℝ f) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hdf.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hh := ((ContinuousLinearMap.apply ℝ F (1, (0 : E))).hasFDerivAt.comp x hx).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f (t, y) (1, 0)) x = _ at hh
  have heq : A (fderiv ℝ (fderiv ℝ f) (t, x) (1, 0)) =
      fderiv ℝ (fun y => deriv (fun r => f (r, y)) t) x := by
    rw [he'.fderiv_eq, hh]
    ext v
    exact (hf.isSymmSndFDerivAt (by norm_num)) (1, 0) (0, v)
  rw [heq] at hd
  exact hd.congr_of_eventuallyEq he

/-- Every actual spatial jet through order n has the expected time derivative
from exactly n+1 joint derivatives on the original open product domain. -/
theorem hasDerivAt_iteratedFDeriv_spatial {T : Set ℝ} {U : Set E}
    (hT : IsOpen T) (hU : IsOpen U) (n : ℕ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (T ×ˢ U))
    {t : ℝ} (ht : t ∈ T) {x : E} (hx : x ∈ U) :
    HasDerivAt (fun r => iteratedFDeriv ℝ n (fun y => f (r, y)) x)
      (iteratedFDeriv ℝ n (fun y => deriv (fun r => f (r, y)) t) x) t := by
  induction n generalizing f t x with
  | zero =>
    have hs : DifferentiableAt ℝ (fun r => f (r, x)) t :=
      ((hf.contDiffAt ((hT.prod hU).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const x))
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt t hs.hasDerivAt
  | succ n ih =>
    have hG : ContDiffOn ℝ 2
        (fun p : ℝ × E => iteratedFDeriv ℝ n (fun y => f (p.1, y)) p.2) (T ×ˢ U) :=
      hf.iteratedFDeriv_snd (G := fun t x => f (t, x)) hU n (m := 2)
        (by exact_mod_cast (show 2 + n ≤ (n + 1) + 1 by omega))
    have hd := hasDerivAt_fderiv_spatial
      (hG.contDiffAt ((hT.prod hU).mem_nhds ⟨ht, hx⟩))
    have he : (fun y => deriv (fun r => iteratedFDeriv ℝ n (fun z => f (r, z)) y) t)
        =ᶠ[𝓝 x] iteratedFDeriv ℝ n (fun y => deriv (fun r => f (r, y)) t) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (ih (hf.of_le (by exact_mod_cast (show n + 1 ≤ (n + 1) + 1 by omega))) ht hy).deriv
    rw [he.fderiv_eq] at hd
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => E) F).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt t hd

end RicciFlow.Analysis.Calculus
