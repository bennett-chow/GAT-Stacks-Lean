/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter

/-!
# Actual spatial jets and the ordinary time derivative

On an open time-space product, joint smoothness makes the ordinary time
derivative commute with every actual spatial Fréchet derivative. The conclusion
concerns the complete multilinear tensor, before any chart-core restriction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem fderiv_deriv_time_comm_on {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hJ : IsOpen J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) :
    fderiv ℝ (fun y => deriv (fun s => G s y) t) x =
      deriv (fun s => fderiv ℝ (G s) x) t := by
  have hacc : J ⊆ closure (interior J) := by
    rw [hJ.interior_eq]
    exact subset_closure
  simpa only [derivWithin_of_mem_nhds (hJ.mem_nhds ht)] using
    fderiv_derivWithin_time_comm hJ.uniqueDiffOn hacc hV ht hx hG

/-- Ordinary time differentiation commutes with every actual spatial jet on an
open product, as an identity of continuous multilinear tensors. -/
theorem iteratedFDeriv_deriv_time_comm_on {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hJ : IsOpen J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (q : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) :
    iteratedFDeriv ℝ q (fun y => deriv (fun s => G s y) t) x =
      deriv (fun s => iteratedFDeriv ℝ q (G s) x) t := by
  induction q generalizing x with
  | zero =>
    have hd : DifferentiableAt ℝ (fun s => G s x) t :=
      (((hG (t, x) ⟨ht, hx⟩).contDiffAt ((hJ.prod hV).mem_nhds ⟨ht, hx⟩)).comp
        t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    let e := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm
  | succ q ih =>
    have hj := spatial_iteratedFDeriv_contDiffOn hV hG q
    have heq : iteratedFDeriv ℝ q (fun y => deriv (fun s => G s y) t) =ᶠ[𝓝 x]
        (fun y => deriv (fun s => iteratedFDeriv ℝ q (G s) y) t) :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => ih hy
    have hd : DifferentiableAt ℝ (fun s => fderiv ℝ (iteratedFDeriv ℝ q (G s)) x) t :=
      ((((hj.fderiv_snd (G := fun r y => iteratedFDeriv ℝ q (G r) y)
        hV (m := ∞) (by simp)) (t, x) ⟨ht, hx⟩).contDiffAt
        ((hJ.prod hV).mem_nhds ⟨ht, hx⟩)).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F).symm
        (fderiv ℝ (iteratedFDeriv ℝ q (fun y => deriv (fun s => G s y) t)) x) = _
    rw [heq.fderiv_eq, fderiv_deriv_time_comm_on
      (G := fun r y => iteratedFDeriv ℝ q (G r) y) hJ hV hj ht hx]
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (q + 1) => E) F).symm.toContinuousLinearEquiv
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm

end DifferentialGeometry.Analysis
