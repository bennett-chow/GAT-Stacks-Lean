/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Normed.Multilinear.UnitBallBound
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import DifferentialGeometry.Analysis.Calculus.TimeJet.Matching

/-! # Linear evaluation and full norms of actual mixed endpoint jets -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A fixed continuous linear map commutes with actual mixed jets on an open
spatial domain and a unique-differentiability time set, including its endpoints. -/
theorem mixed_jet_clm_comp (L : F →L[ℝ] G)
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k m : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => L (f s y)) J t) x =
      L.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) J t) x) := by
  have heq : EqOn (fun y => iteratedDerivWithin k (fun s => L (f s y)) J t)
      (fun y => L (iteratedDerivWithin k (fun s => f s y) J t)) U := by
    intro y hy
    have hs : ContDiffOn ℝ ∞ (fun s => f s y) J :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hy⟩)
    exact iteratedDerivWithin_clm_comp L ((hs t ht).of_le (by exact_mod_cast le_top)) hJ ht
  have hj := time_iteratedDerivWithin_contDiffOn hJ hU hf k
  have hs : ContDiffOn ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) U :=
    hj.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  rw [← iteratedFDerivWithin_of_isOpen m hU hx,
    iteratedFDerivWithin_congr heq hx m, iteratedFDerivWithin_of_isOpen m hU hx]
  exact L.iteratedFDeriv_comp_left (hs.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- Evaluated mixed-jet bounds recover the operator norm of the actual
multilinear-valued mixed jet. The direction bound is uniform before evaluation. -/
theorem norm_mixed_jet_le_of_evaluations
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f : ℝ → E → (P [×n]→L[ℝ] F)}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k m : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v : Fin n → P, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y v) J t) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ ≤ C := by
  apply norm_multilinear_valued_le_of_evaluations _ hC
  intro v hv
  rw [← mixed_jet_clm_comp _ hJ hU hf k m ht hx]
  exact hb v hv

end RicciFlow.Analysis.Calculus
