/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import DifferentialGeometry.Analysis.Calculus.TimeJet.Matching

/-! # Actual mixed jet commutation on the original time slab -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every finite spatial derivative commutes with every finite time
within-derivative on the same slab, including its available endpoints.
No extension outside the slab occurs in the statement. -/
theorem iteratedFDeriv_iteratedDerivWithin_comm
    {G : ℝ → E → F} {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ U))
    (m k : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => G s y) J t) x =
      iteratedDerivWithin k (fun s => iteratedFDeriv ℝ m (G s) x) J t := by
  induction m generalizing x with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ E F).symm
    let L := e.toContinuousLinearEquiv.toContinuousLinearMap
    have hc : ContDiffOn ℝ ∞ (fun s => G s x) J :=
      hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, L, e,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (iteratedDerivWithin_clm_comp (n := k) L ((hc t ht).of_le (by simp)) hJ ht).symm
  | succ m ih =>
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
    let L := e.toContinuousLinearEquiv.toContinuousLinearMap
    have hsp := spatial_iteratedFDeriv_contDiffOn hU hG m
    have he : (fun y => iteratedFDeriv ℝ m
        (fun z => iteratedDerivWithin k (fun s => G s z) J t) y) =ᶠ[𝓝 x]
        (fun y => iteratedDerivWithin k (fun s => iteratedFDeriv ℝ m (G s) y) J t) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hcomm := fderiv_iteratedDerivWithin_time_comm
      (G := fun s y => iteratedFDeriv ℝ m (G s) y) hJ hacc hU k ht hx hsp
    have hc : ContDiffOn ℝ ∞
        (fun s => fderiv ℝ (fun y => iteratedFDeriv ℝ m (G s) y) x) J :=
      (spatialFDeriv_contDiffOn (G := fun s y => iteratedFDeriv ℝ m (G s) y) hJ hU hsp).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
    rw [iteratedFDeriv_succ_eq_comp_left]
    change L (fderiv ℝ (fun y => iteratedFDeriv ℝ m
      (fun z => iteratedDerivWithin k (fun s => G s z) J t) y) x) = _
    rw [he.fderiv_eq, hcomm]
    have hL := iteratedDerivWithin_clm_comp (n := k) L
      ((hc t ht).of_le (by simp)) hJ ht
    rw [← hL]
    congr 1

end RicciFlow.Analysis.Calculus
