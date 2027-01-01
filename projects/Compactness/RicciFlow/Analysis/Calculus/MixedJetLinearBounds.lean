/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetCommutation
import RicciFlow.Analysis.Calculus.CoordinateJetDerivativeNorm

/-! # Linear projection and directional bounds for actual mixed jets

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `iteratedDerivWithin_directional_comm` from private
`deriv_scalar_mixed_jets` in `Analysis/Calculus/TimeJet/MixedJets.lean`. Changes: the scalar spatial
variable is generalised to a direction `v` in `E`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A fixed continuous linear projection acts on actual mixed jets with
its operator norm. The original closed time set is preserved. -/
theorem norm_mixed_jet_clm_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (L : F →L[ℝ] H) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => L (f s y)) J t) x‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ := by
  have he : (fun y => iteratedDerivWithin k (fun s => L (f s y)) J t) =ᶠ[𝓝 x]
      (fun y => L (iteratedDerivWithin k (fun s => f s y) J t)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hc : ContDiffOn ℝ ∞ (fun s => f s y) J :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hy⟩)
    exact iteratedDerivWithin_clm_comp L ((hc t ht).of_le (by simp)) hJ ht
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  have hc : ContDiffOn ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) U :=
    (time_iteratedDerivWithin_contDiffOn hJ hU hf k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  exact L.norm_iteratedFDeriv_comp_left (hc.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- Every actual time derivative commutes with a fixed spatial direction,
including at the original time endpoints. -/
theorem iteratedDerivWithin_directional_comm
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (v : E) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k : ℕ) :
    iteratedDerivWithin k (fun s => fderiv ℝ (f s) x v) J t =
      fderiv ℝ (fun y => iteratedDerivWithin k (fun s => f s y) J t) x v := by
  have hc : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (f s) x) J :=
    (spatialFDeriv_contDiffOn hJ hU hf).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
  have he : iteratedDerivWithin k (fun s => fderiv ℝ (f s) x v) J t =
      (iteratedDerivWithin k (fun s => fderiv ℝ (f s) x) J t) v := by
    exact iteratedDerivWithin_clm_comp (n := k) (ContinuousLinearMap.apply ℝ F v)
      ((hc t ht).of_le (by simp)) hJ ht
  exact he.trans (congrArg (fun L : E →L[ℝ] F => L v)
    (fderiv_iteratedDerivWithin_time_comm hJ hacc hU k ht hx hf).symm)

/-- A fixed spatial direction costs one spatial order in every actual
mixed-jet norm; no higher time bound is inserted. -/
theorem norm_mixed_jet_directional_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (v : E) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => fderiv ℝ (f s) y v) J t) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (m + 1)
        (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ := by
  have he : (fun y => iteratedDerivWithin k (fun s => fderiv ℝ (f s) y v) J t) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => iteratedDerivWithin k (fun s => f s z) J t) y v) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact iteratedDerivWithin_directional_comm hJ hacc hU hf v ht hy k
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  have hc : ContDiffOn ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) U :=
    (time_iteratedDerivWithin_contDiffOn hJ hU hf k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  exact norm_iteratedFDeriv_directional_le m
    ((hc.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) v

/-- The actual mixed norm of the spatial differential combines the spatial
orders exactly, with no change of time order or domain. -/
theorem norm_mixed_jet_fderiv
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => fderiv ℝ (f s) y) J t) x‖ =
      ‖iteratedFDeriv ℝ (m + 1)
        (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ := by
  have he : (fun y => iteratedDerivWithin k (fun s => fderiv ℝ (f s) y) J t) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => iteratedDerivWithin k (fun s => f s z) J t) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (fderiv_iteratedDerivWithin_time_comm hJ hacc hU k ht hy hf).symm
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds, norm_iteratedFDeriv_fderiv]

end RicciFlow.Analysis.Calculus
