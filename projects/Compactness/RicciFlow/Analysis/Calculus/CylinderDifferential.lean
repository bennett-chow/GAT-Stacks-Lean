/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetLipschitz

/-! # The full cylinder differential from actual time and spatial partials

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `fderivWithin_cylinder_eq_partials` from
`fderivWithin_prod_eq_partials` in `Analysis/Calculus/TimeJet/MixedJets.lean`. Changes: the domain
`ℝ × ℝ` is generalised to `ℝ × E`.
-/
set_option autoImplicit false
noncomputable section
open Set
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a unique-differentiability time set times an open spatial set, the actual
within differential is the sum of its time and spatial partial differentials. -/
theorem fderivWithin_cylinder_eq_partials
    {H : ℝ × E → F} {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    (hH : DifferentiableOn ℝ H (J ×ˢ U)) {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    fderivWithin ℝ H (J ×ˢ U) p =
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (derivWithin (fun t => H (t, p.2)) J p.1) +
      (fderiv ℝ (fun x => H (p.1, x)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
  let L := fderivWithin ℝ H (J ×ˢ U) p
  have ht : derivWithin (fun t => H (t, p.2)) J p.1 = L (1, 0) := by
    have hh : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1, 0) : ℝ × E) J p.1 :=
      (hasDerivWithinAt_id p.1 J).prodMk (hasDerivWithinAt_const p.1 J p.2)
    exact ((hH p hp).hasFDerivWithinAt.comp_hasDerivWithinAt (t := J ×ˢ U) p.1 hh
      (fun t ht => ⟨ht, hp.2⟩)).derivWithin (hJ p.1 hp.1)
  have hx : fderiv ℝ (fun x => H (p.1, x)) p.2 =
      L.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (((hH p hp).hasFDerivWithinAt.comp (s := U) (t := J ×ˢ U) p.2 hh.hasFDerivWithinAt
      (fun x hx => ⟨hp.1, hx⟩)).hasFDerivAt (hU.mem_nhds hp.2)).fderiv
  apply ContinuousLinearMap.ext
  intro z
  change L z = z.1 • derivWithin (fun t => H (t, p.2)) J p.1 +
    fderiv ℝ (fun x => H (p.1, x)) p.2 z.2
  rw [ht, hx]
  change L z = z.1 • L (1, 0) + L (0, z.2)
  have hz : z = z.1 • ((1, 0) : ℝ × E) + (0, z.2) := by ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul]

/-- The full differential of an actual mixed jet is assembled from its next
time jet and the canonical curry of its next spatial jet. -/
theorem fderivWithin_mixed_jet
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k m : ℕ) {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    fderivWithin ℝ (fun q : ℝ × E => iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => f s y) J q.1) q.2) (J ×ˢ U) p =
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight
        (iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin (k + 1) (fun s => f s y) J p.1) p.2) +
      ((iteratedFDeriv ℝ (m + 1)
          (fun y => iteratedDerivWithin k (fun s => f s y) J p.1) p.2).curryLeft).comp
        (ContinuousLinearMap.snd ℝ ℝ E) := by
  have hc := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
    (G := fun t y => iteratedDerivWithin k (fun s => f s y) J t) hU
    (DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn hJ hU hf k) m
  rw [fderivWithin_cylinder_eq_partials hJ hU (hc.differentiableOn (by simp)) hp]
  rw [derivWithin_mixed_jet hJ hacc hU hf k m hp.1 hp.2]
  rfl

end RicciFlow.Analysis.Calculus
