/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CompatibleMixedJetSmoothness
import RicciFlow.Analysis.Calculus.JetReconstruction

/-! # A smooth field whose actual derivatives realize a compatible mixed-jet family -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct the smooth field determined by a continuous compatible mixed-jet
family, retaining exact identities with every actual derivative on the original
closed time slab. The zeroth jet determines the field everywhere. -/
theorem exists_smooth_field_of_compatible_mixed_jets
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (g : ℕ → ∀ m : ℕ, ℝ × E → E [×m]→L[ℝ] F)
    (hcont : ∀ k m, ContinuousOn (g k m) (Icc a b ×ˢ U))
    (htime : ∀ k m, ∀ p ∈ Icc a b ×ˢ U,
      HasDerivWithinAt (fun s => g k m (s, p.2)) (g (k + 1) m p) (Icc a b) p.1)
    (hspace : ∀ k m, ∀ p ∈ Icc a b ×ˢ U,
      HasFDerivAt (fun y => g k m (p.1, y))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (g k (m + 1) p)) p.2) :
    ∃ u : ℝ → E → F,
      (∀ t x, u t x = continuousMultilinearCurryFin0 ℝ E F (g 0 0 (t, x))) ∧
      ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U) ∧
      ∀ k m, ∀ t ∈ Icc a b, ∀ x ∈ U,
        iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin k (fun s => u s y) (Icc a b) t) x = g k m (t, x) := by
  let e := continuousMultilinearCurryFin0 ℝ E F
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let u (t : ℝ) (x : E) := e (g 0 0 (t, x))
  have hsmooth := contDiffOn_compatible_mixed_jets hab hU g hcont htime hspace
  have hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U) :=
    e.contDiff.comp_contDiffOn (hsmooth 0 0)
  have htimejet (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) :
      iteratedDerivWithin k (fun s => u s x) (Icc a b) t = e (g k 0 (t, x)) := by
    apply iteratedDerivWithin_eq_of_successor_derivatives (uniqueDiffOn_Icc hab)
      (fun j s => e (g j 0 (s, x))) _ k ht
    intro j s hs
    exact L.hasFDerivAt.comp_hasDerivWithinAt s (htime j 0 (s, x) ⟨hs, hx⟩)
  refine ⟨u, fun _ _ => rfl, hu, ?_⟩
  intro k m t ht x hx
  have heq : (fun y => iteratedDerivWithin k (fun s => u s y) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y => e (g k 0 (t, y))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact htimejet k ht hy
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  exact iteratedFDeriv_eq_of_successor_derivatives hU (fun j y => g k j (t, y))
    (fun j y hy => hspace k j (t, y) ⟨ht, hy⟩) m hx

end RicciFlow.Analysis.Calculus
