/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.UniformLimitBounds
import RicciFlow.Analysis.Calculus.MixedJetCommutation

/-! # Finite mixed-jet rectangles bounded by smooth coefficient convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Analysis
variable {E F β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite β]

/-- Uniform convergence of actual mixed jets to those of a smooth limit gives
one eventual bound for any finite derivative rectangle and finite family. -/
theorem exists_eventual_mixed_jet_rectangle_bound
    {J : Set ℝ} {U V : Set E} (hJ : UniqueDiffOn ℝ J)
    (hcJ : IsCompact J) (hU : IsOpen U) (hcV : IsCompact V) (hVU : V ⊆ U)
    (f : β → ℕ → ℝ → E → F) (g : β → ℝ → E → F)
    (hg : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (g j)) (J ×ˢ U))
    (hlim : ∀ j q s, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => f j n t y) J p.1) p.2)
      (fun p => iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t => g j t y) J p.1) p.2)
      atTop (J ×ˢ V)) (k m : ℕ) :
    ∃ K : ℝ≥0, ∀ᶠ n in atTop, ∀ j q, q ≤ k → ∀ s, s ≤ m →
      ∀ t ∈ J, ∀ x ∈ V, ‖iteratedFDeriv ℝ s
        (fun y => iteratedDerivWithin q (fun t' => f j n t' y) J t) x‖ ≤ K := by
  let := Fintype.ofFinite β
  let α := Fin (k + 1) × Fin (m + 1) × β
  let fields : ∀ p : α, ℕ → ℝ × E → (E [×p.2.1.val]→L[ℝ] F) :=
    fun p n z => iteratedFDeriv ℝ p.2.1.val
      (fun y => iteratedDerivWithin p.1.val (fun t => f p.2.2 n t y) J z.1) z.2
  have hb (p : α) : ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∀ z ∈ J ×ˢ V, ‖fields p n z‖ ≤ C := by
    apply exists_eventual_bound_of_uniform_limit (hcJ.prod hcV)
      (g := fun z => iteratedFDeriv ℝ p.2.1.val
        (fun y => iteratedDerivWithin p.1.val (fun t => g p.2.2 t y) J z.1) z.2)
    · exact (spatial_iteratedFDeriv_contDiffOn
        (G := fun t y => iteratedDerivWithin p.1.val (fun s => g p.2.2 s y) J t)
        hU (time_iteratedDerivWithin_contDiffOn hJ hU (hg p.2.2) p.1.val)
        p.2.1.val).continuousOn.mono (prod_mono Subset.rfl hVU)
    · exact hlim p.2.2 p.1.val p.2.1.val
  obtain ⟨K, hK⟩ := exists_common_eventual_bound fields (J ×ˢ V) atTop hb
  refine ⟨K, hK.mono ?_⟩
  intro n hn j q hq s hs t ht x hx
  exact hn (⟨q, Nat.lt_succ_of_le hq⟩, ⟨s, Nat.lt_succ_of_le hs⟩, j)
    (t, x) ⟨ht, hx⟩

end RicciFlow.Analysis.Calculus.Compactness
