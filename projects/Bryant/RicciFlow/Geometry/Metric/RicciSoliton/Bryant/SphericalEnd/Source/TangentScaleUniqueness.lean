/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence

/-! # Uniqueness along one fixed sequence of ancient blowdown scales

Bamler II's uniqueness of an F-limit gives one almost-everywhere measured
flow isometry between the two actual limits of the same pointed pasts.
-/
noncomputable section
open Set Bamler Bamler.MetricFlowPair
open scoped NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {x : F.Slice t}
  {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]

/-- Two tangent flows along exactly the same scales at an ancient pole are
isometric as metric flow pairs off a null set of times. -/
theorem IsTangentFlowAlong.nonempty_aeIsometry_same_scales (h : F.IsTangentFlowAlong t x Q scale)
    (h' : F.IsTangentFlowAlong t x V scale) (hI : Iic (t : ℝ) ⊆ I) : Nonempty (Q.AEIsometry V) := by
  obtain ⟨C, _, _, _, hC⟩ := h.exists_convergesWithinOnCompacts_of_Iic_subset hI
  obtain ⟨C', _, _, _, hC'⟩ := h'.exists_convergesWithinOnCompacts_of_Iic_subset hI
  let P := tangentFamily F t x Q scale
  have hfam : withLimit P V = tangentFamily F t x V scale := by funext o; cases o <;> rfl
  have hex : ∃ D : Correspondence.{u,u} (fun o => (withLimit P V o).flow) (Iic 0),
      ConvergesWithinOnCompacts (withLimit P V) D ∅ := by
    rw [hfam]
    exact ⟨C', hC'⟩
  obtain ⟨D,hD⟩ := hex
  have hstep := ConvergesWithinOnCompacts.isAEIsometricOn_withLimit
    (P := P) (Q := V) ordConnected_Iic hC hD
  obtain ⟨e, _⟩ := hstep
  exact ⟨e⟩

end Bamler.MetricFlow
