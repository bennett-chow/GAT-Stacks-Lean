/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalTrace

/-! # Absorption in a finite family of second jets -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A bound that improves the input size M to C + M/2
gives a uniform estimate even if the initial bound depends on u. -/
def nativeJetAbsorptionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (U : Fin N → Set E) (u : Fin N → E → ℝ) (C : ℝ),
    (∀ i, IsOpen (U i)) → (∀ i, IsCompact (closure (U i))) →
    (∀ i, ∀ y ∈ closure (U i), ContDiffAt ℝ ∞ (u i) y) → 0 < C →
    (∀ M : ℝ, 0 < M → (∀ i, nativeJetBound (U i) M 2 (u i)) →
      ∀ i, nativeJetBound (U i) (C + M / 2) 2 (u i)) →
    ∀ i, nativeJetBound (U i) (3 * C) 2 (u i)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Take an admissible second jet bound within C of the infimum.
One improvement of this bound suffices, even when the infimum is zero. -/
theorem native_jet_absorption : nativeJetAbsorptionContract := by
  intro E _ _ N U u C ho hk hu hc himp
  let S := {D : ℝ | 0 < D ∧ ∀ i, nativeJetBound (U i) D 2 (u i)}
  have hn : S.Nonempty := ((eventually_gt_atTop (0 : ℝ)).and
    (native_compact_jets 2 U u ho hk hu)).exists
  have hb : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  obtain ⟨D, ⟨hd, h⟩, hclose⟩ := exists_lt_of_csInf_lt hn
    (show sInf S < sInf S + C from lt_add_of_pos_right _ hc)
  have hi := himp D hd h
  have hl := csInf_le hb (show C + D / 2 ∈ S from ⟨by positivity, hi⟩)
  exact fun i => jet_mono (hi i) (by linarith only [hl, hclose])

end DifferentialGeometry.PDE.RicciFlow
end
