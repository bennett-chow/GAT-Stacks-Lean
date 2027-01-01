/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentBasedFactorLimit
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-! The based factor sequence consists of actual native parabolic rescalings.
The terminal support is constructed from the actual pole, and compactness
bounds are produced from H-concentration rather than assumed. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The closed past stays in the rescaled closed past at every nonzero scale. -/
theorem tangent_Iic_subset_parabolicTimes (c : ℝ≥0) [NeZero c] :
    Iic (0 : ℝ) ⊆ parabolicTimes (Iic (0 : ℝ)) c 0 := by
  intro t ht
  change (t - 0) / (c : ℝ) ^ 2 ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg (by simpa using ht) (sq_nonneg _)

/-- The native parabolic rescaling of an actual ancient factor, expressed on
the same closed ancient time domain. -/
def tangentRescaledAncientFactor (F : MetricFlow.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] : MetricFlow.{u} (Iic (0 : ℝ)) :=
  (F.parabolicRescale c 0).restrict (tangent_Iic_subset_parabolicTimes c)

/-- The actual specified pole, transported into the rescaled terminal slice. -/
def tangentRescaledAncientFactorPole (F : MetricFlow.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] (z : F.Slice ⟨0, by simp⟩) :
    (tangentRescaledAncientFactor F c).Slice ⟨0, by simp⟩ := by
  change ScaledMetric c (F.Slice (parabolicPreTime
    (⟨0, tangent_Iic_subset_parabolicTimes c (by simp)⟩ : parabolicTimes (Iic (0 : ℝ)) c 0)))
  apply ScaledMetric.mk
  have ht : (parabolicPreTime
      (⟨0, tangent_Iic_subset_parabolicTimes c (by simp)⟩ : parabolicTimes (Iic (0 : ℝ)) c 0)) =
      (⟨0, by simp⟩ : Iic (0 : ℝ)) := by
    apply Subtype.ext
    simp only [coe_parabolicPreTime, sub_self, zero_div]
  exact ht.symm ▸ z

/-- The native H-constant is unchanged on every actual factor rescaling. -/
theorem tangentRescaledAncientFactor_isHConcentrated
    (F : MetricFlow.{u} (Iic (0 : ℝ))) (c : ℝ≥0) [NeZero c]
    {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    (tangentRescaledAncientFactor F c).IsHConcentrated H :=
  ((F.isHConcentrated_parabolicRescale_iff c 0 H).mpr hF).restrict _
    (tangent_Iic_subset_parabolicTimes c)

/-- Genuine rescalings about the specified factor pole admit an actual ancient
factor limit retaining every negative time. No terminal continuity or extra
variance/mass-bound hypothesis is imposed. -/
theorem exists_rescaled_basedFactor_timewise_limit
    (F : MetricFlow.{u} (Iic (0 : ℝ))) (z : F.Slice ⟨0, by simp⟩)
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    let R := fun n => tangentBasedFactorPair (tangentRescaledAncientFactor F (scale n))
      (isGreatest_Iic : IsGreatest (Iic (0 : ℝ)) 0)
      (tangentRescaledAncientFactorPole F (scale n) z)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), Q.times = Iic (0 : ℝ) ∧
        Q.CompactnessBounds (Iic (0 : ℝ)) H 0 (fun _ => 1) 1 ∧
      ∃ C : Correspondence.{u,u} (fun o => (varyingFamily (fun n => R (φ n)) Q o).flow)
          (Iic (0 : ℝ)),
        (∀ t, CompleteSpace (C.Space t)) ∧
        (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts (varyingFamily (fun n => R (φ n)) Q) C ∅ ∧
        ∀ t : ℝ, t ≤ 0 → ConvergesWithinOnCompacts
          (varyingFamily (fun n => R (φ n)) Q) C {t} := by
  intro R
  exact exists_basedFactor_timewise_limit (fun _ => ordConnected_Iic)
    (fun _ => isGreatest_Iic)
    (fun t => ⟨fun ht => Eventually.of_forall (fun _ => ht), fun ht => ht.exists.choose_spec⟩)
    (fun n => tangentRescaledAncientFactor F (scale n))
    (fun n => tangentRescaledAncientFactorPole F (scale n) z)
    (fun n => tangentRescaledAncientFactor_isHConcentrated F (scale n) hF)

end RicciFlow.VolumeDichotomy
