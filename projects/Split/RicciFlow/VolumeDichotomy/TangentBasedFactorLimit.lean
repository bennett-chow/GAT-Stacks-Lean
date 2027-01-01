/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseLimit
import RicciFlow.VolumeDichotomy.TangentCommonTime

/-! Native compactness for genuine based factor rows. Terminal variance and
mass bounds are derived from the actual point mass; none are hypotheses.
Journal Theorems 7.6--7.7 are used through the pinned varying-interval theorem. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The genuine kernel pair on its intrinsic supports, including its singleton
terminal support, for a factor with greatest terminal time zero. -/
def tangentBasedFactorPair {I : Set ℝ} (F : MetricFlow.{u} I)
    (hT : IsGreatest I 0) (z : F.Slice ⟨0, hT.1⟩) : MetricFlowPair.{u} I :=
  ofConjugateHeatFlowSupport (F.conjugateHeatKernelOfGreatest hT z)

/-- A sequence of actual based factor flows has an ancient timewise limit.
Only H-concentration and eventual interval coverage are required: the native
support construction derives V=0 and b=1 from the terminal Dirac mass. -/
theorem exists_basedFactor_timewise_limit
    {I : ℕ → Set ℝ} (hI : ∀ n, (I n).OrdConnected)
    (hT : ∀ n, IsGreatest (I n) 0)
    (hmem : ∀ t : ℝ, t ≤ 0 ↔ ∀ᶠ n in atTop, t ∈ I n)
    (F : ∀ n, MetricFlow.{u} (I n))
    (z : ∀ n, (F n).Slice ⟨0, (hT n).1⟩)
    {H : ℝ≥0} (hF : ∀ n, (F n).IsHConcentrated H) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), Q.times = Iic (0 : ℝ) ∧
        Q.CompactnessBounds (Iic (0 : ℝ)) H 0 (fun _ => 1) 1 ∧
      ∃ C : Correspondence.{u,u}
          (fun o => (varyingFamily (I := I ∘ φ)
            (fun n => tangentBasedFactorPair (F (φ n)) (hT (φ n)) (z (φ n))) Q o).flow)
          (Iic (0 : ℝ)),
        (∀ t, CompleteSpace (C.Space t)) ∧
        (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ)
            (fun n => tangentBasedFactorPair (F (φ n)) (hT (φ n)) (z (φ n))) Q) C ∅ ∧
        ∀ t : ℝ, t ≤ 0 → ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ)
            (fun n => tangentBasedFactorPair (F (φ n)) (hT (φ n)) (z (φ n))) Q) C {t} := by
  let P := fun n => tangentBasedFactorPair (F n) (hT n) (z n)
  have hbound (n : ℕ) :
      (P n).CompactnessBounds (Iic (0 : ℝ) ∩ {sSup (Iic (0 : ℝ))}) H 0 (fun _ => 1) 1 := by
    apply compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
      (hT n) (z n) (fun t ht => ?_) (hF n) zero_le_one (fun _ _ => le_rfl)
    have ht0 : t = 0 := by simpa only [csSup_Iic, mem_singleton_iff] using ht.2
    exact ht0 ▸ (hT n).1
  obtain ⟨φ,hφ,Q,hQ,hQb,_,_,_,C,hCc,hCs,_,h0,h1,_,_⟩ :=
    exists_timewise_limit_of_varying_intervals hI ordConnected_Iic bddAbove_Iic
      (fun n t ht => by rw [csSup_Iic]; exact (hT n).2 ht)
      hmem zero_lt_one (fun _ _ => zero_lt_one) P (fun _ => Subset.rfl) hbound
  exact ⟨φ,hφ,Q,hQ,hQb,C,hCc,hCs,h0,h1⟩

end RicciFlow.VolumeDichotomy
