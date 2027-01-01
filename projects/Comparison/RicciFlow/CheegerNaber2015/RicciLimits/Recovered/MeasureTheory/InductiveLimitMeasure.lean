/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.CompatibleRestrictions
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProperInductiveLimit
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Locally finite full-support measures on the canonical metric inductive limit. -/

noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology
namespace MeasureTheory

theorem measure_inductiveLimit_of_ball_restrictions
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {f : ∀ n, X n → X (n + 1)} (hf : ∀ n, Isometry (f n))
    (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1))
    (R : ℕ → ℝ) (hR : Monotone R) (hRtop : Tendsto R atTop atTop)
    (ρ : ∀ n, Measure (X n)) [∀ n, IsFiniteMeasure (ρ n)]
    (hρ : ∀ n, (ρ n).map (f n) = (ρ (n + 1)).restrict (ball (p (n + 1)) (R n)))
    (hsupp : ∀ n, (ρ n).support = univ) :
    let : MeasurableSpace (InductiveLimit hf) := borel _
    let : BorelSpace (InductiveLimit hf) := ⟨rfl⟩
    let ν : Measure (InductiveLimit hf) := ⨆ n, (ρ n).map (toInductiveLimit hf n)
    IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧
      ∀ n, ν.restrict (ball (toInductiveLimit hf 0 (p 0)) (R n)) =
        (ρ n).map (toInductiveLimit hf n) := by
  let : MeasurableSpace (InductiveLimit hf) := borel _
  let : BorelSpace (InductiveLimit hf) := ⟨rfl⟩
  let τ (n : ℕ) := (ρ n).map (toInductiveLimit hf n)
  let o := toInductiveLimit hf 0 (p 0)
  let A (n : ℕ) := ball o (R n)
  have hA : Monotone A := fun _ _ h => ball_subset_ball (hR h)
  have hcompat (n : ℕ) : (τ (n + 1)).restrict (A n) = τ n := by
    dsimp only [τ, A]
    rw [Measure.restrict_map (toInductiveLimit_isometry hf (n + 1)).continuous.measurable
      measurableSet_ball]
    have hpre : (toInductiveLimit hf (n + 1)) ⁻¹' ball o (R n) =
        ball (p (n + 1)) (R n) := by
      rw [show o = toInductiveLimit hf (n + 1) (p (n + 1)) from
        (toInductiveLimit_basepoint hf p hp (n + 1)).symm]
      exact (toInductiveLimit_isometry hf (n + 1)).preimage_ball _ _
    rw [hpre, ← hρ n, Measure.map_map
      (toInductiveLimit_isometry hf (n + 1)).continuous.measurable (hf n).continuous.measurable,
      toInductiveLimit_commute]
  have hcover : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := (hRtop.eventually_gt_atTop (dist x o)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  refine ⟨Measure.isLocallyFinite_iSup_of_compatible_open_cover τ A hA
    (fun _ => isOpen_ball) hcover hcompat, ?_,
    (Measure.iSup_restrict_of_compatible τ A hA (fun _ => measurableSet_ball) hcompat).2⟩
  apply eq_univ_of_forall
  rintro ⟨n, x⟩
  apply Measure.support_mono (le_iSup τ n)
  apply (nhds_basis_opens (toInductiveLimit hf n x)).mem_measureSupport.mpr
  intro U hU
  rw [Measure.map_apply (toInductiveLimit_isometry hf n).continuous.measurable hU.2.measurableSet]
  apply (Measure.mem_support_iff_forall x).mp (by rw [hsupp]; trivial)
  exact (toInductiveLimit_isometry hf n).continuous.continuousAt.preimage_mem_nhds
    (hU.2.mem_nhds hU.1)
end MeasureTheory
