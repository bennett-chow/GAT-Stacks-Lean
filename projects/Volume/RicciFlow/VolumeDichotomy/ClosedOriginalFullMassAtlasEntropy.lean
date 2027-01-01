/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualKernelTimeRestriction
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlasNash
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

/-! # Pointed Nash entropy of the original metric-flow limit

The closed metrics and the smooth atlas are selected before the pole and
the age. Earlier charts can depend on the slice. The integral uses the
actual transition probability and the unrestricted two-point heat density.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- The unrestricted kernel and the zero-extended density on the strict
past agree at every pair of retained points of this presentation. -/
theorem original_open_kernel_eq (full : Q.times = Iic h)
    (x y : (P.originalOpenPairs none).flow.SpaceTime) :
    (P.originalOpenPairs none).flow.regularPartHeatKernel x y =
      Q.flow.regularPartHeatKernel (P.originalOpenPoint none x) (P.originalOpenPoint none y) := by
  have hI : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
  have hIl (t : ℝ) (ht : t ∈ Q.times) : ∃ s ∈ Q.times, s < t := by
    refine ⟨t - 1, full.ge ?_, by linarith⟩
    exact (sub_le_self t zero_le_one).trans (Q.subset ht)
  have hJ : (P.originalOpenPairs none).times.OrdConnected :=
    (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
  have hJl (t : ℝ) (ht : t ∈ (P.originalOpenPairs none).times) :
      ∃ s ∈ (P.originalOpenPairs none).times, s < t := by
    refine ⟨t - 1, (P.originalOpenPairs_times full none).ge ?_, by linarith⟩
    exact (sub_lt_self t zero_lt_one).trans ((P.originalOpenPairs_times full none).le ht)
  have hopen : IsOpen (Subtype.val ⁻¹' (P.originalOpenPairs none).times : Set Q.times) := by
    have heq : (Subtype.val ⁻¹' (P.originalOpenPairs none).times : Set Q.times) =
        Subtype.val ⁻¹' Iio h := by
      ext t
      change ((t : ℝ) ∈ Iio h ∧ (t : ℝ) ∈ Q.times) ↔ (t : ℝ) ∈ Iio h
      exact and_iff_left t.property
    rw [heq]
    exact isOpen_Iio.preimage continuous_subtype_val
  exact closedLimit_regularPartHeatKernel_restrict_time Q.flow inter_subset_right hI hIl hJ hJl
    hopen x y

/-- On one original subsequence all convergent interior poles and all
strictly earlier times have their full physical potential and pointed
Nash entropy limits. The two closed regularity theorems are explicit. -/
theorem exists_original_rows_with_physical_pointed_nash_entropy
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ (x : (physicalRows[P,σ] none).flow.SpaceTime)
        (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ),
        (physicalMaps[P,σ]).PointConvergesWithin
          (fun o => (extend (P := physicalRows[P,σ]) x xs o).time)
          (fun o => (extend (P := physicalRows[P,σ]) x xs o).point) J →
        ∀ (τ : (physicalRows[P,σ] none).times) (hst : τ.val < (x.time : ℝ)),
          let v := P.originalOpenPoint none x
          let s : Q.times := ⟨τ, τ.2.2⟩
          let μ := Q.flow.kernel s v.time hst.le v.point
          let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((v.time : ℝ) - τ.val))
          let F (y : Q.flow.Slice s) := -Real.log (Q.flow.regularPartHeatKernel v ⟨s, y⟩) - A
          let H i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
            (P.ricciFlow (σ i)).locallySmooth
          (MemLp F 2 μ ∧ Tendsto (fun i => pointedNashEntropy (P.metric (σ i)) (H i) τ.val
            (xs i).time (xs i).point.val) atTop
              (𝓝 ((∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2))) ∧
          ∀ B : ℝ,
            (∀ᶠ i in atTop, (∫ y, (kernelPotential (P.metric (σ i)) (H i) τ.val
              (xs i).time (xs i).point.val y) ^ 2 ∂conjugateKernelMeasure (P.metric (σ i))
                (H i) (xs i).time (xs i).point.val τ.val) ≤ B) → (∫ y, F y ^ 2 ∂μ) ≤ B := by
  obtain ⟨σ, hσ, ι, _, K, _, _, _, fullMass⟩ :=
    P.exists_original_atlas_of_full_mass_for_every_later_pole hdim full hpole hH h17 hthree
  refine ⟨σ, hσ, ?_⟩
  intro x xs J hx τ hst v s μ A F H
  let iτ := {i : ι // τ.val ∈ interior (K i).lim.times}
  have comp := P.original_nash_limit_on_full_mass_ancient_atlas full (hdim.symm ▸ hH) σ hσ
    (fun i : iτ => K i.val) τ (fun i => i.property) x xs J hx hst hpole
    ((fullMass ⟨τ, τ.2.1⟩).2 v.time hst v.point)
  have identify : (fun y : Q.flow.Slice s =>
      -Real.log ((P.originalOpenPairs none).flow.regularPartHeatKernel x ⟨τ, y⟩) - A) = F := by
    funext y
    rw [P.original_open_kernel_eq full]
    rfl
  rw [← identify]
  exact comp

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
