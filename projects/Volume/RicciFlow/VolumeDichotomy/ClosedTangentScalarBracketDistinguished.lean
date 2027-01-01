/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketGivenRows
import RicciFlow.VolumeDichotomy.ClosedPrescribedSliceIntegralCores

/-! # The common Nash constant is the distinguished unit-age potential mean

The carrier and probability are those of the fixed limit pair. A selected
full-mass original atlas supplies all compact tests; local moments, the full
mean, and global L2 integrability are then derived from actual source kernels.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- The unit-age potential of the given pair's distinguished terminal
probability, using its intrinsic strict-past density. Its carrier is fixed
before choosing any closed presentation or regular chart. -/
def distinguishedUnitPotential {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (d : ℕ) (full : Q.times = Iic 0) :
    Q.flow.Slice ⟨-1, full.ge (by norm_num)⟩ → ℝ := fun y =>
  let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
  let hI : R.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
  let τ : R.times := ⟨-1, by norm_num, full.ge (by norm_num)⟩
  show ℝ from -Real.log (nonterminalDensity hI R.conjugate ⟨τ,y⟩) -
    (d : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1)))

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On any selected full-mass original atlas the actual row entropy limit
is the full distinguished terminal potential mean minus n/2. The atlas is
consumed as geometric data; no compact-test partition, local moment limit,
global integrability, or tail estimate is assumed. -/
theorem unitNashAnchor_limit_eq_distinguished_mean_on_original_atlas
    (full : Q.times = Iic 0)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (ht : ∀ j, (-1 : ℝ) ∈ interior (K j).lim.times) :
    let τ : Q.times := ⟨-1, full.ge (by norm_num)⟩
    let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
    let e (j : ι) : (K j).lim.Carrier → Q.flow.Slice τ :=
      (K j).lim.slice ⟨-1, interior_subset (ht j)⟩
    let F := distinguishedUnitPotential (Module.finrank ℝ E) full
    μ (⋃ j, range (e j)) = 1 →
      MemLp F 2 μ ∧ W = (∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2 ∧
        (∫ y, F y ^ 2 ∂μ) ≤ 2 * (Module.finrank ℝ E : ℝ) +
          (|L| + (Module.finrank ℝ E : ℝ) / 2) ^ 2 := by
  classical
  intro τ μ e F cover
  let : BorelSpace N := ⟨rfl⟩
  let : IsProbabilityMeasure μ := inferInstance
  let R := P.originalOpenPairs none
  let q : R.times := ⟨-1, (P.originalOpenPairs_times full none).ge (by
    change (-1 : ℝ) < 0
    norm_num)⟩
  have hacc : IsLeftAccumulationTime R.times (-1) :=
    isLeftAccumulationTime_of_Ioo_subset (a := -2) (by norm_num)
      (fun r hr => (P.originalOpenPairs_times full none).ge (hr.2.trans (by norm_num)))
  have he j : Topology.IsOpenEmbedding (e j) :=
    (K j).lim.isOpenEmbedding_slice (interior_subset (ht j)) hacc
  obtain ⟨n, j, C, hC, dis, mass, _⟩ := exists_prescribed_slice_integral_cores μ e he cover
  let B (k : ℕ) (l : Fin (n k)) := e (j k l) '' C k l
  have hB k l : MeasurableSet (B k l) :=
    ((hC k l).image (he (j k l)).continuous).measurableSet
  let emb (j : ι) (i : ℕ) (p : (K j).lim.Carrier) : N :=
    if hi : (-1 : ℝ) ∈ ((K j).chart i).times then
      (((K j).chart i).slice ⟨-1, hi⟩ ((K j).toCarrier i p)).val else P.pole (σ i)
  have actual (j : ι) : ∀ᶠ i in atTop, ∃ hi : (-1 : ℝ) ∈ ((K j).chart i).times, ∀ p,
      emb j i p = (((K j).chart i).slice ⟨-1, hi⟩ ((K j).toCarrier i p)).val := by
    filter_upwards [(K j).eventually_embedding] with i hi
    have mem := hi.1 (interior_subset (ht j))
    exact ⟨mem, fun p => dite_eq_left mem⟩
  let D (k : ℕ) (l : Fin (n k)) (i : ℕ) := emb (j k l) i '' C k l
  have obs (k : ℕ) (l : Fin (n k)) :=
    P.original_distinguished_unit_moments_on_given_rows full hH σ hσ (K (j k l)) id
      strictMono_id (ht (j k l)) (C k l) (hC k l) (emb (j k l)) (actual (j k l))
  let D' (k : ℕ) (l : Fin (n k)) (i : ℕ) := if IsCompact (D k l i) then D k l i else ∅
  have compact k l i : IsCompact (D' k l i) := by
    dsimp only [D']
    split
    · assumption
    · exact isCompact_empty
  have agree k l : ∀ᶠ i in atTop, D' k l i = D k l i :=
    (obs k l).1.mono fun i h => ite_eq_left h
  have rows (k : ℕ) : ∀ᶠ i in atTop, Pairwise fun l m => Disjoint (D' k l i) (D' k m i) := by
    have sep := (P.original_strict_past_mass_of_disjoint_chart_union full hH σ id hσ strictMono_id
      (fun l => K (j k l)) q (fun l => ht (j k l)) (C k) (hC k) (fun l => emb (j k l))
      (fun l => actual (j k l)) (dis k)).1
    filter_upwards [sep, eventually_all.mpr (agree k)] with i hi eqs l m ne
    rw [eqs l, eqs m]
    exact hi ne
  let S := P.subsequence σ hσ.tendsto_atTop
  have anchor : Tendsto S.unitNashAnchor atTop (𝓝 W) := hW.comp hσ.tendsto_atTop
  let f i := kernelPotential (P.metric (σ i))
    (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth) (-1) 0 (P.pole (σ i))
  apply S.unitNashAnchor_limit_eq_mean_of_compact_tests anchor μ F n B D' hB compact dis rows mass
    (fun k l => ⟨(obs k l).2.1, (obs k l).2.2.1⟩)
  · intro k l
    exact (obs k l).2.2.2.1.congr' ((agree k l).mono fun i hi => by
      change (P.sliceKernel (-1) (σ i)).real (D k l i) =
        (P.sliceKernel (-1) (σ i)).real (D' k l i)
      rw [hi])
  · intro k l
    exact (obs k l).2.2.2.2.1.congr' ((agree k l).mono fun i hi => by
      change (∫ y in D k l i, f i y ∂P.sliceKernel (-1) (σ i)) =
        ∫ y in D' k l i, f i y ∂P.sliceKernel (-1) (σ i)
      rw [hi])
  · intro k l
    exact (obs k l).2.2.2.2.2.congr' ((agree k l).mono fun i hi => by
      change (∫ y in D k l i, f i y ^ 2 ∂P.sliceKernel (-1) (σ i)) =
        ∫ y in D' k l i, f i y ^ 2 ∂P.sliceKernel (-1) (σ i)
      rw [hi])

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
