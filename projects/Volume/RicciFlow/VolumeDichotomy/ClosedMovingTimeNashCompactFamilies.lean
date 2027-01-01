/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelBandVariance
import RicciFlow.VolumeDichotomy.ClosedKernelEntropyExhaustion

/-! # Pointed Nash entropy along compact comparison families on original rows -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Finite compact chart cores recover the full Nash entropy on the prescribed
subsequence even when both the time and the position of the physical pole vary. -/
theorem ClosedNoncollapsedLimitPresentation.original_nash_limit_of_moving_pole_compact_families
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {s : ℝ} (hs : s < h) (ι : ℕ → ℕ) (hι : Tendsto ι atTop atTop)
    (T : ℕ → ℝ) (age : ∀ᶠ i in atTop, s < T i ∧ T i ≤ h) (x : ℕ → N)
    (count : ℕ → ℕ) (C : ∀ k, Fin (count k) → ℕ → Set N)
    (hC : ∀ k j i, IsCompact (C k j i))
    (hd : ∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (C k j i) (C k l i))
    (m J : ∀ k, Fin (count k) → ℝ) {A : ℝ}
    (hm : Tendsto (fun k => ∑ j, m k j) atTop (𝓝 1))
    (hJ : Tendsto (fun k => ∑ j, J k j) atTop (𝓝 A)) :
    let K i := heatKernelOverOfLocallySmooth (P.metric (ι i)) ordConnected_Icc
      (P.ricciFlow (ι i)).locallySmooth
    let μ i := conjugateKernelMeasure (P.metric (ι i)) (K i) (T i) (x i) s
    let f i := kernelPotential (P.metric (ι i)) (K i) s (T i) (x i)
    (∀ k j, Tendsto (fun i => (μ i).real (C k j i)) atTop (𝓝 (m k j))) →
    (∀ k j, Tendsto (fun i => ∫ y in C k j i, f i y ∂μ i) atTop (𝓝 (J k j))) →
    Tendsto (fun i => pointedNashEntropy (P.metric (ι i)) (K i) s (T i) (x i)) atTop
      (𝓝 (A - (Module.finrank ℝ E : ℝ) / 2)) := by
  intro K μ f masses integrals
  let B := (Module.finrank ℝ E : ℝ) * (1+h-s)
  have hf : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) ∧ MemLp (f i) 2 (μ i) ∧
      ProbabilityTheory.variance (f i) (μ i) ≤ B := by
    filter_upwards [hι.eventually (P.original_band_kernel_potential_variance hs), age] with i hi ha
    exact hi s (T i) le_rfl ha.1 ha.2 (x i)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hf
  let σ i := i+n
  have hσ : StrictMono σ := fun _ _ hij => Nat.add_lt_add_right hij n
  have good (i : ℕ) := hn (σ i) (Nat.le_add_left n i)
  let (i : ℕ) : IsProbabilityMeasure (μ (σ i)) := (good i).1
  have hfull := closedKernel_integral_of_exhausting_comparisons
    (fun i => μ (σ i)) (fun i => f (σ i)) (fun k i => ⋃ j, C k j (σ i))
    (fun k i => MeasurableSet.iUnion fun j => (hC k j (σ i)).measurableSet)
    (Eventually.of_forall fun i => (good i).2.1)
    (Eventually.of_forall fun i => (good i).2.2) _ _ hm hJ (by
      intro k
      apply (tendsto_finsetSum Finset.univ
        (fun j _ => (masses k j).comp hσ.tendsto_atTop)).congr'
      filter_upwards [hσ.tendsto_atTop.eventually (hd k)] with i hd'
      exact (measureReal_iUnion_fintype hd' fun j => (hC k j (σ i)).measurableSet).symm)
    (by
      intro k
      apply (tendsto_finsetSum Finset.univ
        (fun j _ => (integrals k j).comp hσ.tendsto_atTop)).congr'
      filter_upwards [hσ.tendsto_atTop.eventually (hd k)] with i hd'
      exact (integral_iUnion_fintype (fun j => (hC k j (σ i)).measurableSet) hd'
        (fun _ => ((good i).2.1.integrable (by norm_num)).integrableOn)).symm)
  have hmean := (tendsto_add_atTop_iff_nat (f := fun i => ∫ y, f i y ∂μ i) n).mp hfull
  have hdepth : Tendsto (fun i => (P.depth (ι i) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp P.depth_tendsto).comp hι
  apply (hmean.sub_const ((Module.finrank ℝ E : ℝ) / 2)).congr'
  filter_upwards [hdepth.eventually (eventually_ge_atTop (-s)), age] with i hi ha
  have hsrow : s ∈ (closedPoleSlab (P.depth (ι i)) h hh).carrier := ⟨by linarith, hs.le⟩
  have ht : T i ∈ (closedPoleSlab (P.depth (ι i)) h hh).carrier := ⟨hsrow.1.trans ha.1.le, ha.2⟩
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (ι i))
    ordConnected_Icc (P.ricciFlow (ι i)).locallySmooth (c := s) hsrow (T i) ht ha.1.le
  exact (pointedNashEntropy_eq_integral_potential hK le_rfl ha.1 le_rfl (x i)).symm

end RicciFlow.VolumeDichotomy
