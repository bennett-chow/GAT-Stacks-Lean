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

/-- For a moving pole at a fixed later time, compact tests on finitely many
eventually disjoint pieces per level suffice to recover the full pointed Nash
entropy. The pole, kernel and original sequence are retained through both
limits. The scalar floor and variance bound follow from the closed history. -/
theorem ClosedNoncollapsedLimitPresentation.original_nash_limit_of_compact_families
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {s t : ℝ} (hst : s < t) (hth : t ≤ h) (x : ℕ → N)
    (count : ℕ → ℕ) (C : ∀ k, Fin (count k) → ℕ → Set N)
    (hC : ∀ k j i, IsCompact (C k j i))
    (hd : ∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (C k j i) (C k l i))
    (m J : ∀ k, Fin (count k) → ℝ) {A : ℝ}
    (hm : Tendsto (fun k => ∑ j, m k j) atTop (𝓝 1))
    (hJ : Tendsto (fun k => ∑ j, J k j) atTop (𝓝 A)) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let μ i := conjugateKernelMeasure (P.metric i) (K i) t (x i) s
    let f i := kernelPotential (P.metric i) (K i) s t (x i)
    (∀ k j, Tendsto (fun i => (μ i).real (C k j i)) atTop (𝓝 (m k j))) →
    (∀ k j, Tendsto (fun i => ∫ y in C k j i, f i y ∂μ i) atTop (𝓝 (J k j))) →
    Tendsto (fun i => pointedNashEntropy (P.metric i) (K i) s t (x i)) atTop
      (𝓝 (A - (Module.finrank ℝ E : ℝ) / 2)) := by
  intro K μ f masses integrals
  let B := (Module.finrank ℝ E : ℝ) * (1+h-s)
  have hv := (P.original_band_kernel_potential_variance (hst.trans_le hth)).mono fun i hi =>
    hi s t le_rfl hst hth (x i)
  have hf : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) ∧ MemLp (f i) 2 (μ i) ∧
      ProbabilityTheory.variance (f i) (μ i) ≤ B := hv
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
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  apply (hmean.sub_const ((Module.finrank ℝ E : ℝ) / 2)).congr'
  filter_upwards [hdepth.eventually (eventually_ge_atTop (-s))] with i hi
  have hs : s ∈ (closedPoleSlab (P.depth i) h hh).carrier :=
    ⟨by linarith, hst.le.trans hth⟩
  have ht : t ∈ (closedPoleSlab (P.depth i) h hh).carrier :=
    ⟨hs.1.trans hst.le,hth⟩
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth (c := s) hs t ht hst.le
  exact (pointedNashEntropy_eq_integral_potential hK le_rfl hst le_rfl (x i)).symm

end RicciFlow.VolumeDichotomy
