/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCoreSeparation
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # A finite disjoint collection captures actual compact-source heat mass -/
noncomputable section
open Set Filter MeasureTheory Function Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)

/-- Any prescribed family of disjoint compact chart cores captures its stated mass
on the physical lifts along every subsequence retaining the time. -/
theorem ZoomAtlas.CompactCores.eventually_physical_capture {s : ℝ}
    {hs : s ∈ (ofConjugateHeatFlowSupport ν).times} {q : ℝ≥0} (D : A.CompactCores ⟨s, hs⟩ q)
    (hs₀ : s < 0) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ρ))
      (A.terminalCorrespondence.reindex (Option.map ρ)) ({0} ∪ {s})) :
    ∀ᶠ n in atTop,
      let U := fun k => A.physicalCore (D.chartIndex k) s (D.core k) (ρ n)
      (∀ k ∈ D.finite, IsCompact (U k)) ∧ (D.finite : Set ℕ).PairwiseDisjoint U ∧
        (q : ℝ) < (E.physicalKernelMeasure (A.index (ρ n)) s).real (⋃ k ∈ D.finite, U k) := by
  classical
  let U := fun n k => A.physicalCore (D.chartIndex k) s (D.core k) (ρ n)
  let Ω := fun n => E.physicalKernelMeasure (A.index (ρ n)) s
  let M := fun k => ((ofConjugateHeatFlowSupport ν).conjugate.probability ⟨s, hs⟩).toMeasure.real
    ((A.chart (D.chartIndex k)).lim.slice ⟨s,interior_subset (D.interior_time k)⟩ '' D.core k)
  have hsum : Tendsto (fun n => ∑ k ∈ D.finite, (Ω n).real (U n k)) atTop
      (𝓝 (∑ k ∈ D.finite, M k)) := tendsto_finsetSum _ fun k _ =>
        (D.tendsto_real_mass A k).comp hρ.tendsto_atTop
  have hcompact (k : ℕ) : ∀ᶠ n in atTop, IsCompact (U n k) := hρ.tendsto_atTop.eventually
    (A.eventually_compact_physicalCore _ hs₀ (interior_subset (D.interior_time k)) (D.compact k))
  have hpair (k l : ℕ) : ∀ᶠ n in atTop, k ≠ l → Disjoint (U n k) (U n l) := by
    by_cases h : k = l
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (D.eventually_disjoint A hs₀ hρ htw h).mono fun _ hh _ => hh
  have hwindow := (A.strictMono.tendsto_atTop.comp hρ.tendsto_atTop).eventually
    (E.eventually_subset_window s 0 (fun _ h => h.2))
  filter_upwards [hwindow,hsum.eventually_const_lt D.mass,
    (eventually_all_finset D.finite).mpr (fun k _ => hcompact k),
    (eventually_all_finset D.finite).mpr (fun k _ =>
      (eventually_all_finset D.finite).mpr fun l _ => hpair k l)] with n hw hm hcomp hp
  have hd : (D.finite : Set ℕ).PairwiseDisjoint (U n) := fun k hk l hl hkl => hp k hk l hl hkl
  refine ⟨hcomp,hd,?_⟩
  have hfin (k : ℕ) (_ : k ∈ D.finite) : Ω n (U n k) ≠ ⊤ := by
    have : IsProbabilityMeasure (Ω n) :=
      (E.slab_kernel _ s 0 hs₀ hw).isProbabilityMeasure_conjugate le_rfl hs₀.le le_rfl _
    exact measure_ne_top _ _
  change (q : ℝ) < (Ω n).real (⋃ k ∈ D.finite, U n k)
  rw [measureReal_biUnion_finset hd (fun k hk => (hcomp k hk).measurableSet) hfin]
  exact hm

/-- A single retained subsequence works for every threshold at almost every negative time.
At all sufficiently late stages the lifts are compact, pairwise disjoint on the finite
family, and their union carries more than the chosen threshold of physical kernel mass. -/
theorem ZoomAtlas.exists_ae_physical_core_capture
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ᵐ s : ℝ,
      ∀ (hs : s ∈ (ofConjugateHeatFlowSupport ν).times), s < 0 → ∀ q : ℝ≥0, q < 1 →
        ∃ D : A.CompactCores ⟨s, hs⟩ q, ∀ᶠ n in atTop,
          let U := fun k => A.physicalCore (D.chartIndex k) s (D.core k) (ρ n)
          (∀ k ∈ D.finite, IsCompact (U k)) ∧ (D.finite : Set ℕ).PairwiseDisjoint U ∧
            (q : ℝ) < (E.physicalKernelMeasure (A.index (ρ n)) s).real (⋃ k ∈ D.finite, U k) := by
  classical
  obtain ⟨ρ,hρ,Z,_,_,_,hnull,_,_,hwise⟩ :=
    A.setting.converges.exists_subsequence_timewise (A.setting.ordConnected none)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [A.ae_disjoint_compact_cores hc,
    measure_eq_zero_iff_ae_notMem.mp hnull] with s hcore hz
  intro hs hs₀ q hq
  obtain ⟨D⟩ := hcore hs hs₀ q hq
  refine ⟨D,?_⟩
  exact D.eventually_physical_capture A hs₀ hρ (hwise s ⟨hs,hz⟩)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
