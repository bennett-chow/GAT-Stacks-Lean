/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusFunction
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import Mathlib.Data.Set.Countable

/-! # Countable dense data for the original curvature-radius limit

Bamler III arXiv2009.03243v2, RF-30-arxiv-2.tex, Cl_tdrrm_Q and the
dense-set construction immediately following it. The ambient spacetime need
not be second countable: the actual regular-part subspace is used instead.
Empty regular regions and arbitrary countable sets are allowed. No continuous
extension or corrected clause (g) is claimed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

open RicciFlow.Bamler.Structure

/-- An actual limiting radius on any countable strict-past set, including the empty set,
and every strict-past singular point, along one subsequence of the original flows. -/
theorem exists_subsequence_curvatureRadius_limit_on_countable_set_union_singular
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (Q : Set
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime) (hQ : Q.Countable)
    (hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (ht : ∀ z ∈ Q, (z.time : ℝ) < T) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∀ z, z ∈ Q ∪ {z | (z.time : ℝ) < T ∧
            z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart} →
          (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ ∧
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
          (∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z)))) ∧
        (∀ z, (z.time : ℝ) < T →
          z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart → R z = 0) ∧
        (∀ z, 0 < R z → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat z) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨s, hs, hsT⟩ := hleftInf T hTInf.1
  let z₀ : Pinf.flow.SpaceTime := ⟨⟨s, hs⟩, Classical.choice (Pinf.nonempty_slice ⟨s, hs⟩)⟩
  let q := Set.enumerateCountable hQ z₀
  have hq : ∀ j, ((q j).time : ℝ) < T := by
    intro j
    have hj := Set.range_enumerateCountable_subset hQ z₀ (Set.mem_range_self j)
    rcases hj with he | he
    · change q j = z₀ at he
      rw [he]
      exact hsT
    · exact ht _ he
  obtain ⟨κ, hκ, R, hdata, hzero, hsmooth⟩ :=
    exists_subsequence_curvatureRadius_limit_on_countable_union_singular
      FInf νInf q hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN hq C hdist
  refine ⟨κ, hκ, R, ?_, hzero, hsmooth⟩
  intro z hz
  apply hdata z
  rcases hz with hz | hz
  · exact Or.inl (Set.subset_range_enumerate hQ z₀ hz)
  · exact Or.inr hz

private theorem countableDenseStrictPastRegular {I : Set ℝ} (F : MetricFlow.{u} I)
    (hi : I.OrdConnected) (hI : I.Nontrivial) (T : ℝ) :
    ∃ Q : Set F.SpaceTime, Q.Countable ∧
      Q ⊆ F.regularPart ∩ {z | (z.time : ℝ) < T} ∧
      F.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure Q := by
  have : SecondCountableTopology F.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected hi hI
  have : SecondCountableTopology ↥(F.regularPart ∩ {z | (z.time : ℝ) < T}) :=
    (Topology.IsEmbedding.inclusion (inter_subset_left :
      F.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ F.regularPart)).secondCountableTopology
  exact TopologicalSpace.exists_countable_dense_subset _

/-- Choose the countable set dense in the strict-past regular region and construct the
original radius limits on its union with the singular region along one subsequence.
This is the set/density portion of III Cl_tdrrm_Q, not its corrected clause (g) or
the later continuous extension. -/
theorem exists_dense_countable_subsequence_curvatureRadius_limit
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ Q : Set (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime, Q.Countable ∧
        Q ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ∧
        (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ⊆ closure Q ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∀ z, z ∈ Q ∪ {z | (z.time : ℝ) < T ∧
            z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart} →
          (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ ∧
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
          (∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z)))) ∧
        (∀ z, (z.time : ℝ) < T →
          z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart → R z = 0) ∧
        (∀ z, 0 < R z → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat z) := by
  intro F μ sources domains P full C hdist
  obtain ⟨s, hs, hsT⟩ := hleftInf T hTInf.1
  have hIn : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.Nontrivial :=
    ⟨s, hs, T, hTInf.1, ne_of_lt hsT⟩
  obtain ⟨Q, hQ, hQsub, hQdense⟩ := countableDenseStrictPastRegular
    (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow hiInf hIn T
  refine ⟨Q, hQ, hQsub, hQdense, ?_⟩
  exact exists_subsequence_curvatureRadius_limit_on_countable_set_union_singular
    FInf νInf Q hQ hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN (fun z hz => (hQsub hz).2) C hdist

end RicciFlow.Bamler.Structure
