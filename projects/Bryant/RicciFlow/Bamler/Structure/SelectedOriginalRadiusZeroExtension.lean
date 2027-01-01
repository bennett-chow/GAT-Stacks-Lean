/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRadiusZeroExtension
import RicciFlow.Bamler.Structure.OriginalSourceRadiusLimit
import RicciFlow.Bamler.MetricFlow.OriginalSmoothSetOpenness
import RicciFlow.Bamler.MetricFlow.OriginalSmoothRadiusLimit
/-! # The selected original-radius zero extension from dense data
Actual original compact-window convergence derives compact support-pair convergence
and strict-past openness. The dense-data theorem is called ONCE; its subsequence,
unique radius, dense agreement and universal original-source limits are retained.
Stability under further strict subsequences gives continuity across the zero locus.
III arXiv2009.03243v2, extension proof after Cl_tdrrm_Q, lines4835–4853.
The stable-locus input is supplied separately by397. The final theorem retains
universal original limits at all strict-past points, including arbitrary original
source points. The complete377 packet and the remaining lemma clauses are separate.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
open Classical in
/-- Dense original data construct a unique smooth-locus radius with continuous zero extension. -/
theorem exists_continuous_original_radius_zeroExtension_of_dense_data :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow),
    let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
    ∀ (_ : Pinf.times.OrdConnected)
    (_ : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (_ : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_ : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_ : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_ : 0 < τ₀)
    (_ : Pinf.HasSingletonSlice T)
    (_ : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_ : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (_ : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (_ : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)),
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        (∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat) →
        ∀ (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
          Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
          (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend (P := P) z xs o).time)
              (fun o => (extend (P := P) z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
          let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
          ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃! g : C(U, ℝ≥0∞),
            ((∀ z : U, z.val ∈ E → g z = R z) ∧
              ∀ (z : U) (xs : ∀ k, (P (some (σ k))).flow.SpaceTime),
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (g z))) ∧
            ContinuousOn (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0)
              {z | (z.time : ℝ) < T} := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf FInf νInf Pinf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN
    F μ sources domains P full C hdist C0 heC0 hI hIn hcompat hstable E R hDense hdata U
  obtain ⟨C1, heC1, _htimes, hconv1, _hpoint1⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have heC : C1 = C0 := eq_of_heq (heC1.trans heC0.symm)
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ := by
    rw [← heC]
    apply hconv1 ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab]
      exact measure_empty
    · rw [empty_inter]
      exact hdist a b hab
  have hfull : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  have hopen := isOpen_original_smoothSet_strictPast hi hleft hf hK hT p Pinf
    hfull hiInf hleftInf hHInf hTInf hpoint C0 hconv hI hIn hcompat
  obtain ⟨σ, hσ, g, hg, hu⟩ := exists_original_radius_limit_on_smoothSet_of_dense_data
    S hi hleft hreg hf hK hT p Pinf hfull hiInf hleftInf hHInf hTInf hpoint
    C0 E R hconv hDense hdata hI hIn hcompat
  have hc := continuousOn_selected_original_radius_zeroExtension
    Pinf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN C hdist C0 heC0 hI hIn hcompat hstable hopen σ hσ g hg.2
  refine ⟨σ, hσ, g, ⟨hg, ?_⟩, fun g' hg' => hu g' hg'.1⟩
  exact hc

open Classical in
/-- Dense data yield one continuous zero extension with universal past-point source limits. -/
theorem exists_continuous_original_radius_limit_of_dense_data :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow),
    let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
    ∀ (_ : Pinf.times.OrdConnected)
    (_ : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (_ : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_ : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_ : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_ : 0 < τ₀)
    (_ : Pinf.HasSingletonSlice T)
    (_ : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_ : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (_ : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (_ : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)),
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        (∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat) →
        ∀ (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
          Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
          (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend (P := P) z xs o).time)
              (fun o => (extend (P := P) z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
          let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
          ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃! g : C(U, ℝ≥0∞),
            (((∀ z : U, z.val ∈ E → g z = R z) ∧
              ∀ (z : U) (xs : ∀ k, (P (some (σ k))).flow.SpaceTime),
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (g z))) ∧
            ContinuousOn (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0)
              {z | (z.time : ℝ) < T}) ∧
            ∀ (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
              ∀ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0)) := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf FInf νInf Pinf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist C0 heC0
    hI hIn hcompat hstable E R hDense hdata U
  obtain ⟨σ, hσ, g, hg, hu⟩ :=
    exists_continuous_original_radius_zeroExtension_of_dense_data FInf νInf
      hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hdist C0 heC0 hI hIn hcompat hstable E R hDense hdata
  refine ⟨σ, hσ, g, ⟨hg, ?_⟩, fun g' hg' => hu g' hg'.1⟩
  exact selected_original_radius_tendsto_zeroExtension Pinf
    hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN C hdist C0 heC0 hI hIn hcompat hstable σ hσ g hg.1.2

open Classical in
/-- The same dense-data radius also controls every arbitrary original full-source sequence. -/
theorem exists_continuous_original_full_source_radius_limit_of_dense_data :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow),
    let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
    ∀ (_ : Pinf.times.OrdConnected)
    (_ : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (_ : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_ : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_ : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_ : 0 < τ₀)
    (_ : Pinf.HasSingletonSlice T)
    (_ : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_ : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (_ : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (_ : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)),
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        (∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat) →
        ∀ (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
          Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
          (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend (P := P) z xs o).time)
              (fun o => (extend (P := P) z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
          let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
          ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃! g : C(U, ℝ≥0∞),
            ((((∀ z : U, z.val ∈ E → g z = R z) ∧
              ∀ (z : U) (xs : ∀ k, (P (some (σ k))).flow.SpaceTime),
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (g z))) ∧
            ContinuousOn (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0)
              {z | (z.time : ℝ) < T}) ∧
            ∀ (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
              ∀ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0))) ∧
            ∀ (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (σ k)).carrier) (x : ∀ k, M (σ k)),
                (C.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (x k) (t k))
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0)) := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf FInf νInf Pinf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist C0 heC0
    hI hIn hcompat hstable E R hDense hdata U
  obtain ⟨σ, hσ, g, hg, hu⟩ :=
    exists_continuous_original_radius_limit_of_dense_data FInf νInf
      hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hdist C0 heC0 hI hIn hcompat hstable E R hDense hdata
  refine ⟨σ, hσ, g, ⟨hg, ?_⟩, fun g' hg' => hu g' hg'.1⟩
  intro z hz t x hx
  exact tendsto_original_radius_of_supported_source_limits S hi hf hK hT p Pinf
    C C0 heC0 σ z hz _ (hg.2 z hz) t x hx
end RicciFlow.Bamler.Structure
