/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SourceSupportReindex
import RicciFlow.Bamler.MetricFlow.RadiusSourceZeroLimit
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusLimits
/-! # Original radii vanish outside a stable smooth locus
A positive original radius liminf gives smoothness in the native reindex of the
SAME canonical support correspondence. If its strict-past smooth locus cannot
enlarge under further strict subsequences, every original point sequence
converging outside that locus has curvature radius tending to zero.
III arXiv2009.03243v2, `Cl_rrm_RRstar_conv_a` and the enlargement contradiction
following `Cl_tdrrm_Q`. Stability is an explicit dependency of the zero theorem;
the actual selected-data consumer derives it from the dense neighborhoods.
This does not assert global continuity of the zero extension or complete15.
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

private theorem pointConvergence_heq {I : Option ℕ → Set ℝ}
    {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) {t t' : ∀ o, I o}
    {x : ∀ o, (F o).Slice (t o)} {x' : ∀ o, (F o).Slice (t' o)}
    (ht : t = t') (hx : HEq x x') :
    C.PointConvergesWithin t x J ↔ C.PointConvergesWithin t' x' J := by
  cases ht
  cases hx
  rfl

private theorem pointConvergence_extend_iff {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (z : (P none).flow.SpaceTime) (xs : ∀ k, (P (some k)).flow.SpaceTime) :
    C.PointConvergesWithin (fun o => (extend z xs o).time)
      (fun o => (extend z xs o).point) J ↔
    C.PointConvergesWithin (fun o => match o with | none => z.time | some k => (xs k).time)
      (fun o => match o with | none => z.point | some k => (xs k).point) J := by
  apply pointConvergence_heq
  · funext o
    cases o <;> rfl
  · apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl

/-- Positive original radius liminf along a strict subsequence produces smoothness
in the native reindex of the same canonical support correspondence. -/
theorem isSmoothAt_reindex_of_original_curvatureRadius_liminf_pos
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (hiInf : Pinf.times.OrdConnected)
    (hleftInf : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : Pinf.HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k))
    (ht : (xInf.time : ℝ) < T)
    (hradius : 0 < liminf (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop) :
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
    let y : ∀ o, (full (Option.map κ o)).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        IsSmoothAt (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
          (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
          (fun o => hcompat (Option.map κ o)) xInf := by
  intro F μ sources domains P full y C hdist hy C0 heC0 hI hIn hcompat
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf
    | some k => sources (κ k)
  let fullκ : ∀ o, MetricFlow.{u} (Pκ o).times := fun o => match o with
    | none => Pinf.flow
    | some k => F (κ k)
  let Cκ : Correspondence.{u, v} fullκ Pinf.times := {
    Space := C.Space
    metric := C.metric
    times := fun o => C.times (o.map κ)
    subset_domain := by intro o; cases o <;> exact C.subset_domain _
    subset_ambient := fun o => C.subset_ambient (o.map κ)
    embedding := fun o => match o with
      | none => C.embedding none
      | some k => C.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact C.isometry_embedding _ }
  have hdistκ (a b : ℝ) (hab : Icc a b ⊆ Pinf.times) :
      Tendsto (fun k => (Cκ.restrictTime (inter_subset_left :
        Pinf.times ∩ Icc a b ⊆ Pinf.times)).fDistanceWithin
          (some k) none (μ (κ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    apply ((hdist a b hab).comp hκ.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro k
    dsimp only [Function.comp_apply]
    apply le_antisymm
    · apply le_fDistanceWithin
      intro r B
      exact fDistanceWithin_le_of_comparison
        ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
          B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
    · apply le_fDistanceWithin
      intro r B
      exact fDistanceWithin_le_of_comparison
        ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
          B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
  obtain ⟨C1, heC1, hi1, hn1, hc1, hw⟩ :=
    isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos
      Pinf xInf hiInf hleftInf hHInf
      (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hreg (κ k))
      (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
      hTInf (fun k => hT (κ k)) hτ₀ hpoint (hκ.tendsto_atTop.eventually hanchor)
      (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab))
      pInf (fun k => p (κ k)) (hκ.tendsto_atTop.eventually hN)
      t x ht hradius Cκ hdistκ ⟨hy.1, fun a b hab => hy.2 a b hab⟩
  obtain ⟨w⟩ := hw
  obtain ⟨C2, heC2, _, _, hproj⟩ := exists_restrictSourceSupport_pairConvergence
    Pinf (fun k => F (κ k)) (fun k => μ (κ k)) Cκ
  have he21 : C2 = C1 := eq_of_heq (heC2.trans heC1.symm)
  rw [he21] at hproj
  have hp := (hproj
    (fun o => match o with | none => xInf.time | some k => (w.point k).time)
    xInf.point (fun k => (w.point k).point) ∅).mp
      ((pointConvergence_extend_iff C1 xInf w.point).mp w.converges)
  have hp0 := sourceSupport_reindex_pointConvergesWithin_iff_of_heq
    Pinf F μ C C0 heC0 κ
    (fun o => match o with | none => xInf.time | some k => (w.point k).time)
    xInf.point (fun k => (w.point k).point) ∅
  have hs := hp0.mpr ⟨hp.1, fun a b hab => hp.2 a b hab⟩
  have hs' := (pointConvergence_extend_iff (P := fun o => P (Option.map κ o))
    (C0.reindex (Option.map κ)) xInf w.point).mpr hs
  exact ⟨{ w with
    converges := hs'
    terminal := fun hmax => False.elim ((not_le_of_gt ht) (hmax.2 (Pinf.subset hTInf.1))) }⟩

/-- If further strict subsequences cannot enlarge the strict-past smooth locus,
original radii converge to zero at every converging point outside that locus. -/
theorem curvatureRadius_tendsto_zero_of_original_pointConverges_of_stable_smoothSet
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (hiInf : Pinf.times.OrdConnected)
    (hleftInf : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : Pinf.HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T) :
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
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        (∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat) →
        xInf ∉ smoothSet C0 ∅ hI hIn hcompat →
        Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 0) := by
  intro F μ sources domains P full y C hdist hy C0 heC0 hI hIn hcompat hstable hnot
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  by_contra! hpos
  obtain ⟨κ, hκ, hlim⟩ := (MapClusterPt.limsup
    (u := fun k => curvatureRadius (S k) (x k) (t k)) (f := atTop)).tendsto_subseq
  have hrad : 0 < liminf (fun k => curvatureRadius (S (κ k)) (x (κ k)) (t (κ k))) atTop :=
    hlim.liminf_eq.symm ▸ hpos
  have hyκ := hy.comp_strictMono hκ
  have hsm := isSmoothAt_reindex_of_original_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN κ hκ (fun k => t (κ k)) (fun k => x (κ k)) ht hrad
    C hdist ⟨hyκ.1, fun a b hab => hyκ.2 a b hab⟩ C0 heC0 hI hIn hcompat
  exact hnot (hstable κ hκ ⟨hsm, ht⟩)

/-- Original source radii vanish outside the OLD stable locus along any fixed strict subsequence.
All compact-window analytic data belong to the original family and are retained. -/
theorem curvatureRadius_tendsto_zero_of_original_subseq_of_stable_smoothSet
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (hiInf : Pinf.times.OrdConnected)
    (hleftInf : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : Pinf.HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (t : ∀ k, (D (σ k)).carrier) (x : ∀ k, M (σ k))
    (ht : (xInf.time : ℝ) < T) :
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
    let y : ∀ o, (full (Option.map σ o)).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full Pinf.times,
      (∀ a b : ℝ, Icc a b ⊆ Pinf.times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
          Pinf.times)).fDistanceWithin
          (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      (C.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∀ (C0 : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times),
        HEq C0 (C.restrictSourceSupport μ) →
        ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P),
        (∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat) →
        xInf ∉ smoothSet C0 ∅ hI hIn hcompat →
        Tendsto (fun k => curvatureRadius (S (σ k)) (x k) (t k)) atTop (𝓝 0) := by
  intro F μ sources domains P full y C hdist hy C0 heC0 hI hIn hcompat hstable hnot
  apply tendsto_zero_of_source_liminf_capture_subseq C
    (fun k z => curvatureRadius (S k) z.point z.time)
    (smoothSet C0 ∅ hI hIn hcompat) xInf hnot ?_ σ hσ
    (fun k => ⟨t k, x k⟩) hy
  intro κ hκ xs X hx hrad
  have hsm := isSmoothAt_reindex_of_original_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN κ hκ (fun k => (xs k).time) (fun k => (xs k).point) ht hrad
    C hdist ⟨hx.1, fun a b hab => hx.2 a b hab⟩ C0 heC0 hI hIn hcompat
  exact hstable κ hκ ⟨hsm, ht⟩

end RicciFlow.Bamler.Structure
