/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RadiusZeroExtension
import RicciFlow.Bamler.Structure.OriginalSmoothRadiusZero
/-! # Boundary continuity for the original Ricci-flow radius
The original analytic hypotheses and stability of the SAME smooth locus turn
positive original-radius liminf into membership in that locus. Thus a radius
represented there by actual convergent source points extends continuously by
zero at every nonsmooth point strictly below the terminal time.
III arXiv2009.03243v2, the extension argument after `Cl_tdrrm_Q`, lines4835–4853.
The source representations and locus stability are explicit inputs; this is a
boundary construction engine, not a newly selected global radius or an assertion
at the terminal pole. The actual consumer derives representations from smooth
witnesses and universal original-radius convergence.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
private theorem point_heq {I : Option ℕ → Set ℝ}
    {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) {t t' : ∀ o, I o}
    {x : ∀ o, (F o).Slice (t o)} {x' : ∀ o, (F o).Slice (t' o)}
    (ht : t = t') (hx : HEq x x') :
    C.PointConvergesWithin t x J ↔ C.PointConvergesWithin t' x' J := by
  cases ht
  cases hx
  rfl
private theorem point_match_iff {I : Option ℕ → Set ℝ}
    {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (z : (F none).SpaceTime)
    (xs : ∀ k, (F (some k)).SpaceTime) :
    let X : ∀ o, (F o).SpaceTime := fun o => match o with
      | none => z | some k => xs k
    C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J ↔
      C.PointConvergesWithin (fun o => match o with | none => z.time | some k => (xs k).time)
        (fun o => match o with | none => z.point | some k => (xs k).point) J := by
  intro X
  apply point_heq
  · funext o
    cases o <;> rfl
  · apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl

private theorem support_spaceTime_projection
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow
      | some k => F k
    ∀ (C : Correspondence.{u, v} full A)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (κ : ℕ → ℕ) (z : Pinf.flow.SpaceTime)
        (xs : ∀ k, (P (some (κ k))).flow.SpaceTime) (J : Set ℝ),
        let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
          | none => z | some k => xs k
        let Y : ∀ o, (full (Option.map κ o)).SpaceTime := fun o => match o with
          | none => z | some k => ⟨(xs k).time, (xs k).point.val⟩
        (C0.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J ↔
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (Y o).time) (fun o => (Y o).point) J := by
  intro domains P full C C0 heC0 κ z xs J X Y
  have hp := sourceSupport_reindex_pointConvergesWithin_iff_of_heq
    Pinf F μ C C0 heC0 κ
    (fun o => match o with | none => z.time | some k => (xs k).time)
    z.point (fun k => (xs k).point) J
  exact (point_match_iff (C0.reindex (Option.map κ)) z xs).trans
    (hp.trans (point_match_iff (C.reindex (Option.map κ)) z
      (fun k => ⟨(xs k).time, (xs k).point.val⟩)).symm)
end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private theorem smooth_of_support_liminf :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (_ : Pinf.times.OrdConnected)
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
    (_ : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (_ : (xInf.time : ℝ) < T),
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
        ∀ (κ : ℕ → ℕ), StrictMono κ →
          ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
            let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
              | none => xInf | some k => xs k
            (C0.reindex (Option.map κ)).PointConvergesWithin
              (fun o => (X o).time) (fun o => (X o).point) ∅ →
            0 < liminf (fun k => curvatureRadius (S (κ k)) (xs k).point.val
              (xs k).time) atTop →
            IsSmoothAt (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
              (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
              (fun o => hcompat (Option.map κ o)) xInf := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf Pinf xInf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN ht
    F μ sources domains P full C hdist C0 heC0 hI hIn hcompat κ hκ xs X hx hrad
  have hfull := (support_spaceTime_projection Pinf F μ C C0 heC0 κ xInf xs ∅).mp hx
  have hsm := isSmoothAt_reindex_of_original_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN κ hκ (fun k => (xs k).time) (fun k => (xs k).point.val)
    ht hrad C hdist hfull C0 heC0 hI hIn hcompat
  exact hsm

open Classical in
/-- Actual original-radius representations and stable smoothness give boundary continuity. -/
theorem continuousAt_original_radius_zeroExtension_of_stable_smoothSet :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (_ : Pinf.times.OrdConnected)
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
    (_ : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (_ : (xInf.time : ℝ) < T),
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
        let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
        ∀ g : U → ℝ≥0∞,
          (∀ z : U, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend (P := P) z.val xs o).time)
              (fun o => (extend (P := P) z.val xs o).point) ∅ ∧
            Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
              atTop (𝓝 (g z))) →
          xInf ∉ smoothSet C0 ∅ hI hIn hcompat →
          ContinuousAt (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0) xInf := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf Pinf xInf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN ht
    F μ sources domains P full C hdist C0 heC0 hI hIn hcompat hstable U g hrep hnot
  have hcont := MetricFlowPair.continuousAt_zeroExtension_of_source_liminf
    C0 hiInf U g (fun k y => curvatureRadius (S k) y.point.val y.time) hrep xInf
    (fun h => hnot h.1)
  suffices hp : _ by
    have hc := hcont hp
    convert hc using 1
    funext z
    split_ifs <;> rfl
  intro κ hκ xs X hx hrad
  have hsm := smooth_of_support_liminf Pinf xInf hiInf hleftInf hHInf S hi hreg hleft
    hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN ht C hdist C0 heC0 hI hIn
    hcompat κ hκ xs hx hrad
  exact ⟨hstable κ hκ ⟨hsm, ht⟩, ht⟩
open Classical in
/-- The selected original radius extends continuously, using the SAME stable smooth locus. -/
theorem continuousOn_selected_original_radius_zeroExtension :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (_ : Pinf.times.OrdConnected)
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
        let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
        IsOpen U → ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ g : C(U, ℝ≥0∞),
          (∀ (z : U) (xs : ∀ k, (P (some (σ k))).flow.SpaceTime),
            (C0.reindex (Option.map σ)).PointConvergesWithin
              (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
              (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
              atTop (𝓝 (g z))) →
          ContinuousOn (fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0)
            {z | (z.time : ℝ) < T} := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf Pinf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN
    F μ sources domains P full C hdist C0 heC0 hI hIn hcompat hstable U hopen σ hσ g huniv
  have hrep (z : U) : ∃ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
      (C0.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
        (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ ∧
      Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (g z)) := by
    obtain ⟨w⟩ := isSmoothAt_comp_strictMono z.property.1 hσ
    exact ⟨w.point, w.converges, huniv z w.point w.converges⟩
  have hcont := MetricFlowPair.continuousOn_zeroExtension_of_source_liminf_subseq
    C0 hiInf U {z | (z.time : ℝ) < T} hopen g
    (fun k y => curvatureRadius (S k) y.point.val y.time) σ hσ hrep
  suffices hp : _ by
    have hc := hcont hp
    convert hc using 1
    funext z
    split_ifs <;> rfl
  intro z hz κ hκ xs X hx hrad
  have hsm := smooth_of_support_liminf Pinf z hiInf hleftInf hHInf S hi hreg hleft
    hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN hz C hdist C0 heC0 hI hIn
    hcompat κ hκ xs hx hrad
  exact ⟨hstable κ hκ ⟨hsm, hz⟩, hz⟩

open Classical in
/-- The same selected zero extension is the universal original-source limit at every past point. -/
theorem selected_original_radius_tendsto_zeroExtension :
    ∀ {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (_ : Pinf.times.OrdConnected)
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
        let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
        ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ g : C(U, ℝ≥0∞),
          (∀ (z : U) (xs : ∀ k, (P (some (σ k))).flow.SpaceTime),
            (C0.reindex (Option.map σ)).PointConvergesWithin
              (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).time)
              (fun o => (extend (P := fun o => P (Option.map σ o)) z.val xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
              atTop (𝓝 (g z))) →
            ∀ (z : Pinf.flow.SpaceTime), (z.time : ℝ) < T →
              ∀ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
                (C0.reindex (Option.map σ)).PointConvergesWithin
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).time)
                  (fun o => (extend (P := fun o => P (Option.map σ o)) z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (σ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (if hz : z ∈ U then g ⟨z, hz⟩ else 0)) := by
  intro n hn M htop hchart hman hT2 hcompact hconnected Iinf Pinf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist C0 heC0
    hI hIn hcompat hstable U σ hσ g hlim z hzt xs hx
  by_cases hz : z ∈ U
  · rw [dite_eq_left hz]
    exact hlim ⟨z, hz⟩ xs hx
  · rw [dite_eq_right hz]
    have hnot : z ∉ smoothSet C0 ∅ hI hIn hcompat := fun h => hz ⟨h, hzt⟩
    have hp := (support_spaceTime_projection Pinf F μ C C0 heC0 σ z xs ∅).mp hx
    exact curvatureRadius_tendsto_zero_of_original_subseq_of_stable_smoothSet
      Pinf z hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN σ hσ (fun k => (xs k).time) (fun k => (xs k).point.val)
      hzt C hdist hp C0 heC0 hI hIn hcompat hstable hnot

end RicciFlow.Bamler.Structure
