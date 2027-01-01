/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalKernelConvergenceSmoothness
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusSequence
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-! # Vanishing original curvature radii at singular limit points

III arXiv2009.03243v2, `Cl_rrm_conv_pt_a`. A positive extended radius limsup
supplies a subsequence with positive liminf; actual original convergence gives
smoothness and then regularity. The contrapositive gives the zero radius limit
at singular points along the original full sequence. Positive-dimensional
compact connected sources, the canonical conjugate-support target and the
strict-past domain remain explicit. This is not complete Section15 acceptance.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
private theorem terminalSingletonConjugate {I : Set ℝ} (P : MetricFlowPair.{u} I) {T : ℝ}
    (hT : IsGreatest P.times T) (hpoint : P.HasSingletonSlice T)
    (p : P.flow.Slice ⟨T, hT.1⟩) :
    P.conjugate = P.flow.conjugateHeatKernelOfGreatest hT p := by
  let : Subsingleton (P.flow.Slice ⟨T, hT.1⟩) := hpoint.choose_spec
  apply MetricFlow.ConjugateHeatFlow.eq_ofTerminal
  apply Subtype.ext
  ext s hs
  by_cases hp : p ∈ s
  · have he : s = univ := eq_univ_iff_forall.mpr fun x => (Subsingleton.elim p x) ▸ hp
    simp [he, diracProba]
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hp ((Subsingleton.elim x p) ▸ hx)
    simp [he, diracProba]
end Bamler.MetricFlowPair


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

/-- Original compact kernel convergence and positive radius liminf produce actual
smooth convergence on the canonical source-support correspondence. -/
theorem isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos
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
    (ht : (xInf.time : ℝ) < T)
    (hradius : 0 < liminf (fun k => curvatureRadius (S k) (x k) (t k)) atTop) :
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
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times,
        HEq C' (C.restrictSourceSupport μ) ∧
        ∃ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P), IsSmoothAt C' ∅ hI hIn hcompat xInf := by
  intro F μ sources domains P full y C hdist hy
  let top : ∀ o, IsGreatest (P o).times T :=
    fun o => match o with | none => hTInf | some k => hT k
  let pole : ∀ o, (full o).Slice ⟨T, (top o).1⟩ :=
    fun o => match o with | none => pInf | some k => p k
  have hconv : ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times)
      (fun _ => subset_rfl)
      (fullConjugate fun o => (full o).conjugateHeatKernelOfGreatest (top o) (pole o)) ∅ := by
    intro a b hab
    have hh := (C.restrictTime (inter_subset_left : Pinf.times ∩ Icc a b ⊆
      Pinf.times)).conjugateFlowConvergesWithin_of_tendsto
      (fun o => (full o).conjugateHeatKernelOfGreatest (top o) (pole o))
      (J := ∅) (by
        simpa only [Bamler.MetricFlowPair.terminalSingletonConjugate Pinf hTInf hpoint pInf]
          using hdist a b hab)
    simpa only [empty_inter] using hh
  exact isSmoothAt_of_original_kernelConvergence_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hanchor hincl
    pInf p hN t x ht hradius C hconv hy


private theorem positiveOriginalRadiusRegular
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (xInf :
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime)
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
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T)
    (hradius : 0 < liminf (fun k => curvatureRadius (S k) (x k) (t k)) atTop) :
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
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      xInf ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart := by
  intro F μ sources domains P full y C hdist hy
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨C0, heC0, hI, hIn, hcompat, hSmooth⟩ :=
    isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN t x ht hradius C hdist hy
  exact mem_regularPart_of_original_isSmoothAt hi hleft hf hK hT p Pinf hTInf
    subset_rfl hiInf hleftInf hHInf hpoint C hincl hdist C0 heC0 hI hIn hcompat
    xInf hSmooth ht

/-- Positive limsup of original curvature radii forces the actual strict-past limit point
to be regular. Smooth convergence is derived on a subsequence, not assumed. -/
theorem mem_regularPart_of_original_pointConverges_curvatureRadius_limsup_pos
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (xInf :
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime)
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
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T)
    (hpos : 0 < limsup (fun k => curvatureRadius (S k) (x k) (t k)) atTop) :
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
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      xInf ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart := by
  intro F μ sources domains P full y C hdist hy
  obtain ⟨κ, hκ, hlim⟩ := (MapClusterPt.limsup
    (u := fun k => curvatureRadius (S k) (x k) (t k)) (f := atTop)).tendsto_subseq
  have hrad : 0 < liminf (fun k => curvatureRadius (S (κ k)) (x (κ k)) (t (κ k))) atTop :=
    hlim.liminf_eq.symm ▸ hpos
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf
    | some k => sources (κ k)
  let fullκ : ∀ o, MetricFlow.{u} (Pκ o).times := fun o => match o with
    | none => Pinf.flow
    | some k => F (κ k)
  let Cκ : Correspondence.{u, v} fullκ Iinf := {
    Space := C.Space
    metric := C.metric
    times := fun o => C.times (o.map κ)
    subset_domain := by intro o; cases o <;> exact C.subset_domain _
    subset_ambient := fun o => C.subset_ambient (o.map κ)
    embedding := fun o => match o with
      | none => C.embedding none
      | some k => C.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact C.isometry_embedding _ }
  apply positiveOriginalRadiusRegular FInf νInf xInf hiInf hleftInf hHInf
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hreg (κ k))
    (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
    hTInf (fun k => hT (κ k)) hτ₀ hpoint (hκ.tendsto_atTop.eventually hanchor)
    (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab))
    pInf (fun k => p (κ k)) (hκ.tendsto_atTop.eventually hN)
    (fun k => t (κ k)) (fun k => x (κ k)) ht hrad Cκ
  · intro a b hab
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
  · have hh := hy.comp_strictMono hκ
    exact ⟨hh.1, fun a b hab => hh.2 a b hab⟩

/-- At an actual singular strict-past limit point, the radii of every converging original
point sequence tend to zero without passing to a further subsequence. -/
theorem curvatureRadius_tendsto_zero_of_original_pointConverges_not_mem_regularPart
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (xInf :
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime)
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
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T)
    (hsing : xInf ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart) :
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
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 0) := by
  intro F μ sources domains P full y C hdist hy
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  by_contra! hpos
  exact hsing (mem_regularPart_of_original_pointConverges_curvatureRadius_limsup_pos FInf νInf
    xInf hiInf hleftInf hHInf
    S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN t x ht hpos C hdist hy)
end RicciFlow.Bamler.Structure
