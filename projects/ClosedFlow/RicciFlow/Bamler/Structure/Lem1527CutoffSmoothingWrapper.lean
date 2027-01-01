/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffWrapper

/-! # The smoothing child of Lemma 15.27 from the proved limit smoothing step

Bamler III, arXiv:2009.03243v2, `Lem_eta_r_on_RR` (Lemma 15.27, TeX line 4952), proof of (b),
the smoothing step at TeX line 4980.

`Lem1527CutoffSmoothingStatement n` (`Lem1527EtaCutoff.lean`) has the conclusion of the proved
`thm1560CutoffSmoothing` (`Thm1560LimitCutoffWrapper.lean`) instantiated at the limit flow
`Pinf.flow`, except that the latter needs every regular point to lie strictly before the
greatest time `T`. This file freezes that missing input as the pole child
`Lem1527RegularBeforeTopStatement n` and proves
`lem1527CutoffSmoothing_of_regularBeforeTop`.

## The pole child, and why it carries the convergence data

The child keeps every binder of `Lem1527CutoffSmoothingStatement` that precedes the radius.
Without the convergence data it is false: the metric flow with one point in every slice over
`(-1, 0]`, with the Dirac conjugate heat flow, is `H`-concentrated, future continuous, has a
singleton slice at its greatest time `0`, and has a regular chart of dimension `0` through
every point (a `RegularChart` fixes no dimension), including the point at time `0`.

*Why true with the data.* A regular chart through a point at `T` is an open embedding of
`M' × I'` whose slice at `T` is injective into the singleton slice, so `M'` is a point and the
chart has dimension `0` (`dim_eq_zero_of_subsingleton_chartedSpace`). On a `0`-dimensional
chart the heat kernel is constant in time, so the conjugate heat kernels based on the chart
points are Diracs on the chart worldline, and the reproduction formula from the Dirac `ν_T`
makes `ν_t` a Dirac for `t` in the chart times below `T`. This contradicts the variance lower
bound `Var(ν_t) ≥ c(Y, n) (T - t) > 0` that the `n`-dimensional rows with `𝒩 ≥ -Y` pass to
their `𝔽`-limit (Bamler II, regular points of the limit have dimension `n`, Theorem 9.21).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

open Classical in
/-- **Child (pole): no regular point of the limit at the greatest time `T`** (Bamler III, proof
of Lemma 15.27(b), TeX line 4980; Bamler II, Theorem 9.21). In the setting of
`Lem1527CutoffSmoothingStatement`, every regular point of `Pinf.flow` has time `< T`. See the
module docstring for why it is true, and why the convergence data cannot be dropped. -/
def Lem1527RegularBeforeTopStatement (n : ℕ) [NeZero n] : Prop :=
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hfuture : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsFutureContinuous)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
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
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∀ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) → C1.times = Cρ.times →
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ →
          ∀ (_hI : ∀ o, (Pρ o).times.OrdConnected)
            (_hIn : ∀ o, (Pρ o).times.Nontrivial) (_hcompat : RegularPartsCompatible Pρ),
          ∀ x : Pinf.flow.regularPart, ((x : Pinf.flow.SpaceTime).time : ℝ) < T

/-- **The smoothing step of Lemma 15.27(b)** (Bamler III, TeX line 4980), over the pole child
`Lem1527RegularBeforeTopStatement`: `thm1560CutoffSmoothing` on the limit flow `Pinf.flow`. -/
theorem lem1527CutoffSmoothing_of_regularBeforeTop {n : ℕ} [NeZero n]
    (hpole : Lem1527RegularBeforeTopStatement.{u, v} n) :
    Lem1527CutoffSmoothingStatement.{u, v} n := by
  intro Cn
  obtain ⟨C₀, hC₀, hsmooth⟩ := thm1560CutoffSmoothing.{u} Cn
  refine ⟨C₀, hC₀, ?_⟩
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK
    T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hconv ρ hρ
    Pinf Cρ domainsρ Pρ C1 hC1 hC1t hconv1 hI hIn hcompat 𝓢 R hRc hRlip hRtime r hr
  exact hsmooth Pinf.flow (hI none) (hIn none) (hcompat none) T
    (hpole FInf νInf hfuture hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hconv ρ hρ C1 hC1 hC1t hconv1 hI hIn hcompat)
    R hRc hRlip hRtime r hr

end RicciFlow.Bamler.Structure
