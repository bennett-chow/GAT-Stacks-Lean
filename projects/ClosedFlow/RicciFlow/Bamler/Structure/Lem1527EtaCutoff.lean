/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic
import RicciFlow.Bamler.Spacetime.SliceTopology

/-! # Bamler III Lemma 15.27: small radius volumes and the cutoffs `η_r`

Bamler III, arXiv:2009.03243v2, `Lem_eta_r_on_RR` (Lemma 15.27, TeX line 4952), in the
setting of `subsec_setup_limit`, under Assumption 15.6 (`Aspt_working_ass`) for a general
`Δ ∈ {1, 2, 3, 4}` (`CanonicalSplittingRegularity n Δ`).

The radius `r̃` of `Lem_tdrrm` (Lemma 15.16) is the radius `R` of the canonical source-cover
atlas `CanonicalOriginalRadiusSourceCoverAtlas`; the statement returns the same subsequence,
correspondence and radius together with (a) and (b), so consumers use one witness.

## Corrections against the printed statement (REVISE)

* (a) The printed hypothesis is only `-T ∈ I_∞`. The proof goes through Proposition 15.26,
  which needs `-T - ε² ∈ I_∞`; the constants `C(Y₀, τ₀, A, T, ε)` and `r̄` cannot see how close
  `-T` is to the initial time. We freeze (a) with the margin `T - Tm - ε² ∈ I_∞`.
* (b6) As printed ("either `inf I' = -∞` or `η_r = 0` near `inf I'`") it fails when
  `T_∞ < ∞`: for the constant sequence of a flat torus on `(-T_∞, 0]` the radius is `∞`, so
  `η_r ≡ 1`, and the worldlines reach back to `-T_∞ > -∞`. The true and used form is: if the
  maximal worldline starts strictly after some time of `I_∞`, then `η_r = 0` near its start.
* (b4) The printed proof uses `B(x', L) ⊂ P*(x_∞; L, -T)`; the correct radius is `L` plus the
  `W₁` distance of the base kernels of `x_∞` and `x'`, which is finite by `H`-concentration.

## Children

The parent `CanonicalSplittingRegularity.lem1527_eta_r_on_RR` is proved from Proposition 15.26
and Lemma 15.16 (inside the atlas) and two open named children, taken as hypotheses:
* `Lem159bSmallSliceVolumeStatement` (Lemma 15.9(b));
* `Lem1527CutoffSmoothingStatement` (the smoothing of `η̄(r̃ / r)` in the proof of (b)).
Two further named steps are proved here: `SliceVolumeFiniteSubadditivityStatement`
(`sliceVolume_finite_subadditive`) and `Lem1527WorldlineEntryStatement`
(`lem1527_worldline_entry`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold

/-- P-star slices are open in the regular-part slices (a copy of the private lemma of
`PStarSliceVolumeFiniteFamily`). -/
theorem isOpen_regular_slice_parabolicNeighborhood {I' : Set ℝ} (F : MetricFlow.{u} I')
    (hI : I'.OrdConnected) (hIn : I'.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.SpaceTime) (A m p : ℝ≥0) (hb : (x.time : ℝ) - m ∈ I') (t : ℝ) :
    let S := F.regularPartSpacetime hI hIn hc
    IsOpen (((↑) : S.slice t → F.regularPart) ⁻¹'
      (((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicNeighborhood x A m p hb)) := by
  intro S
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨_, ⟨φ, rfl⟩, ⟨q, ⟨s, hs⟩⟩, hq⟩ := S.exists_mem_range z.val
  have hst : s = t := (φ.toRegularPartChart.time_eq_of_apply_eq hq).symm.trans z.2
  subst s
  let f : φ.Carrier → S.slice t := S.chartSliceMap hs
  let U : Set φ.Carrier := {y | φ.toSpaceTime (y, ⟨t, hs.1⟩) ∈
    F.parabolicNeighborhood x A m p hb}
  have hU : IsOpen U :=
    (F.isOpen_parabolicNeighborhood_slice x A m p hb ⟨t, φ.times_subset hs.1⟩).preimage
      (φ.continuous_slice ⟨t, hs.1⟩)
  have hfq : f q = z := Subtype.ext hq
  have hqU : q ∈ U := by
    change (φ.toRegularPartChart (q, ⟨t, hs⟩)).val ∈
      F.parabolicNeighborhood x A m p hb
    simpa only [hq, mem_preimage] using hz
  refine mem_of_superset (((S.isOpenEmbedding_chartSliceMap hs).isOpenMap U hU).mem_nhds
    ⟨q, hqU, hfq⟩) ?_
  rintro w ⟨y, hy, rfl⟩
  exact hy

end Bamler.MetricFlow.SmoothConvergence

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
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

section Predicates

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **A smooth function on a Ricci flow spacetime with `|∇f| ≤ Cx` and `|∂_𝔱 f| ≤ Ct`**
(`f ∈ C^∞(𝓜)`, Bamler III (b3)). In every atlas chart `φ : M' × I' → 𝓜` and at every chart
point `p`: `f ∘ φ` is, near `p`, the restriction of a smooth function `w` of `(y, s)` (smooth up
to the boundary of `I'`); every globally smooth `g` that agrees with `f(φ(·, s))` near `y` has
`|∇g|_{g'_s}(y) ≤ Cx`; and every such local extension `w` has `|∂_s w(y, s)| ≤ Ct`. In a product
chart `∂_𝔱 = ∂_s`, so these are the spatial gradient and the time derivative of `f`. -/
def IsSmoothWithGradientTimeBounds (𝓢 : RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ)
    (Cx Ct : ℝ) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ p : φ.Carrier × φ.times,
    (∃ w : φ.Carrier × ℝ → ℝ, ∃ W ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w W ∧
      ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → w (q.1, q.2) = f (φ q)) ∧
    (∀ g : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ g →
      g =ᶠ[𝓝 p.1] (fun y => f (φ (y, p.2))) →
      _root_.Bamler.StdParabolic.funDerivNorm (φ.metric p.2) 1 g p.1 ≤ Cx) ∧
    ∀ w : φ.Carrier × ℝ → ℝ, ∀ W ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w W →
      (∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → w (q.1, q.2) = f (φ q)) →
      |deriv (fun s => w (p.1, s)) p.2| ≤ Ct

/-- **A maximal worldline** `γ : I' → 𝓜` (Bamler III (b6)): an integral curve of `∂_𝔱` on a
nonempty interval `W` that is not the restriction of an integral curve on a larger interval. -/
def IsMaximalWorldlineOn (𝓢 : RicciFlowSpacetime I 𝓜) (γ : ℝ → 𝓜) (W : Set ℝ) : Prop :=
  W.OrdConnected ∧ W.Nonempty ∧ 𝓢.IsWorldlineOn γ W ∧
    ∀ (γ' : ℝ → 𝓜) (W' : Set ℝ), W'.OrdConnected → W ⊆ W' → 𝓢.IsWorldlineOn γ' W' →
      EqOn γ' γ W → W' = W

end Predicates

/-! ## Children -/

/-- **Finite subadditivity of the slice volume over relatively open pieces.** If the
part of `S` in the slice `𝓜_t` is covered by finitely many sets that are open in `𝓜_t`, then
`|S|_{g_t} ≤ Σ_j |P_j|_{g_t}`. True: a packing piece `U_i` of `S` splits into the open sets
`U_i ∩ φ_i(·, t)⁻¹ P_j`, measure subadditivity in the chart, and for each `j` these pieces form
a packing of `P_j`. Proved: `sliceVolume_finite_subadditive`. -/
def SliceVolumeFiniteSubadditivityStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ)
    {ι : Type u} (c : Finset ι) (P : ι → Set 𝓜) (S : Set 𝓜),
    (∀ j ∈ c, IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' P j)) →
    S ∩ 𝓢.slice t ⊆ ⋃ j ∈ c, P j →
    𝓢.sliceVolume t S ≤ ∑ j ∈ c, 𝓢.sliceVolume t (P j)

open Classical in
/-- **Child: Bamler III Lemma 15.9(b)** (`Lem_limit_HK_bound_b`, TeX line 4639) on the selected
limit. For `x' ∈ P*(x_∞; A, -T)` and `r > 0` with `t' - r² > -T`, and every time `t`,
`|P*(x'; r) ∩ R*_t|_{g_t} ≤ C(Y₀, τ₀, A, T) rⁿ`. The constant is chosen before the flows.
Here `R*` is `smoothSet` of the canonical support correspondence of any subsequence, and the
original-flow data are those of `subsec_setup_limit`. True: it is the printed lemma for the
subsequence (itself a sequence as in `subsec_setup_limit`), whose proof passes the P-star volume
bound of Bamler I (Theorem 9.8) through smooth convergence on `R*`. -/
def Lem159bSmallSliceVolumeStatement (n : ℕ) [NeZero n] : Prop :=
  ∃ Cv : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) → ℝ, (∀ q, 0 ≤ Cv q) ∧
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
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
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
          ∀ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
          let x₀ : Pinf.flow.SpaceTime := ⟨⟨T, hTInf.1⟩, pInf⟩
          ∀ (A Tm : ℝ≥0) (hbase : T - (Tm : ℝ) ∈ Pinf.times) (x' : Pinf.flow.SpaceTime),
            x' ∈ Pinf.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
            ∀ (r : ℝ≥0) (hq : (x'.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times),
              0 < r → T - (Tm : ℝ) < (x'.time : ℝ) - (r ^ 2 : ℝ≥0) →
              ∀ t : ℝ, 𝓢.sliceVolume t {z | z.val ∈ smoothSet C1 ∅ hI hIn hcompat ∧
                  z.val ∈ Pinf.flow.parabolicNeighborhood x' r (r ^ 2) (r ^ 2) hq} ≤
                ENNReal.ofReal (Cv ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm)) * (r : ℝ) ^ n)

open Classical in
/-- **Child: the smoothing step in the proof of Lemma 15.27(b)** (TeX line 4980). Fix `η̄` with
`η̄ = 0` on `[0, 1.1]`, `η̄ = 1` on `[1.9, ∞]`, `|η̄'| ≤ 10`. On the regular part of the selected
limit, for a radius `R` that is continuous before the terminal time, `1`-Lipschitz on every
slice (Lemma 15.16(e)) and satisfies `|∂_𝔱 R²| ≤ Cn` along worldlines (Lemma 15.16(f)), a
smoothing of `η̄(R / r)` is a smooth `η : R → [0, 1]` with `R ≥ r` on `{η > 0}`, `η = 1` on
`{R ≥ 2r}`, `|∇η| ≤ C₀ / r` and `|∂_𝔱 η| ≤ C₀ / r²`, with `C₀` depending only on `Cn`.
True: `|∇ η̄(R/r)| ≤ 10 / r` (slice distance `≤` chart distance) and `|∂_𝔱 η̄(R/r)| ≤
10 Cn / (2.2 r²)` on `{R ≥ 1.1 r}`; mollify in charts and glue with a partition of unity on the
second countable regular part, with errors small compared with `r`. -/
def Lem1527CutoffSmoothingStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ Cn : ℝ≥0, ∃ C₀ : ℝ, 0 < C₀ ∧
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
          ∀ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
          ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
            ContinuousOn R {z | (z.time : ℝ) < T} →
            (∀ t : Pinf.times, (t : ℝ) < T → ∀ x y : Pinf.flow.Slice t,
              R (⟨t, x⟩ : Pinf.flow.SpaceTime) ≤ R (⟨t, y⟩ : Pinf.flow.SpaceTime) +
                edist x y) →
            (∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
              ∀ γ : ℝ → Pinf.flow.regularPart, 𝓢.IsWorldlineOn γ W →
                ∀ s t : W, R (γ s).val ^ (2 : ℕ) ≤
                  R (γ t).val ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) →
            ∀ r : ℝ, 0 < r → ∃ η : Pinf.flow.regularPart → ℝ,
              (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧
              (∀ z, 0 < η z → (z.val.time : ℝ) < T ∧ ENNReal.ofReal r ≤ R z.val) ∧
              (∀ z, (z.val.time : ℝ) < T → ENNReal.ofReal (2 * r) ≤ R z.val → η z = 1) ∧
              IsSmoothWithGradientTimeBounds 𝓢 η (C₀ / r) (C₀ / r ^ 2)

/-- **Worldlines entering through the small-radius region** (proved:
`lem1527_worldline_entry`; Lemma 15.27(b6), from
Lemma 15.16(g), TeX line 4752). Let every point `x` before `T` with `R(x) > 0` have an
extended open unscathed backward neighbourhood of size `R(x)`. If a maximal worldline `γ` on
`W` starts strictly after a time `s ∈ I`, then for every `r > 0` there is `δ > 0` with
`R(γ(t)) < r` for `t ∈ W`, `t < inf W + δ`, `t < T`. True: if `R(γ(t₀)) ≥ r` with
`t₀ < inf W + r²`, then `γ(t₀)` survives back to a time `u ∈ I` below `inf W`; gluing that
worldline to `γ` extends `γ`, contradicting maximality. -/
def Lem1527WorldlineEntryStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    (T : ℝ) (R : 𝓜 → ℝ≥0∞),
    (∀ x, 𝓢.time x < T → 0 < R x → ∃ Tstar : ℝ, 0 < Tstar ∧
      𝓢.IsExtendedOpenUnscathed x (R x) Tstar) →
    ∀ (γ : ℝ → 𝓜) (W : Set ℝ), IsMaximalWorldlineOn 𝓢 γ W →
      (∃ s ∈ I, ∀ w ∈ W, s < w) →
      ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ W, t < sInf W + δ →
        𝓢.time (γ t) < T → R (γ t) < ENNReal.ofReal r

/-! ## The frozen statement -/

open Classical in
/-- **Bamler III, Lemma 15.27** (`Lem_eta_r_on_RR`, arXiv:2009.03243v2, TeX line 4952), under
Assumption 15.6 for the parameter `Δ`, in the setting of `subsec_setup_limit`.

For the original sequence there are a subsequence `ρ`, its canonical support correspondence
`C1`, and the radius `R = r̃` of Lemma 15.16 (continuous before `T`, `R > 0` exactly on
`R* = smoothSet`, and the limit of the original curvature radii along every convergent
sequence), such that, with `x_∞ = ⟨T, pInf⟩` and `ℛ` the regular part:

(a) for `A, Tm ≥ 0`, `ε > 0` with `T - Tm - ε² ∈ I_∞` (REVISE: margin, see module doc) and
`0 < r ≤ r̄(Y₀, τ₀, A, Tm, ε)`, the set `E = {0 < R ≤ r} ∩ P*(x_∞; A, T - Tm) ∩ ℛ_{<T}` has
`∫_{I_∞} |E_t|_{g_t} dt ≤ C r^{Δ - ε}` and `|E_t|_{g_t} ≤ C r^{Δ - 2 - ε}` for every `t`, with
`C = C(Y₀, τ₀, A, Tm, ε)`;

(b) there are `η_r : ℛ → [0, 1]`, `r > 0`, with (b1) `R ≥ r` on `{η_r > 0}`, (b2) `η_r = 1`
on `{R ≥ 2r}`, (b3) `η_r` smooth with `|∇η_r| ≤ C₀ / r`, `|∂_𝔱 η_r| ≤ C₀ / r²` for one
constant `C₀` (chosen before all flows), (b4) `{η_r > 0} ∩ B(x', L)` relatively compact in
`R*_t`, (b5) `{η_r > 0} ∩ P*(x_∞; A, T - m) ∩ ℛ_t` relatively compact in `R*_t` for
`T - m ≤ t < T`, (b6) (REVISE) along a maximal worldline starting strictly after some time of
`I_∞`, `η_r = 0` near its initial time. -/
def Lem1527Statement (n Δ : ℕ) [NeZero n] : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
  ∃ rbar Cvol : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) → ℝ,
    (∀ q, 0 < rbar q ∧ 0 ≤ Cvol q) ∧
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
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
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
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∃ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) ∧ C1.times = Cρ.times ∧
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ ∧
          ∃ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          ∃ R : Pinf.flow.SpaceTime → ℝ≥0∞,
            ContinuousOn R {z | (z.time : ℝ) < T} ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (0 < R z ↔ z ∈ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (ρ k)).carrier) (x : ∀ k, M (ρ k)),
                Cρ.PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
            let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
            let x₀ : Pinf.flow.SpaceTime := ⟨⟨T, hTInf.1⟩, pInf⟩
            (∀ (A Tm : ℝ≥0) (ε : Ioi (0 : ℝ)),
              T - (Tm : ℝ) - (ε : ℝ) ^ 2 ∈ Pinf.times →
              ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
              ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ rbar ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), ε) →
                let E : Set Pinf.flow.regularPart := {z | (z.val.time : ℝ) < T ∧
                  0 < R z.val ∧ R z.val ≤ (r : ℝ≥0∞) ∧
                  z.val ∈ Pinf.flow.parabolicNeighborhood x₀ A Tm 0 hbase}
                (∫⁻ t in Pinf.times, 𝓢.sliceVolume t E) ≤
                    ENNReal.ofReal (Cvol ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), ε) *
                      (r : ℝ) ^ ((Δ : ℝ) - ε)) ∧
                  ∀ t : ℝ, 𝓢.sliceVolume t E ≤
                    ENNReal.ofReal (Cvol ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), ε) *
                      (r : ℝ) ^ ((Δ : ℝ) - 2 - ε))) ∧
            ∃ η : ℝ → Pinf.flow.regularPart → ℝ, ∀ r : ℝ, 0 < r →
              (∀ z, η r z ∈ Icc (0 : ℝ) 1) ∧
              (∀ z, 0 < η r z → (z.val.time : ℝ) < T ∧ ENNReal.ofReal r ≤ R z.val) ∧
              (∀ z, (z.val.time : ℝ) < T → ENNReal.ofReal (2 * r) ≤ R z.val → η r z = 1) ∧
              IsSmoothWithGradientTimeBounds 𝓢 (η r) (C₀ / r) (C₀ / r ^ 2) ∧
              (∀ t : Pinf.times, (t : ℝ) < T → ∀ (x' : Pinf.flow.Slice t) (L : ℝ≥0),
                ∃ K : Set (𝓢.slice t), IsCompact K ∧
                  (∀ z ∈ K, ENNReal.ofReal r ≤ R z.val.val) ∧
                  {z : 𝓢.slice t | 0 < η r z.val ∧ z.val.val ∈
                    Pinf.flow.parabolicNeighborhood ⟨t, x'⟩ L 0 0 (by simp)} ⊆ K) ∧
              (∀ (A m : ℝ≥0) (hb : T - (m : ℝ) ∈ Pinf.times) (t : ℝ),
                T - (m : ℝ) ≤ t → t < T →
                ∃ K : Set (𝓢.slice t), IsCompact K ∧
                  (∀ z ∈ K, ENNReal.ofReal r ≤ R z.val.val) ∧
                  {z : 𝓢.slice t | 0 < η r z.val ∧
                    z.val.val ∈ Pinf.flow.parabolicNeighborhood x₀ A m 0 hb} ⊆ K) ∧
              ∀ (γ : ℝ → Pinf.flow.regularPart) (W : Set ℝ), IsMaximalWorldlineOn 𝓢 γ W →
                (∃ s ∈ Pinf.times, ∀ w ∈ W, s < w) →
                ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ W, t < sInf W + δ → η r (γ t) = 0

/-! ## Proofs -/

/-- **Finite subadditivity of the slice volume over relatively open pieces** (the child
`SliceVolumeFiniteSubadditivityStatement`, proved). -/
theorem sliceVolume_finite_subadditive : SliceVolumeFiniteSubadditivityStatement.{u} := by
  classical
  intro I 𝓜 _ 𝓢 t ι c P S hP hS
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hUS => iSup_le fun hd => ?_
  let V : ι → ∀ i, Set (φ i).Carrier := fun j i =>
    U i ∩ 𝓢.chartSliceMap (ht i) ⁻¹' (((↑) : 𝓢.slice t → 𝓜) ⁻¹' P j)
  have hcov : ∀ i, U i ⊆ ⋃ j ∈ c, V j i := by
    intro i y hy
    have hx : (φ i) (y, ⟨t, ht i⟩) ∈ S ∩ 𝓢.slice t :=
      ⟨hUS i ⟨y, hy, ht i, rfl⟩, 𝓢.time_chart_apply _ _⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion₂.mpr ⟨j, hj, hy, hxj⟩
  refine (Finset.sum_le_sum fun i _ =>
    (measure_mono (hcov i)).trans (measure_biUnion_finset_le c _)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  refine le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
    (le_iSup_of_le (V j) (le_iSup_of_le (fun i => (hU i).inter ((hP j hj).preimage
      (𝓢.isOpenEmbedding_chartSliceMap (ht i)).continuous)) (le_iSup_of_le ?_
        (le_iSup_of_le ?_ le_rfl)))))))
  · rintro i x ⟨y, hy, _, rfl⟩
    exact hy.2
  · intro i l hil
    refine (hd hil).mono ?_ ?_ <;>
    · rintro x ⟨y, hy, h, e⟩
      exact ⟨y, hy.1, h, e⟩

private theorem rpow_mul_pow_eq {r : ℝ} (hr : 0 < r) (n k : ℕ) (e a : ℝ)
    (he : e + n + k = a) : r ^ e * (r ^ n * r ^ k) = r ^ a := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_natCast r k, ← Real.rpow_add hr,
    ← Real.rpow_add hr, ← add_assoc, he]

section Worldlines

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

open Classical in
/-- Two worldlines glued at a time `j` form a worldline on the union of their intervals, given
a chart representation of the glued curve at `j`. -/
private theorem isWorldlineOn_piecewise {γ₁ γ₂ : ℝ → 𝓜} {A B : Set ℝ} (j : ℝ)
    (h₁ : 𝓢.IsWorldlineOn γ₁ A) (h₂ : 𝓢.IsWorldlineOn γ₂ B)
    (hA : ∀ r ∈ A ∪ B, r < j → r ∈ A) (hB : ∀ r ∈ A ∪ B, j < r → r ∈ B)
    (hj : j ∈ A ∪ B → ∃ φ ∈ 𝓢.atlas, ∃ y : φ.Carrier, ∀ᶠ r in 𝓝[A ∪ B] j,
      ∃ hr : r ∈ φ.times, (if r < j then γ₁ r else γ₂ r) = φ (y, ⟨r, hr⟩)) :
    𝓢.IsWorldlineOn (fun r => if r < j then γ₁ r else γ₂ r) (A ∪ B) := by
  intro s₀ hs₀
  rcases lt_trichotomy s₀ j with hlt | rfl | hgt
  · obtain ⟨φ, hφ, y, hy⟩ := h₁ s₀ (hA s₀ hs₀ hlt)
    refine ⟨φ, hφ, y, ?_⟩
    rw [eventually_nhdsWithin_iff] at hy ⊢
    filter_upwards [hy, Iio_mem_nhds hlt] with r hr hrj hrAB
    have hrj : r < j := hrj
    obtain ⟨hr', e⟩ := hr (hA r hrAB hrj)
    exact ⟨hr', by simp only [hrj, ↓reduceIte]; exact e⟩
  · exact hj hs₀
  · obtain ⟨φ, hφ, y, hy⟩ := h₂ s₀ (hB s₀ hs₀ hgt)
    refine ⟨φ, hφ, y, ?_⟩
    rw [eventually_nhdsWithin_iff] at hy ⊢
    filter_upwards [hy, Ioi_mem_nhds hgt] with r hr hrj hrAB
    have hrj : j < r := hrj
    obtain ⟨hr', e⟩ := hr (hB r hrAB hrj)
    exact ⟨hr', by simp only [not_lt.mpr (le_of_lt hrj), ↓reduceIte]; exact e⟩

/-- An interval ending at a point of `W`, and lying below `W`, extends `W` to an interval. -/
private theorem ordConnected_Icc_union {W : Set ℝ} (hW : W.OrdConnected) {v t : ℝ}
    (ht : t ∈ W) (hv : ∀ w ∈ W, v ≤ w) : (Icc v t ∪ W).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  by_cases hzt : z ≤ t
  · have hvx : v ≤ x := by
      rcases hx with hx | hx
      · exact hx.1
      · exact hv x hx
    exact Or.inl ⟨hvx.trans hz.1, hzt⟩
  · rw [not_le] at hzt
    have hyW : y ∈ W := by
      rcases hy with hy | hy
      · exact absurd (hzt.trans_le hz.2) (not_lt.mpr hy.2)
      · exact hy
    exact Or.inr (hW.out ht hyW ⟨hzt.le, hz.2⟩)

end Worldlines

open Classical in
/-- **The worldline child, proved** (`Lem1527WorldlineEntryStatement`). -/
theorem lem1527_worldline_entry : Lem1527WorldlineEntryStatement.{u} := by
  classical
  intro I 𝓜 _ 𝓢 T R hunsc γ W hmax hbelow r hr
  obtain ⟨hWc, hWne, hγ, hmaxi⟩ := hmax
  obtain ⟨s, hsI, hsW⟩ := hbelow
  have hbdd : BddBelow W := ⟨s, fun w hw => (hsW w hw).le⟩
  have haw : ∀ w ∈ W, sInf W ≤ w := fun w hw => csInf_le hbdd hw
  have hWI : W ⊆ I := hγ.subset_interval
  have hIoc : ∀ w ∈ W, Ioc (sInf W) w ⊆ W := by
    intro w hw x hxw
    obtain ⟨w', hw', hw'x⟩ := exists_lt_of_csInf_lt hWne hxw.1
    exact hWc.out hw' hw ⟨hw'x.le, hxw.2⟩
  refine ⟨r ^ 2, by positivity, fun t ht hlt htT => ?_⟩
  by_contra hRr
  rw [not_lt] at hRr
  have hx : 𝓢.time (γ t) = t := hγ.time_eq ht
  have hRpos : 0 < R (γ t) := (ENNReal.ofReal_pos.mpr hr).trans_le hRr
  have hat : sInf W ≤ t := haw t ht
  rcases hat.lt_or_eq with hat | hat
  · -- the radius lets `γ(t)` survive back below the start of `W`
    obtain ⟨Tstar, hTs, hun⟩ := hunsc (γ t) htT hRpos
    let u := max s ((t - r ^ 2 + sInf W) / 2)
    have huW : ∀ w ∈ W, u < w := by
      intro w hw
      rcases max_cases s ((t - r ^ 2 + sInf W) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩
      · change max s ((t - r ^ 2 + sInf W) / 2) < w
        rw [h1]
        exact hsW w hw
      · change max s ((t - r ^ 2 + sInf W) / 2) < w
        rw [h1]
        linarith [haw w hw]
    have hut : u < t := huW t ht
    have htu : t - u < r ^ 2 := by
      have : (t - r ^ 2 + sInf W) / 2 ≤ u := le_max_right _ _
      linarith
    have huI : u ∈ I := 𝓢.ordConnected.out hsI (hWI ht) ⟨le_max_left _ _, hut.le⟩
    have hsurv : u ∈ 𝓢.survivalTimes (γ t) := by
      refine hun.2 (γ t) rfl (by rw [𝓢.sliceEDist_self rfl]; exact hRpos) u huI ?_ ?_
      · rw [hx]
        calc ENNReal.ofReal (t - u) < ENNReal.ofReal (r ^ 2) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr htu
          _ = ENNReal.ofReal r ^ 2 := ENNReal.ofReal_pow hr.le 2
          _ ≤ R (γ t) ^ 2 := pow_le_pow_left₀ zero_le hRr 2
      · rw [hx]
        linarith
    obtain ⟨_, γ₂, hγ₂, hγ₂t, -⟩ := hsurv
    rw [hx, uIcc_of_ge hut.le] at hγ₂
    rw [hx] at hγ₂t
    have heq : EqOn γ₂ γ (W ∩ Icc u t) :=
      RicciFlowSpacetime.IsWorldlineOn.eqOn (hWc.inter ordConnected_Icc).isPreconnected
        (hγ₂.mono inter_subset_right) (hγ.mono inter_subset_left)
        ⟨ht, hut.le, le_rfl⟩ hγ₂t
    let j := (sInf W + t) / 2
    have haj : sInf W < j := by change sInf W < (sInf W + t) / 2; linarith
    have hjt : j < t := by change (sInf W + t) / 2 < t; linarith
    have hglue := isWorldlineOn_piecewise (𝓢 := 𝓢) (A := Icc u t) (B := W) j hγ₂ hγ ?_ ?_ ?_
    · have hEq : EqOn (fun r => if r < j then γ₂ r else γ r) γ W := by
        intro w hw
        by_cases hwj : w < j
        · simp only [hwj, ↓reduceIte]
          exact heq ⟨hw, (huW w hw).le, hwj.le.trans hjt.le⟩
        · simp only [hwj, ↓reduceIte]
      have hW' := hmaxi _ _ (ordConnected_Icc_union hWc ht fun w hw => (huW w hw).le)
        subset_union_right hglue hEq
      have huW' : u ∈ W := hW' ▸ Or.inl ⟨le_rfl, hut.le⟩
      exact lt_irrefl u (huW u huW')
    · intro q hq hqj
      rcases hq with hq | hq
      · exact hq
      · exact ⟨(huW q hq).le, hqj.le.trans hjt.le⟩
    · intro q hq hjq
      rcases hq with hq | hq
      · exact hIoc t ht ⟨haj.trans hjq, hq.2⟩
      · exact hq
    · intro _
      obtain ⟨φ, hφ, y, hy⟩ := hγ j (hIoc t ht ⟨haj, hjt.le⟩)
      refine ⟨φ, hφ, y, ?_⟩
      rw [eventually_nhdsWithin_iff] at hy ⊢
      filter_upwards [hy, Ioo_mem_nhds haj hjt] with q hq hqI _
      have hqW : q ∈ W := hIoc t ht ⟨hqI.1, hqI.2.le⟩
      obtain ⟨hq', e⟩ := hq hqW
      refine ⟨hq', ?_⟩
      by_cases hqj : q < j
      · simp only [hqj, ↓reduceIte]
        rw [heq ⟨hqW, (huW q hqW).le, hqI.2.le⟩, e]
      · simp only [hqj, ↓reduceIte]
        exact e
  · -- `W` starts at `t`: a chart at `t` extends `γ` backwards
    obtain ⟨φ, hφ, y, hy⟩ := hγ t ht
    obtain ⟨htφ, -⟩ := hy.self_of_nhdsWithin ht
    obtain ⟨O, hO, htO, hOI⟩ := mem_nhdsWithin.mp (φ.times_mem_nhdsWithin t htφ)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t htO
    have hst : s < t := hsW t ht
    let u := max s (t - ε / 2)
    have hut : u < t := max_lt hst (by linarith)
    have hIcc : Icc u t ⊆ φ.times := by
      intro q hq
      refine hOI ⟨hball ?_, 𝓢.ordConnected.out hsI (hWI ht) ⟨(le_max_left _ _).trans hq.1, hq.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right s (t - ε / 2), hq.1, hq.2]
    let γ₁ : ℝ → 𝓜 := fun q => if hq : q ∈ φ.times then φ (y, ⟨q, hq⟩) else γ q
    have hγ₁ : 𝓢.IsWorldlineOn γ₁ (Icc u t) := by
      intro s₀ _
      refine ⟨φ, hφ, y, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨hIcc hq, by simp only [γ₁, hIcc hq, ↓reduceDIte]⟩
    have huW : ∀ w ∈ W, u < w := fun w hw => hut.trans_le (hat ▸ haw w hw)
    have hglue := isWorldlineOn_piecewise (𝓢 := 𝓢) (A := Icc u t) (B := W) t hγ₁ hγ ?_ ?_ ?_
    · have hEq : EqOn (fun r => if r < t then γ₁ r else γ r) γ W := by
        intro w hw
        simp only [not_lt.mpr (hat ▸ haw w hw : t ≤ w), ↓reduceIte]
      have hW' := hmaxi _ _ (ordConnected_Icc_union hWc ht fun w hw => (huW w hw).le)
        subset_union_right hglue hEq
      have huW' : u ∈ W := hW' ▸ Or.inl ⟨le_rfl, hut.le⟩
      exact lt_irrefl u (huW u huW')
    · intro q hq hqt
      rcases hq with hq | hq
      · exact hq
      · exact absurd (hat ▸ haw q hq) (not_le.mpr hqt)
    · intro q hq htq
      rcases hq with hq | hq
      · exact absurd hq.2 (not_le.mpr htq)
      · exact hq
    · intro _
      refine ⟨φ, hφ, y, ?_⟩
      rw [eventually_nhdsWithin_iff] at hy ⊢
      filter_upwards [hy] with q hq hqAB
      by_cases hqt : q < t
      · have hqA : q ∈ Icc u t := by
          rcases hqAB with hqA | hqW
          · exact hqA
          · exact absurd (hat ▸ haw q hqW) (not_le.mpr hqt)
        exact ⟨hIcc hqA, by simp only [hqt, ↓reduceIte, γ₁, hIcc hqA, ↓reduceDIte]⟩
      · have hqW : q ∈ W := by
          rcases hqAB with hqA | hqW
          · exact (le_antisymm hqA.2 (not_lt.mp hqt)) ▸ ht
          · exact hqW
        obtain ⟨hq', e⟩ := hq hqW
        exact ⟨hq', by simp only [hqt, ↓reduceIte]; exact e⟩

/-- **Bamler III Lemma 15.27** (`Lem_eta_r_on_RR`, TeX line 4952), under Assumption 15.6 for
`Δ ∈ {1, 2, 3, 4}`, proved from Proposition 15.26 (in the source-cover atlas) and the named
children Lemma 15.9(b) and the smoothing step; the worldline step is
 and the volume subadditivity is . -/
theorem CanonicalSplittingRegularity.lem1527_eta_r_on_RR {n Δ : ℕ} [NeZero n]
    (h : CanonicalSplittingRegularity.{u} n Δ) (hΔ : Δ ∈ Icc 1 4)
    (hvol : Lem159bSmallSliceVolumeStatement.{u, v} n)
    (hcut : Lem1527CutoffSmoothingStatement.{u, v} n) :
    Lem1527Statement.{u, v} n Δ := by
  classical
  obtain ⟨r₀, C₀, hpos, hatlas⟩ :=
    h.exists_canonical_original_radius_source_cover_atlas.{u, v} hΔ
  obtain ⟨Cv, hCv, hvol⟩ := hvol
  let Cn : ℝ≥0 := ⟨2 * ((n : ℝ) ^ 2 + 1), by positivity⟩
  obtain ⟨Ccut, hCcut, hcut⟩ := hcut Cn
  let shift : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) →
      (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) :=
    fun q => (q.1, (q.2.1.1, q.2.1.2 + ⟨(q.2.2 : ℝ) ^ 2 / 4, by positivity⟩))
  refine ⟨Ccut, hCcut, fun q => min (r₀ q) ((q.2.2 : ℝ) / 4),
    fun q => 2 * C₀ q * Cv (shift q),
    fun q => ⟨lt_min (hpos q).1.1 (div_pos q.2.2.2 (by norm_num)),
      mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hpos q).2.le)) (hCv _)⟩, ?_⟩
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf
    K hK T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
      hlim, hfull, hslice, hworldR, hgeom, hcompact, hcov, hatl⟩ :=
    hatlas FInf νInf hfuture hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  obtain ⟨_C', _hS', _hiff, _ι, _hι, _Q, hUopen, -⟩ := hatl
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hp, hfull, ?_⟩
  intro 𝓢 x₀
  refine ⟨?_, ?_⟩
  · intro A Tm ε hmarg hbase r hr0 hrle E
    have hε : 0 < (ε : ℝ) := ε.2
    have hr : 0 < (r : ℝ) := hr0
    have hrr₀ : (r : ℝ) ≤ r₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) := hrle.trans (min_le_left _ _)
    have hrε : (r : ℝ) ≤ (ε : ℝ) / 4 := hrle.trans (min_le_right _ _)
    have hC₀ : 0 ≤ C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) :=
      zero_le_one.trans (hpos ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)).2.le
    obtain ⟨c, hcV, hcard, hcover⟩ := hcov A Tm ε hmarg r ⟨hr, hrr₀⟩ hbase
    let Tm' : ℝ≥0 := Tm + ⟨(ε : ℝ) ^ 2 / 4, by positivity⟩
    have hTm' : (Tm' : ℝ) = Tm + (ε : ℝ) ^ 2 / 4 := rfl
    have hsq : (((r ^ 2 : ℝ≥0)) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
    have hr2 : (r : ℝ) ^ 2 < (ε : ℝ) ^ 2 / 4 := by nlinarith
    have hTle : ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) ≤ T := fun z => hTInf.2 z.time.2
    have hbase' : T - (Tm' : ℝ) ∈ Pinf.times := by
      refine hiInf.out hmarg hTInf.1 ⟨?_, ?_⟩ <;> rw [hTm'] <;>
        nlinarith [sq_nonneg (ε : ℝ), Tm.coe_nonneg]
    let piece : Pinf.flow.SpaceTime → Set Pinf.flow.regularPart := fun z =>
      if hz : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times then
        {w | (w.val.time : ℝ) < T ∧ w.val ∈ smoothSet C1 ∅ hI hIn hc ∧
          w.val ∈ Pinf.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hz}
      else ∅
    have hcen : ∀ z ∈ c, T - (Tm' : ℝ) < (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∧
        ∃ hzq : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
          z ∈ Pinf.flow.parabolicNeighborhood x₀ A Tm' 0 hbase' ∧
          piece z = {w | (w.val.time : ℝ) < T ∧ w.val ∈ smoothSet C1 ∅ hI hIn hc ∧
            w.val ∈ Pinf.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hzq} := by
      intro z hz
      have hzV := hcV (Finset.mem_coe.mpr hz)
      obtain ⟨hzl, -, -⟩ := hzV.2
      have hzl' : T - (Tm : ℝ) ≤ z.time := hzl
      have hlt : T - (Tm' : ℝ) < (z.time : ℝ) - (r ^ 2 : ℝ≥0) := by
        rw [hTm', hsq]; linarith
      have hzq : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times :=
        hiInf.out hbase' hTInf.1 ⟨hlt.le, by have := hTle z; rw [hsq]; nlinarith⟩
      refine ⟨hlt, hzq, parabolicNeighborhood_mono _ _ le_rfl
        le_self_add le_rfl hbase hbase' hzV.2, dite_eq_left hzq⟩
    let B : ℝ := Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) * (r : ℝ) ^ n
    have hB : 0 ≤ B := mul_nonneg (hCv _) (pow_nonneg hr.le n)
    have hpiece : ∀ z ∈ c, ∀ t : ℝ, 𝓢.sliceVolume t (piece z) ≤
        (Icc ((z.time : ℝ) - (r : ℝ) ^ 2) ((z.time : ℝ) + (r : ℝ) ^ 2)).indicator
          (fun _ => ENNReal.ofReal B) t := by
      intro z hz t
      obtain ⟨hlt, hzq, hzP, hpz⟩ := hcen z hz
      by_cases ht : t ∈ Icc ((z.time : ℝ) - (r : ℝ) ^ 2) ((z.time : ℝ) + (r : ℝ) ^ 2)
      · rw [indicator_of_mem ht, hpz]
        refine le_trans (RicciFlowSpacetime.sliceVolume_mono ?_) (hvol FInf νInf hfuture hiInf
          hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀
          hpoint hanchor hincl pInf p hN C hdist ρ hρ C1 heC1 htC1 hconv hI hIn hc
          A Tm' hbase' z hzP r hzq hr0 hlt t)
        exact fun w hw => ⟨hw.2.1, hw.2.2⟩
      · rw [indicator_of_notMem ht]
        have h0 := sliceVolume_finite_subadditive 𝓢 t (∅ : Finset Pinf.flow.SpaceTime)
          (fun _ => ∅) (piece z) (by simp) ?_
        · simpa using h0
        · rintro w ⟨hw, hwt⟩
          exfalso
          apply ht
          rw [hpz] at hw
          obtain ⟨-, -, hy, hu, -⟩ := hw
          have hwt' : (w.val.time : ℝ) = t := hwt
          have hy' : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ w.val.time := hy
          rw [hsq] at hy' hu
          exact ⟨hwt' ▸ hy', hwt' ▸ hu⟩
    have hopen : ∀ t, ∀ z ∈ c,
        IsOpen (((↑) : 𝓢.slice t → Pinf.flow.regularPart) ⁻¹' piece z) := by
      intro t z hz
      obtain ⟨-, hzq, -, hpz⟩ := hcen z hz
      have h1 : IsOpen {w : 𝓢.slice t | (w.val.val : Pinf.flow.SpaceTime) ∈
          smoothSet C1 ∅ hI hIn hc ∩ {x | (x.time : ℝ) < T}} :=
        hUopen.preimage (continuous_subtype_val.comp continuous_subtype_val)
      have h2 := isOpen_regular_slice_parabolicNeighborhood Pinf.flow (hI none) (hIn none)
        (hc none) z r (r ^ 2) (r ^ 2) hzq t
      convert h1.inter h2 using 1
      ext w
      rw [hpz]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have hEcov : ∀ t, E ∩ 𝓢.slice t ⊆ ⋃ z ∈ c, piece z := by
      rintro t w ⟨⟨hwT, hwpos, hwr, hwP⟩, -⟩
      obtain ⟨z, hz, hzq, hwz⟩ := hcover w.val ⟨⟨hwT, hwr⟩, hwP⟩
      refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      obtain ⟨-, _hzq', -, hpz⟩ := hcen z hz
      rw [hpz]
      exact ⟨hwT, (hp w.val hwT).mp hwpos, hwz⟩
    have hsum : ∀ t, 𝓢.sliceVolume t E ≤ ∑ z ∈ c,
        (Icc ((z.time : ℝ) - (r : ℝ) ^ 2) ((z.time : ℝ) + (r : ℝ) ^ 2)).indicator
          (fun _ => ENNReal.ofReal B) t := fun t =>
      (sliceVolume_finite_subadditive 𝓢 t c piece E (hopen t) (hEcov t)).trans
        (Finset.sum_le_sum fun z hz => hpiece z hz t)
    let e : ℝ := -(n : ℝ) - 2 + (Δ : ℝ) - (ε : ℝ)
    have hcard' : (c.card : ℝ) ≤ C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * (r : ℝ) ^ e := hcard
    constructor
    · refine (lintegral_mono hsum).trans ((setLIntegral_le_lintegral _ _).trans ?_)
      rw [lintegral_finsetSum _ fun z _ => measurable_const.indicator measurableSet_Icc]
      have hterm : ∀ z ∈ c, (∫⁻ t, (Icc ((z.time : ℝ) - (r : ℝ) ^ 2)
          ((z.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ => ENNReal.ofReal B) t) =
          ENNReal.ofReal (B * (2 * (r : ℝ) ^ 2)) := by
        intro z _
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul hB]
        congr 2
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (c.card : ℝ) * (B * (2 * (r : ℝ) ^ 2))
          ≤ C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * (r : ℝ) ^ e * (B * (2 * (r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 2 * C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
            ((r : ℝ) ^ e * ((r : ℝ) ^ n * (r : ℝ) ^ 2)) := by ring
        _ = 2 * C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
            (r : ℝ) ^ ((Δ : ℝ) - ε) := by
          rw [rpow_mul_pow_eq hr n 2 e ((Δ : ℝ) - ε) (by simp only [e]; push_cast; ring)]
    · intro t
      refine (hsum t).trans ((Finset.sum_le_sum fun z _ => indicator_le_self _ _ t).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hX : 0 ≤ C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
          (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) :=
        mul_nonneg (mul_nonneg hC₀ (hCv _)) (Real.rpow_nonneg hr.le _)
      calc (c.card : ℝ) * B ≤ C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * (r : ℝ) ^ e * B :=
            mul_le_mul_of_nonneg_right hcard' hB
        _ = C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
            ((r : ℝ) ^ e * ((r : ℝ) ^ n * (r : ℝ) ^ 0)) := by simp only [B]; ring
        _ = C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
            (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) := by
          rw [rpow_mul_pow_eq hr n 0 e ((Δ : ℝ) - 2 - ε) (by simp only [e]; push_cast; ring)]
        _ ≤ 2 * C₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε) * Cv (shift ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ε)) *
            (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) := by linarith
  · have hcut' := hcut FInf νInf hfuture hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT
      hτ₀ hpoint hanchor hincl pInf p hN C hdist ρ hρ C1 heC1 htC1 hconv hI hIn hc R hcont
      (fun t ht x y => ((hslice t ht).1 x y).1) (fun hW hWT γ hγ => (hworldR hW hWT γ hγ).1)
    choose! η hη using hcut'
    refine ⟨η, fun r hr => ?_⟩
    obtain ⟨h01, hb1, hb2, hsm⟩ := hη r hr
    have hRc : ∀ t : ℝ, t < T → Continuous (fun z : 𝓢.slice t => R z.val.val) := by
      intro t ht
      refine hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) ?_
      intro z
      have hz : ((z.val.val.time : ℝ)) = t := z.2
      change ((z.val.val.time : ℝ)) < T
      rw [hz]
      exact ht
    have hb5 : ∀ (A m : ℝ≥0) (hb : T - (m : ℝ) ∈ Pinf.times) (t : ℝ),
        T - (m : ℝ) ≤ t → t < T →
        ∃ K : Set (𝓢.slice t), IsCompact K ∧ (∀ z ∈ K, ENNReal.ofReal r ≤ R z.val.val) ∧
          {z : 𝓢.slice t | 0 < η r z.val ∧
            z.val.val ∈ Pinf.flow.parabolicNeighborhood x₀ A m 0 hb} ⊆ K := by
      intro A m hb t ht1 ht2
      let θ : ℝ≥0 := ⟨r / 2, by positivity⟩
      have hθ : 0 < θ := by
        change (0 : ℝ) < r / 2
        positivity
      obtain ⟨-, hK⟩ := hcompact A m θ hθ hb t ht1 ht2
      refine ⟨closure {z : 𝓢.slice t | 0 < η r z.val ∧
        z.val.val ∈ Pinf.flow.parabolicNeighborhood x₀ A m 0 hb}, ?_, ?_, subset_closure⟩
      · refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
        intro z hz
        refine ⟨?_, hz.2, z.2⟩
        have hlt : ENNReal.ofReal (θ : ℝ) < ENNReal.ofReal r :=
          (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by change r / 2 < r; linarith)
        exact hlt.trans_le (hb1 _ hz.1).2
      · intro z hz
        exact closure_minimal (fun w hw => (hb1 _ hw.1).2)
          (isClosed_le continuous_const (hRc t ht2)) hz
    have hb4 : ∀ t : Pinf.times, (t : ℝ) < T → ∀ (x' : Pinf.flow.Slice t) (L : ℝ≥0),
        ∃ K : Set (𝓢.slice t), IsCompact K ∧ (∀ z ∈ K, ENNReal.ofReal r ≤ R z.val.val) ∧
          {z : 𝓢.slice t | 0 < η r z.val ∧ z.val.val ∈
            Pinf.flow.parabolicNeighborhood ⟨t, x'⟩ L 0 0 (by simp)} ⊆ K := by
      intro t ht x' L
      let m : ℝ≥0 := ⟨T - t, sub_nonneg.mpr (hTInf.2 t.2)⟩
      have hm : T - (m : ℝ) = t := by
        change T - (T - t) = t
        ring
      have hb : T - (m : ℝ) ∈ Pinf.times := hm ▸ t.2
      have hy : (⟨T - (m : ℝ), hb⟩ : Pinf.times) ≤ t := le_of_eq (Subtype.ext hm)
      have hTm : (⟨T - (m : ℝ), hb⟩ : Pinf.times) ≤ x₀.time :=
        show T - (m : ℝ) ≤ T from sub_le_self _ m.coe_nonneg
      have hne := kernelProbability_wassersteinOnePrimal_ne_top Pinf.flow hHInf
        ⟨T - (m : ℝ), hb⟩ x₀.time t hTm hy x₀.point x'
      let A₂ : ℝ≥0 := (wassersteinOnePrimal
        (Pinf.flow.kernelProbability ⟨T - (m : ℝ), hb⟩ x₀.time hTm x₀.point)
        (Pinf.flow.kernelProbability ⟨T - (m : ℝ), hb⟩ t hy x')).toNNReal + 1
      have hmem : (⟨t, x'⟩ : Pinf.flow.SpaceTime) ∈
          Pinf.flow.parabolicNeighborhood x₀ A₂ m 0 hb := by
        refine ⟨hy, ?_, ?_⟩
        · change (t : ℝ) ≤ T + ((0 : ℝ≥0) : ℝ)
          simp only [NNReal.coe_zero, add_zero]
          exact ht.le
        · rw [ENNReal.coe_add, ENNReal.coe_toNNReal hne, ENNReal.coe_one]
          exact ENNReal.lt_add_right hne one_ne_zero
      have hsub := parabolicNeighborhood_subset_of_mem_of_le Pinf.flow ⟨t, x'⟩ x₀ L A₂ 0 m 0 0
        (L + A₂) m 0 le_rfl (by simp) (by simp) (by simp) hb hb hmem
      obtain ⟨K, hK, hKR, hKs⟩ := hb5 (L + A₂) m hb t hm.le ht
      exact ⟨K, hK, hKR, fun z hz => hKs ⟨hz.1, hsub hz.2⟩⟩
    have hunsc : ∀ x : Pinf.flow.regularPart, 𝓢.time x < T → 0 < R x.val →
        ∃ Tstar : ℝ, 0 < Tstar ∧ 𝓢.IsExtendedOpenUnscathed x (R x.val) Tstar := by
      intro x hxT hpos
      obtain ⟨_h', Tstar, hTs, -, hrest⟩ := hgeom x.val ((hp x.val hxT).mp hpos) hxT
      obtain ⟨-, hun, -⟩ := hrest
      exact ⟨Tstar, hTs.1, hun⟩
    refine ⟨h01, hb1, hb2, hsm, hb4, hb5, ?_⟩
    intro γ W hmax hbelow
    obtain ⟨δ, hδ, hR⟩ := lem1527_worldline_entry 𝓢 T (fun x => R x.val) hunsc γ W hmax hbelow r hr
    refine ⟨δ, hδ, fun t ht hlt => ?_⟩
    by_contra hne
    have hpos : 0 < η r (γ t) := lt_of_le_of_ne (h01 _).1 (Ne.symm hne)
    obtain ⟨hT', hRr⟩ := hb1 _ hpos
    exact absurd (hR t ht hlt hT') (not_lt.mpr hRr)

end RicciFlow.Bamler.Structure
