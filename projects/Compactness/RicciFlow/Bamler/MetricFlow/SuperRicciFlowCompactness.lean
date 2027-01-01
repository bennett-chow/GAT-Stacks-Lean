/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass
import RicciFlow.Bamler.MetricFlow.PairCompactness
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingStatic

/-!
# Journal Corollary 7.5: subsequential convergence of super Ricci flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Corollary 7.5
(arXiv 2008.09298v2, `Cor_super_RF_compactness`). Consider super Ricci flows `(M^i, g^i_t)`,
`t ∈ I`, on compact connected boundaryless `n`-manifolds and solutions `v^i ≥ 0` of the conjugate
heat equation with `μ^i_t = v^i_t dg^i_t`. For a finite interval `I`, a finite `J ⊆ I`, `r > 0`
and `b > 0` on `(0, 1]`, a subsequence of the metric flow pairs `superRicciFlowPair` converges in
`(𝔽_I^J, d_𝔽^J)` to a class of `𝔽_I^J(H_n, V, b, r)`. The proof is journal Lemma 7.3
(`ofPair_superRicciFlowPair_mem_compactnessClass`) followed by journal Theorem 7.4
(`MetricFlowPairSpace.isCompact_compactnessClass`).

All manifolds use the same model `(E, H, IM)`, so they have the same dimension `n = dim E ≥ 1`.

A finite interval is order-connected with finite volume; it is then bounded above
(`Set.OrdConnected.bddAbove_of_volume_ne_top`), so `sup I < ∞`.

## Readings of the printed statement, and deviations

The hypotheses of journal Lemma 7.3 are corrected as in `SuperRicciFlowCompactnessClass`:
- if `sup I ∈ J`: `(M^i, d_{g^i_{sup I}}, μ^i_{sup I})` obeys the variance and closed-ball mass
  bounds of `𝕄_r(V, b)` (the printed hypothesis, in the closed-ball formulation);
- if `sup I ∉ J`: `Var_{g^i_t}(μ^i_t) ≤ V r² + H_n (sup I - t)` for `t < sup I`, which is not
  printed. For each `i` it is equivalent to clause (2b) of Definition 7.1 for the `i`-th pair
  (`superRicciFlowPair_compactnessBounds_iff`). When `sup I ∈ I` it may be replaced by
  `Var_{g^i_{sup I}}(μ^i_{sup I}) ≤ V r²` (`exists_subseq_tendsto_superRicciFlowPair_of_sSup_mem`).

A bound uniform in `i` is needed when `sup I ∉ J` under any reading of the printed statement,
including the charitable one in which the constant may depend on the data. Example (a remark, not
formalized): static flat circles of circumference `L_i → ∞`, with the normalized volumes, over
`I = [0, 1]` with `J = ∅`. Each pair lies in `𝔽_I(H_1, V_i, b, r)` with `V_i r²` the (constant)
variance, which grows like `L_i²`. No subsequence converges in `d_𝔽`: a `d_𝔽`-bound bounds the
`GW₁`-distance of the slices at almost every time, the mean distance `∫∫ d dμ dμ` changes by at
most twice the `GW₁`-distance, and the mean distances grow like `L_i`.

For conjugate heat kernels based at the greatest time no variance hypothesis is needed
(`exists_subseq_tendsto_superRicciFlowHeatKernelPair`). For static metrics with `Ric ≥ 0` the
heat-kernel contract is a theorem, so that version holds unconditionally
(`exists_subseq_tendsto_staticHeatKernelPair`).
-/

open Set Filter MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

/-- An order-connected set of reals with finite volume is bounded above: otherwise it contains a
half-line `[a, ∞)`. -/
theorem Set.OrdConnected.bddAbove_of_volume_ne_top {I : Set ℝ} (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) : BddAbove I := by
  by_contra h
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact h bddAbove_empty
  · have hsub : Ici a ⊆ I := fun x hx => by
      obtain ⟨y, hyI, hxy⟩ := not_bddAbove_iff.mp h x
      exact hI.out ha hyI ⟨hx, hxy.le⟩
    exact hvol (measure_mono_top hsub Real.volume_Ici)

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold IM ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric IM (M i)} {K : ∀ i, KernelFunction (M i)} {I : Set ℝ}

attribute [local instance] borelOf

/-- **Journal Corollary 7.5.** Let `g^i` be super Ricci flows over the finite interval `I` on
compact connected boundaryless `n`-manifolds `M^i` (hypotheses of journal Theorem 3.36 over `I`),
let `μ^i_t = v^i_t dg^i_t` for solutions `v^i ≥ 0` of the conjugate heat equation, let `J ⊆ I` be
finite, `r > 0` and `b > 0` on `(0, 1]`, and assume the corrected hypotheses of journal Lemma 7.3
uniformly in `i` (uniformity is needed, see the module docstring). Then a subsequence of the
classes of the pairs `superRicciFlowPair` converges in `(𝔽_I^J, d_𝔽^J)` to a class of
`𝔽_I^J(H_n, V, b, r)`. -/
theorem exists_subseq_tendsto_superRicciFlowPair (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Finite) {V : ℝ≥0} {b : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hg : ∀ i, ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) (g i))
    (hK : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel (g i) c d (K i))
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I))
    (μ : ∀ i, I → ProbabilityMeasure (M i)) (v : ∀ i, ℝ → M i → ℝ)
    (hv0 : ∀ i, ∀ t ∈ I, ∀ x, 0 ≤ v i t x)
    (hμ : ∀ i, ∀ t : I, (μ i t : Measure (M i)) =
      (sliceVolume (g i) t).withDensity (fun x => ENNReal.ofReal (v i t x)))
    (hv : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn (g i) s t (v i))
    (hterm : ∀ i, ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g i (sSup I))) (μ i ⟨sSup I, hJI hT⟩) r V b)
    (hleft : ∀ i, sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g i t)) (μ i t : Measure (M i))
          (μ i t : Measure (M i)) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) V b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowPair hI (hg (φ i))
          (hK (φ i)) (hsrf (φ i)) (μ (φ i)) (v (φ i)) (hv0 (φ i)) (hμ (φ i)) (hv (φ i))) hJI)
          atTop (𝓝 q) := by
  obtain ⟨q, hq, φ, hφ, hlim⟩ :=
    (MetricFlowPairSpace.isCompact_compactnessClass hI (hI.bddAbove_of_volume_ne_top hvol) hvol hJ
      hr hb).tendsto_subseq
      (fun i => ofPair_superRicciFlowPair_mem_compactnessClass hI (hg i) (hK i) (hsrf i) (μ i)
        (v i) (hv0 i) (hμ i) (hv i) hJI (hterm i) (hleft i))
  exact ⟨φ, hφ, q, hq, hlim⟩

/-- **Journal Corollary 7.5 when `t_max = sup I ∈ I`.** As
`exists_subseq_tendsto_superRicciFlowPair`, with the hypothesis for `sup I ∉ J` replaced by
`Var_{g^i_{sup I}}(μ^i_{sup I}) ≤ V r²` for every `i`; clause (2b) then follows by
`H_n`-concentration. -/
theorem exists_subseq_tendsto_superRicciFlowPair_of_sSup_mem (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) (hT : sSup I ∈ I) {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Finite)
    {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hg : ∀ i, ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) (g i))
    (hK : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel (g i) c d (K i))
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I))
    (μ : ∀ i, I → ProbabilityMeasure (M i)) (v : ∀ i, ℝ → M i → ℝ)
    (hv0 : ∀ i, ∀ t ∈ I, ∀ x, 0 ≤ v i t x)
    (hμ : ∀ i, ∀ t : I, (μ i t : Measure (M i)) =
      (sliceVolume (g i) t).withDensity (fun x => ENNReal.ofReal (v i t x)))
    (hv : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn (g i) s t (v i))
    (hterm : ∀ i, sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g i (sSup I))) (μ i ⟨sSup I, hT⟩) r V b)
    (hvar : ∀ i, sSup I ∉ J → metricVariance (X := RiemannianSlice (g i (sSup I)))
      (μ i ⟨sSup I, hT⟩ : Measure (M i)) (μ i ⟨sSup I, hT⟩ : Measure (M i)) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) V b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowPair hI (hg (φ i))
          (hK (φ i)) (hsrf (φ i)) (μ (φ i)) (v (φ i)) (hv0 (φ i)) (hμ (φ i)) (hv (φ i))) hJI)
          atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowPair hI hvol hJI hJ hr hb hg hK hsrf μ v hv0 hμ hv
    (fun i hTJ => hterm i hTJ) fun i hTJ =>
      conjugateHeat_metricVariance_le_of_sSup_mem hI (hg i) (hK i) (hsrf i) (μ i) (v i) (hv0 i)
        (hμ i) (hv i) hT (mul_nonneg V.property (sq_nonneg r)) (hvar i hTJ)

/-- **Journal Corollary 7.5 for conjugate heat kernels.** If `T` is the greatest time of the
finite interval `I` and `x^i ∈ M^i`, a subsequence of the classes of the conjugate heat kernel
pairs `superRicciFlowHeatKernelPair` (based at `(x^i, T)`) converges in `(𝔽_I^J, d_𝔽^J)` to a class
of `𝔽_I^J(H_n, 0, b, r)`, for finite `J ⊆ I`, `r > 0` and `0 < b ≤ 1` on `(0, 1]`. No variance
hypothesis is needed. -/
theorem exists_subseq_tendsto_superRicciFlowHeatKernelPair (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) {T : ℝ} (hT : IsGreatest I T) {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.Finite) {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ ∧ b δ ≤ 1)
    (hg : ∀ i, ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) (g i))
    (hK : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel (g i) c d (K i))
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I)) (x₀ : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) 0 b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI (hg (φ i))
          (hK (φ i)) (hsrf (φ i)) hT (x₀ (φ i))) hJI) atTop (𝓝 q) := by
  obtain ⟨q, hq, φ, hφ, hlim⟩ :=
    (MetricFlowPairSpace.isCompact_compactnessClass hI hT.bddAbove hvol hJ hr
      (fun δ hδ => (hb δ hδ).1)).tendsto_subseq
      (fun i => (ofPair_superRicciFlowHeatKernelPair_mem_compactnessClass hI (hg i) (hK i)
        (hsrf i) hT (x₀ i) hJI hr.le (fun δ hδ => (hb δ hδ).2)).1)
  exact ⟨φ, hφ, q, hq, hlim⟩

/-- **Journal Corollary 7.5 for static metrics with `Ric ≥ 0`, unconditionally.** For metrics
`g^i` with nonnegative Ricci curvature on compact connected boundaryless `n`-manifolds, the
constant families `g^i_t ≡ g^i` are super Ricci flows whose static heat kernels satisfy the
evolving heat-kernel contract. A subsequence of the classes of their conjugate heat kernel pairs
over the finite interval `I`, based at `(x^i, T)` with `T = max I`, converges in `(𝔽_I^J, d_𝔽^J)` to
a class of `𝔽_I^J(H_n, 0, b, r)`. -/
theorem exists_subseq_tendsto_staticHeatKernelPair (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) {T : ℝ} (hT : IsGreatest I T) {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.Finite) {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ ∧ b δ ≤ 1)
    (g₀ : ∀ i, SmoothRiemannianMetric IM (M i)) (hRic : ∀ i, RicciNonneg (g₀ i))
    (x₀ : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) 0 b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI
          (fun _ _ _ _ hcd => metricFamilySmoothOn_const (g₀ (φ i)) hcd)
          (fun c _ d _ _ => isEvolvingHeatKernel_staticHeatDensity (g₀ (φ i)) c d)
          (isSuperRicciFlowOn_const_of_ricciNonneg (hRic (φ i)) _) hT (x₀ (φ i))) hJI)
          atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowHeatKernelPair (g := fun i _ => g₀ i)
    (K := fun i => staticHeatDensity (g₀ i)) hI hvol hT hJI hJ hr hb
    (fun i _ _ _ _ hcd => metricFamilySmoothOn_const (g₀ i) hcd)
    (fun i c _ d _ _ => isEvolvingHeatKernel_staticHeatDensity (g₀ i) c d)
    (fun i => isSuperRicciFlowOn_const_of_ricciNonneg (hRic i) _) x₀

end Bamler.SmoothFlow

end
