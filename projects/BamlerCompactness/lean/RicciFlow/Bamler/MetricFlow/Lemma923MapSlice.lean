/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness
import RicciFlow.Bamler.MetricFlow.EquiLipschitzDenseExtension
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
import RicciFlow.Order.StrictMonoDiagonal
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterHardened
import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.DistanceUpper
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# Claim 9.23.3: the limit slice maps `φ_{∞,t}`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.3 (`Cl_construct_chi_infty_t`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5597–5625): at a time `t ∈ I' \ (E_∞ ∪ E')`, after passing to a
further subsequence, the maps `φ^i_t ∘ φ_{i,t} : M' → Z_t` converge uniformly to
`φ^∞_t ∘ φ_{∞,t}`, where `φ_{∞,t} : (M', d_{g'_t}) → (X^∞_t, d^∞_t)` is a local isometry and a
homeomorphism onto its image.

The proof of the paper has four steps: (1) the balls `B(φ_{i,t}(y), r')` keep mass bounded below
(Claim 9.23.2), so by `W₁` convergence (Claim 9.23.1) the points `φ^i_t(φ_{i,t}(y))` subconverge
to a point of `φ^∞_t(X^∞_t)`; (2) a diagonal subsequence over a countable dense subset of `M'`;
(3) the maps are uniformly locally Lipschitz, so they converge everywhere; (4) "the claim follows
after shrinking `r_*`". This file follows these steps on the realization `D` of the flows
(`Lemma923Map.Realization`, checkpoint CP-1a).

## Corrected statement

* The times are the good times of the shrunken window (`Realization.IsGoodTime`), the domain
  `M'` is the relatively compact open set `D.space`, and `g'_t` is `D.limitMetric t`.
* Step (4) is replaced by the uniform room `ρ₀` of the realization: the limit map is `1`-Lipschitz
  for `d_{g'_t}`, and an isometry at short range with some `δ > 0` chosen for each time `t`
  (`d^∞_t(f p, f q) < δ → d^∞_t(f p, f q) = d_{g'_t}(p, q)`), which is a quantitative form of
  "local isometry" and gives injectivity; it is a topological embedding.
* The convergence is uniform on every compact subset of `D.space`, in the ambient slice `Z_t`.
* The mass lower bound used in the proof of Claim 9.23.3 is the explicit hypothesis
  `Realization.MassPos`: its source (Claim 9.23.2 together with the convergence of the densities)
  is not proved here. The results using it are labelled **C on `MassPos`**. `MassPos` is strictly
  stronger than the paper's α input (`liminf vⁱ(xᵢ) ≥ α`) and can be expected only on a shrunk
  window and `M'`.

## Main definitions

* `Lemma923Map.Realization.MassPos`: uniform lower bounds for the conjugate heat measures of the
  chart balls along the subsequence (the consequence of Claim 9.23.2 that Claim 9.23.3 uses).
* `Lemma923Map.LimitMap`: the limit maps `φ_{∞,t}` at the times of a countable dense set `Q` of
  good times, along one diagonal subsequence, with their properties.

## Main results

* `Lemma923Map.exists_subseq_tendsto_isometry_short`: the abstract form of steps (2)–(4): maps
  from a manifold into a metric space, uniformly Lipschitz for metrics converging to a limit
  metric, isometric at short range, and subconverging to a complete subset at every point,
  converge along a subsequence, uniformly on compacts, to a `1`-Lipschitz embedding that is an
  isometry at short range.
* `Lemma923Map.exists_eventually_riemannianEDistOf_comparison`: uniform local comparison of the
  distances of metrics converging on compacts.
* `Realization.sub_time_mem_Ioo`, `Realization.eventually_quadratic_bounds`: the re-centred times
  of the window are interior times of the local flow limit, where the pulled-back metrics converge
  to `g'_w` as quadratic forms on compacts.
* `Realization.eventually_mem_times_some`, `Realization.edist_slice_le`: off `E_∞` the time is
  eventually embedded, and the slice maps are `1`-Lipschitz for the pulled-back metrics.
* `Realization.exists_subseq_tendsto_embedding`: step (1) (Claim 9.23.3, first step).
* `Realization.edist_slice_eq_riemannianEDistOf`: at intrinsic times the slice maps are isometric
  for the pulled-back metrics at distance `< ρ₀` (chart balls agree, and `room`).
* `Realization.exists_limitSlice`: **Claim 9.23.3** at one good time, along a further
  subsequence of any given subsequence.
* `Realization.exists_limitMap`: the diagonal over a countable dense set of good times.

None of these needs the standing assumptions `Setting` of Section 9.4 as a hypothesis: the
realization carries the time-wise convergence along every subsequence (its field `timewise`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### Distances of converging metrics -/

section DistanceComparison

open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Sublevel sets of the distance from a point are neighbourhoods of that point. -/
theorem setOf_riemannianEDistOf_lt_mem_nhds (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {ε : ℝ≥0∞} (hε : 0 < ε) : {q | riemannianEDistOf g p q < ε} ∈ 𝓝 p := by
  refine (isOpen_lt (continuous_riemannianEDist g p) continuous_const).mem_nhds ?_
  change riemannianEDistOf g p p < ε
  rw [riemannianEDistOf_self]
  exact hε

/-- **Closed balls of one radius about the points of a compact set lie in one compact set.** -/
theorem exists_forall_riemannianClosedBallOf_subset (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {K₀ : Set M} (hK₀ : IsCompact K₀) :
    ∃ R : ℝ, 0 < R ∧ ∃ K₁ : Set M, IsCompact K₁ ∧
      ∀ p ∈ K₀, riemannianClosedBallOf g p R ⊆ K₁ := by
  have h (p : M) : ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf g p r) := by
    obtain ⟨r, hr, hc, -⟩ :=
      exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g p (univ_mem (f := 𝓝 p))
    exact ⟨r, hr, hc⟩
  choose r hr hrc using h
  obtain ⟨T, -, hT⟩ := hK₀.elim_nhds_subcover (fun p => {q | riemannianEDistOf g p q <
      ENNReal.ofReal (r p / 2)})
    fun p _ => setOf_riemannianEDistOf_lt_mem_nhds g p (ENNReal.ofReal_pos.2 (half_pos (hr p)))
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨1, one_pos, ∅, isCompact_empty, fun p hp => ?_⟩
    have h := hT hp
    simp [hTe] at h
  obtain ⟨p₀, -, hp₀⟩ := T.exists_min_image r hTne
  refine ⟨r p₀ / 2, half_pos (hr p₀), ⋃ q ∈ T, riemannianClosedBallOf g q (r q),
    T.isCompact_biUnion fun q _ => hrc q, fun p hp z hz => ?_⟩
  obtain ⟨q, hqT, hpq⟩ := mem_iUnion₂.1 (hT hp)
  refine mem_iUnion₂.2 ⟨q, hqT, ?_⟩
  change riemannianEDistOf g q p < ENNReal.ofReal (r q / 2) at hpq
  change riemannianEDistOf g p z ≤ ENNReal.ofReal (r p₀ / 2) at hz
  change riemannianEDistOf g q z ≤ ENNReal.ofReal (r q)
  have hrq := hr q
  calc riemannianEDistOf g q z ≤ riemannianEDistOf g q p + riemannianEDistOf g p z :=
        riemannianEDistOf_triangle g q p z
    _ ≤ ENNReal.ofReal (r q / 2) + ENNReal.ofReal (r q / 2) :=
        add_le_add hpq.le (hz.trans (ENNReal.ofReal_le_ofReal (by linarith [hp₀ q hqT])))
    _ = ENNReal.ofReal (r q) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- **Uniform local comparison of the distances of metrics converging on compacts.** Let metrics
`gs i` converge to `g` as quadratic forms, uniformly on every compact set. For a compact `K₀`
there is a radius `R > 0` such that, eventually and uniformly for `p ∈ K₀`:
`c d_g(p, q) ≤ d_{gs i}(p, q)` whenever `d_{gs i}(p, q) < c R` (for each `0 < c < 1`), and
`d_{gs i}(p, q) ≤ 2 d_g(p, q)` whenever `d_g(p, q) < R`. -/
theorem exists_eventually_riemannianEDistOf_comparison {ι : Type*} {l : Filter ι}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (gs : ι → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ K,
      ∀ v : TangentSpace 𝓘(ℝ, E) x, (1 - ε) * g.inner x v v ≤ (gs i).inner x v v ∧
        (gs i).inner x v v ≤ (1 + ε) * g.inner x v v)
    {K₀ : Set M} (hK₀ : IsCompact K₀) :
    ∃ R : ℝ, 0 < R ∧
      (∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ i in l, ∀ p ∈ K₀, ∀ q : M,
        riemannianEDistOf (gs i) p q < ENNReal.ofReal (c * R) →
          ENNReal.ofReal c * riemannianEDistOf g p q ≤ riemannianEDistOf (gs i) p q) ∧
      ∀ᶠ i in l, ∀ p ∈ K₀, ∀ q : M, riemannianEDistOf g p q < ENNReal.ofReal R →
        riemannianEDistOf (gs i) p q ≤ 2 * riemannianEDistOf g p q := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨R₁, hR₁, K₁, hK₁, hball⟩ := exists_forall_riemannianClosedBallOf_subset g hK₀
  -- the lower comparison on the closed `g`-balls of radius `R₁`
  have hlow (c : ℝ) (hc : 0 < c) (hc1 : c < 1) : ∀ᶠ i in l, ∀ p ∈ K₀, ∀ q : M,
      riemannianEDistOf (gs i) p q < ENNReal.ofReal (c * R₁) →
        ENNReal.ofReal c * riemannianEDistOf g p q ≤ riemannianEDistOf (gs i) p q := by
    filter_upwards [hconv K₁ hK₁ (1 - c ^ 2) (by nlinarith)] with i hi p hp q hq
    have hb : ∀ z : M, riemannianEDistOf g p z ≤ ENNReal.ofReal R₁ →
        ∀ v : TangentSpace 𝓘(ℝ, E) z, c ^ 2 * g.inner z v v ≤ (gs i).inner z v v := by
      intro z hz v
      have h := (hi z (hball p hp hz) v).1
      rwa [show (1 : ℝ) - (1 - c ^ 2) = c ^ 2 by ring] at h
    have h := riemannianEDistOf_le_of_metric_lower_on_ball g (gs i) p q hc hb hq
    have hfin : riemannianEDistOf (gs i) p q ≠ ⊤ := ne_top_of_lt hq
    calc ENNReal.ofReal c * riemannianEDistOf g p q
        ≤ ENNReal.ofReal c * ENNReal.ofReal ((riemannianEDistOf (gs i) p q).toReal / c) :=
          mul_le_mul_right h _
      _ = riemannianEDistOf (gs i) p q := by
          rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne', ENNReal.ofReal_toReal hfin]
  refine ⟨R₁ / 8, by positivity, fun c hc hc1 => ?_, ?_⟩
  · filter_upwards [hlow c hc hc1] with i hi p hp q hq
    exact hi p hp q (hq.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith)))
  · filter_upwards [hlow (1 / 2) (by norm_num) (by norm_num), hconv K₁ hK₁ 3 (by norm_num)]
      with i hi hi3 p hp q hq
    have hb : ∀ z : M, riemannianEDistOf (gs i) p z ≤ ENNReal.ofReal (R₁ / 4) →
        ∀ v : TangentSpace 𝓘(ℝ, E) z, (1 / 2) ^ 2 * (gs i).inner z v v ≤ g.inner z v v := by
      intro z hz v
      have hzR : riemannianEDistOf (gs i) p z < ENNReal.ofReal (1 / 2 * R₁) :=
        hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
      have hz' := hi p hp z hzR
      have hzK : z ∈ K₁ := by
        refine hball p hp ?_
        change riemannianEDistOf g p z ≤ ENNReal.ofReal R₁
        have hfin : riemannianEDistOf (gs i) p z ≠ ⊤ := ne_top_of_lt hzR
        have h2 : ENNReal.ofReal (1 / 2) * riemannianEDistOf g p z ≤
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal R₁ :=
          hz'.trans (hzR.le.trans (by rw [ENNReal.ofReal_mul (by norm_num)]))
        exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h2
      have h := (hi3 z hzK v).2
      nlinarith [g.inner z v v]
    have hq' : riemannianEDistOf g p q < ENNReal.ofReal (1 / 2 * (R₁ / 4)) := by
      rwa [show 1 / 2 * (R₁ / 4) = R₁ / 8 by ring]
    have h := riemannianEDistOf_le_of_metric_lower_on_ball (gs i) g p q (by norm_num) hb hq'
    have hfin : riemannianEDistOf g p q ≠ ⊤ := ne_top_of_lt hq
    calc riemannianEDistOf (gs i) p q
        ≤ ENNReal.ofReal ((riemannianEDistOf g p q).toReal / (1 / 2)) := h
      _ = 2 * riemannianEDistOf g p q := by
          rw [div_div_eq_mul_div, div_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hfin, mul_comm]
          norm_num

/-- A lower bound `c a ≤ b` for every `c ∈ [1/2, 1)` gives `a ≤ b`. -/
private theorem le_of_forall_ofReal_mul_le {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 / 2 ≤ c → c < 1 → ENNReal.ofReal c * a ≤ b) : a ≤ b := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun x hx => ?_
  have hxt : x ≠ ⊤ := ne_top_of_lt hx
  rcases le_or_gt x.toReal (1 / 2) with hx2 | hx2
  · calc x * a ≤ ENNReal.ofReal (1 / 2) * a := by
          gcongr
          rw [← ENNReal.ofReal_toReal hxt]
          exact ENNReal.ofReal_le_ofReal hx2
      _ ≤ b := h _ le_rfl (by norm_num)
  · have h1 : x.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
    have h2 := h x.toReal hx2.le h1
    rwa [ENNReal.ofReal_toReal hxt] at h2

variable [SecondCountableTopology M]

/-- **Claim 9.23.3, steps (2)–(4), abstractly.** Let `G j : M → Z` be maps from a manifold into a
metric space, eventually `1`-Lipschitz for metrics `gs j` that converge to `g` as quadratic forms
uniformly on compacts, and eventually isometric for `gs j` at distance `< δ₀` between points of a
relatively compact set `S`. Suppose that at every point of `S`, every subsequence has a further
subsequence converging to a point of the image of a complete metric space `Y` under an isometric
embedding `e`. Then along a subsequence `ρ'` the maps converge, uniformly on every compact subset
of `S`, to `e ∘ f`, where `f : S → Y` is `1`-Lipschitz for `d_g`, an isometry at distance `< δ`
for some `δ > 0`, and a topological embedding. -/
theorem exists_subseq_tendsto_isometry_short {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    [CompleteSpace Y] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {gs : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hconv : ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ K,
      ∀ v : TangentSpace 𝓘(ℝ, E) x, (1 - ε) * g.inner x v v ≤ (gs j).inner x v v ∧
        (gs j).inner x v v ≤ (1 + ε) * g.inner x v v)
    {S : Set M} (hS : IsCompact (closure S)) {e : Y → Z} (he : Isometry e) {G : ℕ → M → Z}
    (hlip : ∀ᶠ j in atTop, ∀ p q : M, edist (G j p) (G j q) ≤ riemannianEDistOf (gs j) p q)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hshort : ∀ᶠ j in atTop, ∀ p ∈ S, ∀ q ∈ S, edist (G j p) (G j q) < ENNReal.ofReal δ₀ →
      edist (G j p) (G j q) = riemannianEDistOf (gs j) p q)
    (hsub : ∀ p ∈ S, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ x : Y,
      Tendsto (fun j => G (ψ (ψ' j)) p) atTop (𝓝 (e x))) :
    ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧ ∃ f : S → Y,
      (∀ K (hKs : K ⊆ S), IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p (hp : p ∈ K),
        dist (G (ρ' j) p) (e (f ⟨p, hKs hp⟩)) < ε) ∧
      (∀ p q : S, edist (f p) (f q) ≤ riemannianEDistOf g (p : M) q) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p q : S, edist (f p) (f q) < ENNReal.ofReal δ →
        edist (f p) (f q) = riemannianEDistOf g (p : M) q) ∧
      Topology.IsEmbedding f := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨R, hR, hlow, hup⟩ := exists_eventually_riemannianEDistOf_comparison g gs hconv hS
  -- convergence along a subsequence, pointwise and uniformly on compacts
  obtain ⟨ρ', hρ', f, hpt, hunif⟩ : ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧ ∃ f : S → Y,
      (∀ p : S, Tendsto (fun j => G (ρ' j) p) atTop (𝓝 (e (f p)))) ∧
      ∀ K (hKs : K ⊆ S), IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p (hp : p ∈ K),
        dist (G (ρ' j) p) (e (f ⟨p, hKs hp⟩)) < ε := by
    rcases isEmpty_or_nonempty S with hSe | hSne
    · exact ⟨id, strictMono_id, isEmptyElim, fun p => isEmptyElim p,
        fun K hKs _ ε _ => Eventually.of_forall fun j p hp => isEmptyElim (⟨p, hKs hp⟩ : S)⟩
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
    -- step (2): the diagonal subsequence over the dense sequence
    obtain ⟨d, hd, hdk⟩ := exists_strictMono_diagonal
      (P := fun k φ => ∃ x : Y, Tendsto (fun j => G (φ j) (u k)) atTop (𝓝 (e x)))
      (fun k φ hφ => by
        obtain ⟨ψ', hψ', x, hx⟩ := hsub (u k) (u k).2 φ hφ
        exact ⟨ψ', hψ', x, hx⟩)
      (fun k φ _ ⟨x, hx⟩ ψ hψ => ⟨x, hx.comp hψ.tendsto_atTop⟩)
    have hdconv (k : ℕ) : ∃ x : Y, Tendsto (fun j => G (d j) (u k)) atTop (𝓝 (e x)) := by
      obtain ⟨x, hx⟩ := hdk k
      exact ⟨x, (tendsto_add_atTop_iff_nat k).1 hx⟩
    -- the uniform bounds hold from `N` on
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.tendsto_atTop.eventually (hlip.and hup))
    set ρ' : ℕ → ℕ := fun j => d (j + N) with hρ'def
    have hρ' : StrictMono ρ' := hd.comp fun a b hab => Nat.add_lt_add_right hab N
    have hconvρ' (k : ℕ) : ∃ x : Y, Tendsto (fun j => G (ρ' j) (u k)) atTop (𝓝 (e x)) := by
      obtain ⟨x, hx⟩ := hdconv k
      exact ⟨x, (tendsto_add_atTop_iff_nat N).2 hx⟩
    -- step (3): equicontinuity, in the completion of `Z`
    let F : ℕ → S → UniformSpace.Completion Z := fun j p => (G (ρ' j) p : UniformSpace.Completion Z)
    have hequi : Equicontinuous F := by
      intro p
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hnhds : {q : S | riemannianEDistOf g (p : M) q < ENNReal.ofReal (min R (ε / 4))} ∈
          𝓝 p :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (setOf_riemannianEDistOf_lt_mem_nhds g (p : M) (ENNReal.ofReal_pos.2 (by positivity)))
      filter_upwards [hnhds] with q hq j
      rw [UniformSpace.Completion.dist_eq, ← edist_lt_ofReal]
      obtain ⟨h1, h2⟩ := hN (j + N) (Nat.le_add_left N j)
      have hq1 : riemannianEDistOf g (p : M) q < ENNReal.ofReal R :=
        hq.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      have hq2 : riemannianEDistOf g (p : M) q < ENNReal.ofReal (ε / 4) :=
        hq.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      calc edist (G (ρ' j) p) (G (ρ' j) q) ≤ riemannianEDistOf (gs (d (j + N))) (p : M) q :=
            h1 p q
        _ ≤ 2 * riemannianEDistOf g (p : M) q := h2 p (subset_closure p.2) q hq1
        _ ≤ 2 * ENNReal.ofReal (ε / 4) := mul_le_mul_right hq2.le 2
        _ = ENNReal.ofReal (ε / 2) := by
            rw [show ε / 2 = 2 * (ε / 4) by ring, ENNReal.ofReal_mul (by norm_num)]
            norm_num
        _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    have hcauchy : ∀ p ∈ range u, CauchySeq fun j => F j p := by
      rintro _ ⟨k, rfl⟩
      obtain ⟨x, hx⟩ := hconvρ' k
      exact (((UniformSpace.Completion.continuous_coe Z).tendsto _).comp hx).cauchySeq
    obtain ⟨ĝ, hĝc, hĝt, hĝu⟩ :=
      RicciFlow.Topology.Equicontinuous.exists_tendstoUniformlyOn_of_cauchySeq_dense hequi hu
        hcauchy
    -- the limit lies in the closed image of `Y`
    have hιe : Isometry fun x : Y => ((e x : Z) : UniformSpace.Completion Z) :=
      UniformSpace.Completion.coe_isometry.comp he
    have hclosed : IsClosed (range fun x : Y => ((e x : Z) : UniformSpace.Completion Z)) :=
      hιe.isUniformInducing.isComplete_range.isClosed
    have hmem (p : S) : ∃ x : Y, ((e x : Z) : UniformSpace.Completion Z) = ĝ p := by
      have hsub' : range u ⊆ ĝ ⁻¹' range fun x : Y => ((e x : Z) : UniformSpace.Completion Z) := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨x, hx⟩ := hconvρ' k
        exact ⟨x, tendsto_nhds_unique
          (((UniformSpace.Completion.continuous_coe Z).tendsto _).comp hx) (hĝt (u k))⟩
      exact (hclosed.preimage hĝc).closure_subset_iff.2 hsub' (hu p)
    choose f hf using hmem
    refine ⟨ρ', hρ', f, fun p => ?_, fun K hKs hK ε hε => ?_⟩
    · have h := hĝt p
      rw [← hf p] at h
      exact (UniformSpace.Completion.isUniformInducing_coe Z).isInducing.tendsto_nhds_iff.2 h
    · have hK' : IsCompact (Subtype.val ⁻¹' K : Set S) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKs]
        exact hK
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hĝu _ hK') ε hε] with j hj p hp
      have h := hj ⟨p, hKs hp⟩ hp
      rw [← hf, dist_comm] at h
      rwa [UniformSpace.Completion.dist_eq] at h
  -- the distances of the limit points
  have hT (p q : S) : Tendsto (fun j => edist (G (ρ' j) p) (G (ρ' j) q)) atTop
      (𝓝 (edist (f p) (f q))) := by
    rw [← he.edist_eq]
    exact (hpt p).edist (hpt q)
  -- `f` is `1`-Lipschitz
  have hupper : ∀ K : Set M, IsCompact K → ∀ B : ℝ, 1 < B → ∀ᶠ j in atTop, ∀ z ∈ K,
      ∀ v : TangentSpace 𝓘(ℝ, E) z, (gs (ρ' j)).inner z v v ≤ B ^ 2 * g.inner z v v := by
    intro K hK B hB
    filter_upwards [hρ'.tendsto_atTop.eventually (hconv K hK (B ^ 2 - 1) (by nlinarith))]
      with j hj z hz v
    have h := (hj z hz v).2
    rwa [show 1 + (B ^ 2 - 1) = B ^ 2 by ring] at h
  have hle (p q : S) : edist (f p) (f q) ≤ riemannianEDistOf g (p : M) q := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, -, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hev := eventually_riemannianEDistOf_lt_of_compact_metric_upper g
      (fun j => gs (ρ' j)) hupper (p : M) q hr₁
    have h : edist (f p) (f q) ≤ ENNReal.ofReal r := by
      refine le_of_tendsto (hT p q) ?_
      filter_upwards [hev, hρ'.tendsto_atTop.eventually hlip] with j hj hj'
      exact (hj' p q).trans hj.le
    exact lt_irrefl _ (hr₂.trans_le h)
  -- `f` is an isometry at short range
  set δ : ℝ := min δ₀ (R / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hR)
  have hiso (p q : S) (hpq : edist (f p) (f q) < ENNReal.ofReal δ) :
      edist (f p) (f q) = riemannianEDistOf g (p : M) q := by
    refine le_antisymm (hle p q) (le_of_forall_ofReal_mul_le fun c hc1 hc2 => ?_)
    refine ge_of_tendsto (hT p q) ?_
    filter_upwards [(hT p q).eventually (gt_mem_nhds hpq),
      hρ'.tendsto_atTop.eventually hshort,
      hρ'.tendsto_atTop.eventually (hlow c (by linarith) hc2)] with j hj1 hj2 hj3
    have heq := hj2 p p.2 q q.2 (hj1.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    rw [heq]
    refine hj3 p (subset_closure p.2) q ?_
    rw [← heq]
    exact hj1.trans_le (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by nlinarith)))
  -- `f` is an embedding
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun p => EMetric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (setOf_riemannianEDistOf_lt_mem_nhds g (p : M) hε)] with q hq
    rw [edist_comm]
    exact (hle p q).trans_lt hq
  have hind : Topology.IsInducing f := by
    rw [Topology.isInducing_iff_nhds]
    intro p
    refine le_antisymm (hcont.tendsto p).le_comap fun U hU => ?_
    obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype S p U).1 hU
    obtain ⟨r, hr, hrU⟩ := exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g (p : M) hU'
    refine Filter.mem_comap.2 ⟨Metric.eball (f p) (ENNReal.ofReal (min r δ)),
      Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.2 (lt_min hr hδ)), fun q hq => hU'U (hrU ?_)⟩
    have hq' : edist (f p) (f q) < ENNReal.ofReal (min r δ) := by
      rw [edist_comm]
      exact hq
    change riemannianEDistOf g (p : M) q ≤ ENNReal.ofReal r
    rw [← hiso p q (hq'.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))]
    exact hq'.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  exact ⟨ρ', hρ', f, hunif, hle, ⟨δ, hδ, hiso⟩, hind.isEmbedding⟩

end DistanceComparison

/-! ### The realization at one time -/

section Realization

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

/-- **The mass input of Claim 9.23.3** (the displayed liminf in the proof of Claim 9.23.3, from
Claim 9.23.2 and the convergence of the densities): at every time `w` of the window and every
point `p` of `M'`, for every radius `ρ > 0` the balls `B(φ_{k,w}(p), ρ)` of the slices
`X^{idx k}_w` eventually carry conjugate heat measure `μ^{idx k}_w` at least some `m > 0`. This is
a plain lower bound on the measures of the pairs, supplied by the caller. It is strictly stronger
than the paper's α input (`liminf vⁱ(xᵢ) ≥ α`) and is expected only on a shrunk window and `M'`
(`Realization.shrink`). -/
def MassPos (D : Realization P C J H L τ xInf xs) : Prop :=
  ∀ w (hw : w ∈ Ioo D.lo D.hi), ∀ p ∈ D.space, ∀ ρ : ℝ, 0 < ρ → ∃ m : ℝ≥0∞, 0 < m ∧
    ∀ᶠ k in atTop, m ≤ ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
      Measure _) (Metric.ball (D.slice k hw p) ρ)

/-- **The mass input passes to further subsequences** (L7-0): `MassPos` of `D` gives `MassPos` of
the realization `D.restrict ρ hρ` along a further subsequence `ρ` (the same window, `M'` and
slices, read along `ρ`). -/
theorem MassPos.restrict {D : Realization P C J H L τ xInf xs} (hD : D.MassPos) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : (D.restrict ρ hρ).MassPos := fun w hw p hp r hr =>
  (hD w hw p hp r hr).imp fun _ h => ⟨h.1, hρ.tendsto_atTop.eventually h.2⟩

variable (D : Realization P C J H L τ xInf xs)

/-- **The times of the window, re-centred at `t(x_∞)`, lie in the open window of `L`** (the
strict form of `sub_time_mem_Icc`): the shifted windows have room on both sides of `w`. -/
theorem sub_time_mem_Ioo {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    w - (xInf.time : ℝ) ∈ Ioo ((s + t) / 2) t := by
  have hw₁ : (D.lo + w) / 2 ∈ Ioo D.lo D.hi := ⟨by linarith [hw.1], by linarith [hw.1, hw.2]⟩
  have hw₂ : (w + D.hi) / 2 ∈ Ioo D.lo D.hi := ⟨by linarith [hw.1, hw.2], by linarith [hw.2]⟩
  have hT : Tendsto (fun k => w - τ (L.sub k)) atTop (𝓝 (w - (xInf.time : ℝ))) :=
    tendsto_const_nhds.sub D.tendsto_base_time
  constructor
  · have h : (s + t) / 2 + (w - (D.lo + w) / 2) ≤ w - (xInf.time : ℝ) :=
      ge_of_tendsto hT (Eventually.of_forall fun k => by
        have := (D.window k _ hw₁).1
        linarith)
    linarith [hw.1]
  · have h : w - (xInf.time : ℝ) ≤ t - ((w + D.hi) / 2 - w) :=
      le_of_tendsto hT (Eventually.of_forall fun k => by
        have := (D.window k _ hw₂).2
        linarith)
    linarith [hw.2]

/-- **The pulled-back metrics converge to `g'_w` at a time of the window** (Bamler's
`φ_i^* g^i → g'`, re-centred at the base times): as quadratic forms, uniformly on every compact
subset of the limit domain. -/
theorem eventually_quadratic_bounds {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {K : Set L.domain}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (1 - ε) * (D.limitMetric w).inner x v v ≤ (L.pullback k (w - τ (L.sub k))).inner x v v ∧
        (L.pullback k (w - τ (L.sub k))).inner x v v ≤ (1 + ε) * (D.limitMetric w).inner x v v := by
  have hσ := D.sub_time_mem_Ioo hw
  have he : Tendsto (fun k => (xInf.time : ℝ) - τ (L.sub k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (xInf.time : ℝ))).sub D.tendsto_base_time
  have hup : ∀ᶠ k in atTop, w - (xInf.time : ℝ) + ((xInf.time : ℝ) - τ (L.sub k)) ≤ t :=
    Eventually.of_forall fun k => by linarith [(D.window k w hw).2]
  have hconv : MetricCPConvergenceOn K 0 (fun k => L.pullback k (w - τ (L.sub k)))
      (D.limitMetric w) (L.metric.restrictOpen L.domain) := by
    intro ε' hε'
    obtain ⟨N, hN⟩ := L.tendsto_pullback_shift he hσ.1 hσ.2.le hup hK 0 hε'
    refine ⟨N, fun k hk => ?_⟩
    have h := hN k hk (w - xInf.time) ⟨le_rfl, le_rfl⟩
    rwa [show w - (xInf.time : ℝ) + ((xInf.time : ℝ) - τ (L.sub k)) = w - τ (L.sub k) by ring]
      at h
  exact hconv.eventually_quadratic_bounds hK hε

/-- **Times of the window off `E_∞` are eventually embedded for the flows `X^{idx k}`.** -/
theorem eventually_mem_times_some {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hwE : w ∉ D.E) :
    ∀ᶠ k in atTop, w ∈ C.times (some (D.idx k)) := by
  have hwI : w ∈ I none := (P none).subset (D.times_none hw)
  have hS := D.timewise w ⟨hwI, hwE⟩ id strictMono_id
  obtain ⟨-, hev, -⟩ := hS.converges w w (by simpa using hwI)
  exact hev.mono fun n hn =>
    (hn.2 ⟨mem_union_right _ (mem_singleton w), left_mem_Icc.2 le_rfl⟩).1

/-- **The slice maps are `1`-Lipschitz for the pulled-back metrics**: `d^{idx k}_w(φ_{k,w}(p),
φ_{k,w}(q)) ≤ d_{φ_k^* g^{idx k}_w}(p, q)` (Definition 9.11(3) and the field `dist_le`). -/
theorem edist_slice_le (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (p q : L.domain) :
    edist (D.slice k hw p) (D.slice k hw q) ≤
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q :=
  ((D.chart k).edist_slice_le_riemannianEDistOf _ _ _).trans (D.dist_le k w hw p q)

/-- **At an intrinsic time the slice maps are isometric at distance `< ρ₀`** for the pulled-back
metrics: chart balls agree at intrinsic times
(`RegularChart.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt`), and chart balls of radius
`ρ₀` about points of the closure of `M'` lift isometrically into the limit domain (the field
`room`). -/
theorem edist_slice_eq_riemannianEDistOf (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (hint : (P (some (D.idx k))).flow.IsIntrinsicAt ⟨w, D.times_some k hw⟩) {p : L.domain}
    (hp : p ∈ closure D.space) (q : L.domain)
    (h : edist (D.slice k hw p) (D.slice k hw q) < ENNReal.ofReal D.ρ₀) :
    edist (D.slice k hw p) (D.slice k hw q) =
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q := by
  have ht : w ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw)).1
  have hacc : MetricFlow.IsLeftAccumulationTime (P (some (D.idx k))).times w := by
    intro ε hε
    refine ⟨max (w - ε / 2) ((D.lo + w) / 2), D.times_some k ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (show D.lo < (D.lo + w) / 2 by linarith [hw.1]).trans_le (le_max_right _ _)
    · exact (max_lt (by linarith) (by linarith [hw.1])).trans hw.2
    · exact (show w - ε < w - ε / 2 by linarith).trans_le (le_max_left _ _)
    · exact max_lt (by linarith) (by linarith [hw.1])
  obtain ⟨hcpt, hlift⟩ := D.room k w hw p hp
  obtain ⟨z, hz, hdz⟩ := (D.chart k).exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt
    (t := ⟨w, D.times_some k hw⟩) ht hacc hint hcpt subset_closure h
  have hzq : z = D.toCarrier k q := (D.chart k).injective_slice _ hz
  subst hzq
  obtain ⟨q', hq', hdq'⟩ := hlift (D.toCarrier k q) (hdz.trans_lt h)
  rw [D.injective_toCarrier k hq'] at hdq'
  exact hdz.symm.trans hdq'.symm

/-- **Claim 9.23.3, first step: points carrying mass subconverge in the limit slice.** At a good
time `w` and a point `p` of `M'`, along any subsequence `ψ` there are a further subsequence `ψ'`
and a point `x ∈ X^∞_w` with `φ^{idx k}_w(φ_{k,w}(p)) → φ^∞_w(x)` in `Z_w`: the balls about the
slice points keep conjugate heat mass bounded below (`MassPos`, Claim 9.23.2), and the measures
converge in `W₁` at the time-wise time `w` (Claim 9.23.1, Lemma 6.9), so the mass compactness
`Correspondence.exists_subseq_tendsto_embedding_of_measure_ball` applies. -/
theorem exists_subseq_tendsto_embedding (hmass : D.MassPos) {w : ℝ} (hgood : D.IsGoodTime w)
    {p : L.domain} (hp : p ∈ D.space) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ x : (P none).flow.Slice ⟨w, D.times_none hgood.1⟩,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ hc : w ∈ C.times (some (D.idx (ψ (ψ' j)))),
        dist (C.embedding (some (D.idx (ψ (ψ' j)))) ⟨w, hc⟩ (D.slice (ψ (ψ' j)) hgood.1 p))
          (C.embedding none ⟨w, hgood.2.2.1⟩ x) < ε := by
  classical
  have hw := hgood.1
  have hC := hgood.2.2.1
  -- `W₁` convergence at `w` along `ψ` (Claim 9.23.1)
  have hS := D.timewise w ⟨(P none).subset (D.times_none hw), hgood.2.1⟩ ψ hψ
  obtain ⟨hC', hev, hW⟩ :=
    hS.converges.conjugateFlowConvergesWithinOnCompacts.exists_tendsto_at (t := w)
      (mem_union_right _ (mem_singleton w)) (D.times_none hw)
  have hevC : ∀ᶠ n in atTop, w ∈ C.times (some (D.idx (ψ n))) := hev.mono fun n hn => hn.2
  set ν := ((P none).conjugate.probability ⟨w, D.times_none hw⟩).map (C.embedding none ⟨w, hC⟩)
    with hνdef
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ → ProbabilityMeasure (C.Space ⟨w, C.subset_ambient none hC⟩),
      ∀ n (hc : w ∈ C.times (some (D.idx (ψ n)))), μ n =
        ((P (some (D.idx (ψ n)))).conjugate.probability ⟨w, D.times_some (ψ n) hw⟩).map
          (C.embedding (some (D.idx (ψ n))) ⟨w, hc⟩) :=
    ⟨fun n => if hc : w ∈ C.times (some (D.idx (ψ n))) then
      ((P (some (D.idx (ψ n)))).conjugate.probability ⟨w, D.times_some (ψ n) hw⟩).map
        (C.embedding (some (D.idx (ψ n))) ⟨w, hc⟩) else ν, fun n hc => dite_eq_left hc⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → C.Space ⟨w, C.subset_ambient none hC⟩,
      ∀ n (hc : w ∈ C.times (some (D.idx (ψ n)))),
        z n = C.embedding (some (D.idx (ψ n))) ⟨w, hc⟩ (D.slice (ψ n) hw p) :=
    ⟨fun n => if hc : w ∈ C.times (some (D.idx (ψ n))) then
      C.embedding (some (D.idx (ψ n))) ⟨w, hc⟩ (D.slice (ψ n) hw p) else
      C.embedding none ⟨w, hC⟩
        (Classical.choice ((P none).conjugate.probability ⟨w, D.times_none hw⟩).nonempty),
      fun n hc => dite_eq_left hc⟩
  have hμ : Tendsto (fun n => wassersteinOnePrimal (μ n) ν) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [hW ε hε, hev] with n hn hn'
    rw [hμdef n hn'.2]
    exact hn hn'.1 hn'.2
  -- the mass lower bound (Claim 9.23.2)
  have hmass' : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ m : ℝ≥0∞, 0 < m ∧
      ∀ᶠ n in atTop, m ≤ (μ n : Measure _) (Metric.ball (z n) ρ) := by
    intro ρ hρ _
    obtain ⟨m, hm, hevm⟩ := hmass w hw p hp ρ hρ
    refine ⟨m, hm, ?_⟩
    filter_upwards [hψ.tendsto_atTop.eventually hevm, hevC] with n hn hc
    rw [hμdef n hc, hzdef n hc, toMeasure_map, Measure.map_apply (C.measurable_embedding _ _)
      Metric.isOpen_ball.measurableSet, (C.isometry_embedding _ _).preimage_ball]
    exact hn
  obtain ⟨φ, hφ, x, hlim⟩ :=
    MetricFlow.Correspondence.exists_subseq_tendsto_embedding_of_measure_ball C none ⟨w, hC⟩
      ((P none).conjugate.probability ⟨w, D.times_none hw⟩) hμ one_pos hmass'
  refine ⟨φ, hφ, x, fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with j hj hc
  rw [hzdef (φ j) hc] at hj
  exact hj

/-- **Claim 9.23.3** (`Cl_construct_chi_infty_t`, corrected form; **C on `MassPos`**: the mass
input `MassPos` is a hypothesis). Let `w` be a good time of the window. Along any
subsequence `ρ` there are a further subsequence `ρ'` and a map `f = φ_{∞,w} : M' → X^∞_w` such
that
- `φ^{idx k}_w ∘ φ_{k,w} → φ^∞_w ∘ f` in `Z_w` along `ρ ∘ ρ'`, uniformly on every compact subset of
  `M'`;
- `f` is `1`-Lipschitz for `d_{g'_w}`;
- `f` is an isometry at short range: `d^∞_w(f p, f q) < δ → d^∞_w(f p, f q) = d_{g'_w}(p, q)`, for
  one `δ > 0` (the uniform form of "local isometry", replacing "after shrinking `r_*`");
- `f` is a homeomorphism onto its image. -/
theorem exists_limitSlice (hmass : D.MassPos) {w : ℝ} (hgood : D.IsGoodTime w) (ρ : ℕ → ℕ)
    (hρ : StrictMono ρ) :
    ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧
      ∃ f : D.space → (P none).flow.Slice ⟨w, D.times_none hgood.1⟩,
      (∀ K (hKs : K ⊆ D.space), IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ hc : w ∈ C.times (some (D.idx (ρ (ρ' j)))), ∀ p (hp : p ∈ K),
          dist (C.embedding (some (D.idx (ρ (ρ' j)))) ⟨w, hc⟩
              (D.slice (ρ (ρ' j)) hgood.1 p))
            (C.embedding none ⟨w, hgood.2.2.1⟩ (f ⟨p, hKs hp⟩)) < ε) ∧
      (∀ p q : D.space, edist (f p) (f q) ≤
        riemannianEDistOf (D.limitMetric w) (p : L.domain) q) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p q : D.space, edist (f p) (f q) < ENNReal.ofReal δ →
        edist (f p) (f q) = riemannianEDistOf (D.limitMetric w) (p : L.domain) q) ∧
      Topology.IsEmbedding f := by
  classical
  have hw := hgood.1
  have hC := hgood.2.2.1
  have hevC := D.eventually_mem_times_some hw hgood.2.1
  obtain ⟨G₀, hGdef⟩ : ∃ G₀ : ℕ → L.domain → C.Space ⟨w, C.subset_ambient none hC⟩,
      ∀ k (hc : w ∈ C.times (some (D.idx k))) p,
        G₀ k p = C.embedding (some (D.idx k)) ⟨w, hc⟩ (D.slice k hw p) :=
    ⟨fun k p => if hc : w ∈ C.times (some (D.idx k)) then
      C.embedding (some (D.idx k)) ⟨w, hc⟩ (D.slice k hw p) else
      C.embedding none ⟨w, hC⟩
        (Classical.choice ((P none).conjugate.probability ⟨w, D.times_none hw⟩).nonempty),
      fun k hc p => dite_eq_left hc⟩
  have hlip : ∀ᶠ j in atTop, ∀ p q : L.domain, edist (G₀ (ρ j) p) (G₀ (ρ j) q) ≤
      riemannianEDistOf (L.pullback (ρ j) (w - τ (L.sub (ρ j)))) p q := by
    filter_upwards [hρ.tendsto_atTop.eventually hevC] with j hc p q
    rw [hGdef _ hc, hGdef _ hc, (C.isometry_embedding _ _).edist_eq]
    exact D.edist_slice_le (ρ j) hw p q
  have hshort : ∀ᶠ j in atTop, ∀ p ∈ D.space, ∀ q ∈ D.space,
      edist (G₀ (ρ j) p) (G₀ (ρ j) q) < ENNReal.ofReal D.ρ₀ →
        edist (G₀ (ρ j) p) (G₀ (ρ j) q) =
          riemannianEDistOf (L.pullback (ρ j) (w - τ (L.sub (ρ j)))) p q := by
    filter_upwards [hρ.tendsto_atTop.eventually hevC] with j hc p hp q _ hpq
    rw [hGdef _ hc, hGdef _ hc, (C.isometry_embedding _ _).edist_eq] at hpq ⊢
    exact D.edist_slice_eq_riemannianEDistOf (ρ j) hw (hgood.2.2.2.2 (ρ j)) (subset_closure hp)
      q hpq
  have hsub : ∀ p ∈ D.space, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      ∃ x : (P none).flow.Slice ⟨w, D.times_none hw⟩,
        Tendsto (fun j => G₀ (ρ (ψ (ψ' j))) p) atTop (𝓝 (C.embedding none ⟨w, hC⟩ x)) := by
    intro p hp ψ hψ
    obtain ⟨ψ', hψ', x, hx⟩ := D.exists_subseq_tendsto_embedding hmass hgood hp (ρ ∘ ψ)
      (hρ.comp hψ)
    refine ⟨ψ', hψ', x, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [hx ε hε, ((hρ.comp hψ).comp hψ').tendsto_atTop.eventually hevC] with j hj hc
    have hc' : w ∈ C.times (some (D.idx (ρ (ψ (ψ' j))))) := hc
    rw [hGdef _ hc']
    exact hj hc'
  obtain ⟨ρ', hρ', f, h1, h2, h3, h4⟩ := exists_subseq_tendsto_isometry_short (D.limitMetric w)
    (gs := fun j => L.pullback (ρ j) (w - τ (L.sub (ρ j))))
    (fun K hK ε hε => hρ.tendsto_atTop.eventually (D.eventually_quadratic_bounds hw hK hε))
    D.isCompact_closure_space (C.isometry_embedding none ⟨w, hC⟩) hlip D.ρ₀_pos hshort hsub
  refine ⟨ρ', hρ', f, fun K hKs hK ε hε => ?_, h2, h3, h4⟩
  filter_upwards [h1 K hKs hK ε hε] with j hj hc p hp
  rw [← hGdef _ hc]
  exact hj p hp

end Realization

/-! ### The diagonal over a countable dense set of good times -/

variable {D : Realization P C J H L τ xInf xs}

/-- **The limit maps `φ_{∞,w}` on a countable dense set `Q` of good times**, along one diagonal
subsequence `d` (the output of Claim 9.23.3 at every `w ∈ Q`, l.5627 of the proof of
Lemma 9.23; the input of Claims 9.23.4 and 9.23.5). -/
structure LimitMap (D : Realization P C J H L τ xInf xs) where
  /-- The countable dense set of good times. -/
  Q : Set ℝ
  /-- `Q` is countable. -/
  countable_Q : Q.Countable
  /-- Every time of `Q` is good. -/
  good : ∀ w ∈ Q, D.IsGoodTime w
  /-- `Q` is dense in the window. -/
  dense : Ioo D.lo D.hi ⊆ closure Q
  /-- The diagonal subsequence. -/
  d : ℕ → ℕ
  /-- The diagonal subsequence is strictly increasing. -/
  strictMono_d : StrictMono d
  /-- The limit maps `φ_{∞,w} : M' → X^∞_w`. -/
  map : ∀ w (hw : w ∈ Q), D.space → (P none).flow.Slice ⟨w, D.times_none (good w hw).1⟩
  /-- The embedded slice maps converge to the embedded limit maps along `d`, uniformly on every
  compact subset of `M'`. -/
  tendsto : ∀ w (hw : w ∈ Q), ∀ K (hKs : K ⊆ D.space), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ hc : w ∈ C.times (some (D.idx (d j))), ∀ p (hp : p ∈ K),
      dist (C.embedding (some (D.idx (d j))) ⟨w, hc⟩ (D.slice (d j) (good w hw).1 p))
        (C.embedding none ⟨w, (good w hw).2.2.1⟩ (map w hw ⟨p, hKs hp⟩)) < ε
  /-- The limit maps are `1`-Lipschitz for `d_{g'_w}`. -/
  edist_le : ∀ w (hw : w ∈ Q), ∀ p q : D.space,
    edist (map w hw p) (map w hw q) ≤ riemannianEDistOf (D.limitMetric w) (p : L.domain) q
  /-- The limit maps are isometries at short range. -/
  isometry_short : ∀ w (hw : w ∈ Q), ∃ δ : ℝ, 0 < δ ∧ ∀ p q : D.space,
    edist (map w hw p) (map w hw q) < ENNReal.ofReal δ →
      edist (map w hw p) (map w hw q) = riemannianEDistOf (D.limitMetric w) (p : L.domain) q
  /-- The limit maps are topological embeddings. -/
  isEmbedding : ∀ w (hw : w ∈ Q), Topology.IsEmbedding (map w hw)

namespace Realization

variable (D)

/-- **The limit maps exist** (Claim 9.23.3 at every time of a countable dense set `Q` of good
times, and the diagonal subsequence over `Q`; **C on `MassPos`**). -/
theorem exists_limitMap (hmass : D.MassPos) : Nonempty (LimitMap D) := by
  obtain ⟨Q, hQc, hQg, hQd⟩ := D.exists_countable_dense_isGoodTime
  have hQne : Q.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 D.lo_lt_hi
    by_contra hQ
    have h := hQd hx
    rw [not_nonempty_iff_eq_empty.1 hQ, closure_empty] at h
    exact h
  obtain ⟨q, hq⟩ := hQc.exists_eq_range hQne
  have hqQ (k : ℕ) : q k ∈ Q := hq ▸ mem_range_self k
  -- the property of a subsequence at one time of `Q`
  let Pr : ∀ w, w ∈ Q → (ℕ → ℕ) → Prop := fun w hw φ =>
    ∃ f : D.space → (P none).flow.Slice ⟨w, D.times_none (hQg w hw).1⟩,
      (∀ K (hKs : K ⊆ D.space), IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ hc : w ∈ C.times (some (D.idx (φ j))), ∀ p (hp : p ∈ K),
          dist (C.embedding (some (D.idx (φ j))) ⟨w, hc⟩ (D.slice (φ j) (hQg w hw).1 p))
            (C.embedding none ⟨w, (hQg w hw).2.2.1⟩ (f ⟨p, hKs hp⟩)) < ε) ∧
      (∀ p q : D.space, edist (f p) (f q) ≤
        riemannianEDistOf (D.limitMetric w) (p : L.domain) q) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p q : D.space, edist (f p) (f q) < ENNReal.ofReal δ →
        edist (f p) (f q) = riemannianEDistOf (D.limitMetric w) (p : L.domain) q) ∧
      Topology.IsEmbedding f
  obtain ⟨d, hd, hdk⟩ := exists_strictMono_diagonal (P := fun k φ => Pr (q k) (hqQ k) φ)
    (fun k φ hφ => D.exists_limitSlice hmass (hQg (q k) (hqQ k)) φ hφ)
    (fun k φ _ ⟨f, hf1, hf2, hf3, hf4⟩ ψ hψ =>
      ⟨f, fun K hKs hK ε hε => hψ.tendsto_atTop.eventually (hf1 K hKs hK ε hε), hf2, hf3, hf4⟩)
  have hall : ∀ w (hw : w ∈ Q), Pr w hw d := by
    intro w hw
    obtain ⟨k, rfl⟩ : ∃ k, q k = w := by
      rw [hq] at hw
      exact hw
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hdk k
    refine ⟨f, fun K hKs hK ε hε => ?_, hf2, hf3, hf4⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf1 K hKs hK ε hε)
    refine eventually_atTop.2 ⟨N + k, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ j by omega)
    exact hN i (by omega)
  choose map hmap using hall
  exact ⟨{ Q := Q
           countable_Q := hQc
           good := hQg
           dense := hQd
           d := d
           strictMono_d := hd
           map := map
           tendsto := fun w hw => (hmap w hw).1
           edist_le := fun w hw => (hmap w hw).2.1
           isometry_short := fun w hw => (hmap w hw).2.2.1
           isEmbedding := fun w hw => (hmap w hw).2.2.2 }⟩

end Realization

end Realization

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
