/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Geometry.Metric.ExplicitPathLength
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import DifferentialGeometry.Geometry.Metric.Family.Measurable
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# Proposition 9.17(c) by the flow-back route

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.17(c) (`Prop_RR_intrinsic`, arXiv 2008.09298v2): for an `H`-concentrated, almost
always intrinsic metric flow over a left-open interval `I`, if the ball `B_{g_t}(x, r)` of the
regular slice `R_t` is relatively compact in `R_t`, then `B_{g_t}(x, r) = B(x, r)` and
`d_{g_t} = d_t` on it. Here `d_{g_t}` is `regularSliceEDist` and the assertion is
`RegularBallsAgree` / `RegularBallsAgreeAt` (modules `RegularPartIntrinsic`,
`RegularChartIntrinsic`).

## Main results

- `regularBallsAgree_of_localInitialRegularity`: journal Proposition 9.17(c) for every
  `H`-concentrated, almost always intrinsic metric flow over a left-open interval, conditional
  only on the named analytic statement `LocalInitialRegularity` (which gives the time
  independence of slice transitions, `transitionsTimeIndependent_of_isHConcentrated`). That
  statement is proved (`RicciFlow.Analysis.Heat.localInitialRegularity`, IC-31); the
  unconditional form is `regularBallsAgree_of_isHConcentrated` (module
  `RegularPartUnconditional`).
- `regularBallsAgree_of_transitionsTimeIndependent` and
  `regularBallsAgreeAt_of_transitionsTimeIndependent` (**C**): the same with
  `TransitionsTimeIndependent` (the remaining content of Claim 9.12.1) as the hypothesis.
- `regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent`: the estimate behind it,
  `d_{g_t}(x, y) ≤ L d_t(x, y)` for every `L > 1` with `L d_t(x, y) < r`.

The flow-back lemmas:
- `RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent`: chart worldlines that meet at one
  time of a common time interval agree on all of it (uniqueness of integral curves of `∂_t`,
  by connectedness of the interval); `WorldlineLink` (points joined by a chart worldline over
  `[s, t]`) is therefore a partial bijection (`WorldlineLink.eq_iff`).
- `exists_flowBack`: a compact `K ⊆ R_t` flows back over a uniform time window: a compact worldline
  tube `Q ⊆ R` through `K`, and at each earlier time `s` a compact set of `X_s` containing the
  linked points, covered by open sets on which the backward map to time `t` is locally
  `L`-Lipschitz from `d_s` to `d_{g_t}`.
- `RegularChart.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul` and its general form
  `RicciFlow.Geometry.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul`: the metrics
  `g'_s` and `g'_t` of a smooth family are locally `L`-comparable in distance as `s → t`,
  uniformly on compact sets (from `eventually_one_sub_mul_inner_le_inner_of_continuousOn` and the
  local comparison `exists_mem_nhds_riemannianEDistOf_le_of_inner_le`).
- `RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path`: transport of a path along a locally
  Lipschitz relation, by a Lebesgue number and a uniform partition.

## The route (review R-917 of IC-16, advisory A7)

Let `y ∈ X_t` with `d_t(x, y) < r`, and `K ⊆ R_t` compact containing `B_{g_t}(x, r)`. Take
intrinsic times `s_n ↗ t` (Theorem 8.2) and `H`-centers `z_{1,n}`, `z_{2,n}` of `x`, `y` at
`s_n`, so `d_{s_n}(z_{1,n}, z_{2,n}) ≤ d_t(x, y) + 2 √(H (t - s_n))`. Since `X_{s_n}` is a length
space there is a `d_{s_n}`-path from `z_{1,n}` to `z_{2,n}` of length close to `d_t(x, y)`.
Following chart worldlines back to time `t`, partition point by partition point, the path is
carried to a chain from a point `a_n` near `x` to a point `b_n ∈ K` with
`d_{g_t}(a_n, b_n) ≤ L · length`: at each step the chart at time `s_n` is a local isometry for
`d_{s_n}` (condition (3)), the chart metrics satisfy `g'_t ≤ L² g'_{s_n}` on compact chart
pieces, and `d_{g_t}` is at most the chart distance. The chain cannot leave `K`, because its
`d_{g_t}`-distance from `x` stays below `r`. The `H`-centers `z_{2,n} → y` are the worldline
points of `b_n ∈ K`, so they lie in the compact worldline tube `Q`; compact subsets of `R` are
closed (Theorem 9.12(e)), hence `y ∈ Q ∩ X_t ⊆ K ⊆ R_t`, and in a chart at `y` the points `b_n`
converge to `y`. Letting `n → ∞` and `L → 1` gives `d_{g_t}(x, y) ≤ d_t(x, y)`; (a) gives the
reverse inequality.

**Assessment of A7.** The advisory is correct for (c), and Lemma 9.19 is not needed for it. The
formal proof follows A7 with these refinements:
1. For (c) no margin is needed: `d_t(x, y) < r` is strict, so the compact set `K` of the
   hypothesis itself confines the chain. The margin of A1 is needed only for the ball form of
   (b), whose radius is exactly `d_t(x₁, x₂)`.
2. Step 3 of A7 (ball compactness around `H`-centers at nearby intrinsic times, followed by the
   intrinsic-time step at `s_n`) is not used. It needs `d_{g_{s_n}}`-balls of a radius uniform in
   `s_n`; at intrinsic times such a radius can be obtained by an extra first-exit argument for
   `g_{s_n}` along the backward worldline map (review R-917c of IC-25, advisory A2), which the
   direct transport avoids. Here the `d_{s_n}`-path is transported directly to time `t`;
   `d_{g_s}` never enters, and the local isometry is used only at the single time `s_n`, where its
   radius may depend on `s_n`.
3. Step 4 (near-shortest paths stay in the flowed-back set) is the partition argument of
   `exists_rel_le_mul_eLength_of_path`, a discrete first exit.
4. Step 5 (the pulled-back endpoint converges to `x₂`) needs no subsequence and no Hausdorff
   property of `X`: compactness of the worldline tube in `R`, closedness of compact subsets of `R`
   in `X`, and the localization of `H`-centers in charts (`eventually_notMem_of_isHCenter`,
   `RegularChart.eventually_exists_slice_eq_of_isHCenter`, review of Air CP1, IC-23) suffice.
5. "Flow back by `∂_t`" is realized chart-wise: worldlines are `s ↦ φ_s(p)` in regular charts,
   glued by `TransitionsTimeIndependent` over common time intervals. The global spacetime
   structure (`regularPartSpacetimeOfIsHConcentrated`) and second countability are not needed.

## Hypotheses

Besides the standing hypotheses of Proposition 9.17 (`H`-concentrated, almost always intrinsic,
`I` an interval without least element), the only hypothesis of
`regularBallsAgree_of_localInitialRegularity` is `LocalInitialRegularity` (local parabolic
regularity up to the initial time), used solely through `TransitionsTimeIndependent`. It is
proved by `RicciFlow.Analysis.Heat.localInitialRegularity` (IC-31), and
`regularBallsAgree_of_isHConcentrated` (module `RegularPartUnconditional`) states
Proposition 9.17(c) with exactly the paper's hypotheses. The comparison
of `g'_s` with `g'_t` on compact sets is proved here from the smoothness of the chart Ricci flow
(`IsRicciFlowOn.locallySmooth`).

## Not formalized here

- The ball form of (b) without the corrected limit hypothesis `hlsc`: given (c), it needs the
  margin of advisory A1 (a compact subset of `R_t` has a compact `η`-neighbourhood for `d_{g_t}`).
  Both are now formalized in `RegularPartIntrinsicK` (IC-130): the margin
  `exists_pos_regularBall_add_subset` and the remark
  `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_regularBall`.
- Lemma 9.19 and Proposition 9.16. The proof here removes the dependence of (c) on Lemma 9.19
  (the paper's proof of (c) uses Proposition 9.16(b) through Lemma 9.19 to show `y ∈ R_t`).
  Conversely, (c) discharges the alternative "Proposition 9.17(c) holds" in the extra hypothesis
  of Lemma 9.19(b), which is how the paper derives Proposition 9.16(b) from Lemma 9.19.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `eventually_one_sub_mul_inner_le_inner_of_continuousOn`
from `eventually_metric_quad_bounds` in `Geometry/Metric/FamilyComparison.lean`. Changes: one of the
two bounds, on a compact set `K`, for a family continuous on a set `T ⊆ ℝ`.
-/

open Set Filter Topology Bundle Manifold
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RicciFlow.Geometry

section MetricComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A continuous family of metrics is uniformly close from below on a compact set.** If
`(s, v) ↦ G_s(v, v)` is continuous on `T × TM` and `t ∈ T`, then for every compact `K ⊆ M` and
`ε > 0`, `(1 - ε) G_t ≤ G_s` on all tangent vectors over `K`, for all `s ∈ T` near `t`. The
proof is the tube lemma on the compact set of `G_t`-unit vectors over `K`. -/
theorem eventually_one_sub_mul_inner_le_inner_of_continuousOn
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {T : Set ℝ} {t : ℝ} (ht : t ∈ T)
    (hG : ContinuousOn (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      (G p.1).inner p.2.proj p.2.2 p.2.2) (T ×ˢ univ))
    {K : Set M} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[T] t, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (1 - ε) * (G t).inner x v v ≤ (G s).inner x v v := by
  set S : Set (MetricUnitTangent (G t)) := {u | MetricUnitTangent.base u ∈ K} with hSdef
  have hS : IsCompact S := metricUnitOn_compact (G t) hK
  have hcont : Continuous (fun p : T × MetricUnitTangent (G t) =>
      (G p.1).inner (MetricUnitTangent.base p.2) (MetricUnitTangent.vec p.2)
        (MetricUnitTangent.vec p.2)) :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p => ⟨p.1.2, mem_univ _⟩
  have hu : ∀ᶠ s : T in 𝓝 ⟨t, ht⟩, ∀ u ∈ S,
      1 - ε < (G (s : ℝ)).inner (MetricUnitTangent.base u) (MetricUnitTangent.vec u)
        (MetricUnitTangent.vec u) := by
    refine hS.eventually_forall_of_forall_eventually fun u _ => ?_
    apply (hcont.continuousAt (x := (⟨t, ht⟩, u))).eventually_const_lt
    simp only [MetricUnitTangent.unit]
    linarith
  rw [nhdsWithin_eq_map_subtype_coe ht, Filter.eventually_map]
  filter_upwards [hu] with s hs x hx v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, mul_zero, le_refl]
  set r := Real.sqrt ((G t).inner x v v) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr ((G t).pos x v hv)
  have hrr : r * r = (G t).inner x v v := Real.mul_self_sqrt ((G t).pos x v hv).le
  have hunit : (G t).inner x (r⁻¹ • v) (r⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hrr]
    field_simp
  let u : MetricUnitTangent (G t) := ⟨TotalSpace.mk' E x (r⁻¹ • v), hunit⟩
  have hb := hs u hx
  have heq : (G s).inner x v v = r * r * (G s).inner (MetricUnitTangent.base u)
      (MetricUnitTangent.vec u) (MetricUnitTangent.vec u) := by
    change (G s).inner x v v = r * r * (G s).inner x (r⁻¹ • v) (r⁻¹ • v)
    rw [metric_smul2]
    field_simp
  rw [heq, ← hrr]
  have hmul := mul_le_mul_of_nonneg_left hb.le (mul_nonneg hr.le hr.le)
  nlinarith only [hmul]

end MetricComparison

section LocalDistance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Local distance comparison from a pointwise comparison of metrics.** If `h ≤ Q g` as
quadratic forms on a neighbourhood `W` of `p`, then `d_h ≤ √Q d_g` between points near `p`.
Near-shortest `g`-paths between points of a small `g`-ball around `p` stay in `W`, where their
`h`-length is at most `√Q` times their `g`-length. -/
theorem exists_mem_nhds_riemannianEDistOf_le_of_inner_le (g h : SmoothRiemannianMetric I M)
    {p : M} {W : Set M} (hW : W ∈ 𝓝 p) {Q : ℝ} (hQ : 0 < Q)
    (hquad : ∀ x ∈ W, ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    ∃ N ∈ 𝓝 p, ∀ a ∈ N, ∀ b ∈ N,
      riemannianEDistOf h a b ≤ ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g a b := by
  obtain ⟨ρ, hρ, hball⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p hW
  have hc : Continuous fun a => riemannianEDistOf g p a :=
    Geometry.Riemannian.continuous_riemannianEDist g p
  have hp : riemannianEDistOf g p p < ENNReal.ofReal (ρ / 3) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  refine ⟨{a | riemannianEDistOf g p a < ENNReal.ofReal (ρ / 3)},
    (isOpen_lt hc continuous_const).mem_nhds hp, fun a ha b hb => ?_⟩
  have h3 : ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (2 * ρ / 3) = ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hab : riemannianEDistOf g a b < ENNReal.ofReal (2 * ρ / 3) := by
    calc riemannianEDistOf g a b ≤ riemannianEDistOf g a p + riemannianEDistOf g p b :=
          riemannianEDistOf_triangle g a p b
      _ < ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (ρ / 3) := by
          rw [riemannianEDistOf_comm g a p]
          exact ENNReal.add_lt_add ha hb
      _ = ENNReal.ofReal (2 * ρ / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have key : ∀ R, riemannianEDistOf g a b < R → R ≤ ENNReal.ofReal (2 * ρ / 3) →
      riemannianEDistOf h a b ≤ ENNReal.ofReal (Real.sqrt Q) * R := by
    intro R hR hRρ
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt g a b R hR
    have hstay : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ W := by
      intro s hs
      apply hball
      have h1' : riemannianEDistOf g a (γ s) ≤ riemannianPathELength g γ 0 s := by
        have := riemannianEDistOf_le_riemannianPathELength g γ
          (.of_contMDiffOn hγ.contMDiffOn) hs.1.le
        rwa [h0] at this
      have h2' : riemannianPathELength g γ 0 s ≤ riemannianPathELength g γ 0 1 :=
        riemannianPathELength_mono g γ le_rfl hs.2.le
      change riemannianEDistOf g p (γ s) ≤ ENNReal.ofReal ρ
      calc riemannianEDistOf g p (γ s) ≤ riemannianEDistOf g p a + riemannianEDistOf g a (γ s) :=
            riemannianEDistOf_triangle g p a (γ s)
        _ ≤ ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (2 * ρ / 3) :=
            add_le_add ha.le (h1'.trans (h2'.trans (hlen.le.trans hRρ)))
        _ = ENNReal.ofReal ρ := h3
    have hlenh := riemannianPathELength_le_of_quad h g hQ γ 0 1
      fun s hs v => hquad _ (hstay s hs) v
    have hd := riemannianEDistOf_le_riemannianPathELength h γ
      (.of_contMDiffOn hγ.contMDiffOn) zero_le_one
    rw [h0, h1] at hd
    exact hd.trans (hlenh.trans (by gcongr))
  by_contra hcon
  push Not at hcon
  have hc0 : ENNReal.ofReal (Real.sqrt Q) ≠ 0 := by
    simpa using Real.sqrt_pos.2 hQ
  have hct : ENNReal.ofReal (Real.sqrt Q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : riemannianEDistOf g a b <
      min (riemannianEDistOf h a b / ENNReal.ofReal (Real.sqrt Q))
        (ENNReal.ofReal (2 * ρ / 3)) := by
    refine lt_min ?_ hab
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm]
    exact hcon
  obtain ⟨R, hR₁, hR₂⟩ := exists_between hlt
  have h1 := key R hR₁ (hR₂.le.trans (min_le_right _ _))
  have h2 : ENNReal.ofReal (Real.sqrt Q) * R <
      ENNReal.ofReal (Real.sqrt Q) * (riemannianEDistOf h a b / ENNReal.ofReal (Real.sqrt Q)) :=
    ENNReal.mul_lt_mul_right hc0 hct (hR₂.trans_le (min_le_left _ _))
  rw [ENNReal.mul_div_cancel hc0 hct] at h2
  exact lt_irrefl _ (h1.trans_lt h2)

end LocalDistance

section FamilyDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

open RicciFlow.Analysis.Heat.Evolving in
/-- **The metrics of a smooth family are locally `L`-comparable in distance near each time,
uniformly on compact sets.** If `g` is locally smoothly extendible on `[c, d]` (as the chart Ricci
flows of regular charts are), `t ∈ [c, d]`, `K ⊆ M` is compact and `L > 1`, then for all
`s ∈ [c, d]` near `t`, every point of `K` has a neighbourhood on which
`d_{g_t} ≤ L d_{g_s}`. -/
theorem eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g c d) (hcd : c ≤ d) (ht : t ∈ Icc c d)
    {K : Set M} (hK : IsCompact K) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ s in 𝓝[Icc c d] t, ∀ p ∈ K, ∃ N ∈ 𝓝 p, ∀ a ∈ N, ∀ b ∈ N,
      riemannianEDistOf (g t) a b ≤ ENNReal.ofReal L * riemannianEDistOf (g s) a b := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hcont := (hg.metricFamilySmoothOn hcd).metricQuadratic_continuousOn_carrier
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hε : 0 < 1 - 1 / L ^ 2 := by
    have : 1 / L ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  filter_upwards [eventually_one_sub_mul_inner_le_inner_of_continuousOn g ht hcont hK' hε]
    with s hs p hp
  obtain ⟨N, hN, hle⟩ := exists_mem_nhds_riemannianEDistOf_le_of_inner_le (g s) (g t)
    (isOpen_interior.mem_nhds (hKK' hp)) (Q := L ^ 2) (by positivity) fun x hx v => by
      have h := hs x (interior_subset hx) v
      have hL2 : (0 : ℝ) < L ^ 2 := by positivity
      rw [show (1 : ℝ) - (1 - 1 / L ^ 2) = 1 / L ^ 2 by ring] at h
      have h2 := mul_le_mul_of_nonneg_left h hL2.le
      rwa [← mul_assoc, mul_one_div_cancel hL2.ne', one_mul] at h2
  refine ⟨N, hN, fun a ha b hb => ?_⟩
  have h := hle a ha b hb
  rwa [Real.sqrt_sq hL0.le] at h

end FamilyDistance

section Transport

/-- **Transport of a path along a locally Lipschitz relation.** Let `R` relate points of `X`
(with a function `D` satisfying the triangle inequality) to points of a metric space `Y`. Suppose
every point of a compact `S ⊆ Y` has an open neighbourhood `N` such that a point related to
`w₁ ∈ N` can be moved to a point related to `w₂ ∈ N` at `D`-cost `≤ L · d(w₁, w₂)`, and points
related to points of `A` lie in `S`. If `a₀` is related to `z₁`, every `a` with `D(a₀, a) < ρ`
lies in `A`, and `γ` is a path from `z₁` to `z₂` with `L · length(γ) < ρ`, then some `b` related
to `z₂` has `D(a₀, b) ≤ L · length(γ)`. A Lebesgue number of the cover of `S` and uniform
continuity cut `γ` into short steps; induction along the steps keeps the related points in `A`
(a discrete first exit argument). -/
theorem exists_rel_le_mul_eLength_of_path {X Y : Type*} [PseudoMetricSpace Y]
    (D : X → X → ℝ≥0∞) (hD : ∀ a b c, D a c ≤ D a b + D b c) (R : X → Y → Prop)
    {A : Set X} {S : Set Y} (hS : IsCompact S) (hAS : ∀ a ∈ A, ∀ w, R a w → w ∈ S)
    {L : ℝ≥0∞}
    (hloc : ∀ w ∈ S, ∃ N : Set Y, IsOpen N ∧ w ∈ N ∧ ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ a₁, R a₁ w₁ →
      ∃ a₂, R a₂ w₂ ∧ D a₁ a₂ ≤ L * edist w₁ w₂)
    {a₀ : X} {ρ : ℝ≥0∞} (hA : ∀ a, D a₀ a < ρ → a ∈ A) (hD₀ : D a₀ a₀ = 0)
    {z₁ z₂ : Y} (h₀ : R a₀ z₁) (γ : Path z₁ z₂) (hγ : L * γ.eLength < ρ) :
    ∃ b, R b z₂ ∧ D a₀ b ≤ L * γ.eLength := by
  choose! N hNo hwN hN using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hS (c := fun w : S => N w)
    (fun w => hNo w w.2) fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwN w hw⟩
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    γ.continuous_extend.continuousOn
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  set u : ℕ → ℝ := fun k => min (k / K) 1 with hu
  have hmono : Monotone u := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hKpos.le)
  have hu0 : u 0 = 0 := by simp [hu]
  have huK : u K = 1 := by simp [hu, div_self hKpos.ne']
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hstep : ∀ k, dist (γ.extend (u k)) (γ.extend (u (k + 1))) < δ := by
    intro k
    refine hηδ _ (huI k) _ (huI (k + 1)) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (K : ℝ) < η := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hη] at hK
      linarith
    exact (RicciFlow.Geometry.uniformPartition_step hKpos k).trans_lt h3
  set Sk : ℕ → ℝ≥0∞ := fun k =>
    ∑ j ∈ Finset.range k, edist (γ.extend (u (j + 1))) (γ.extend (u j)) with hSk
  have hSle : ∀ k, Sk k ≤ γ.eLength := fun k => eVariationOn.sum_le hmono huI
  have key : ∀ k, ∃ a, R a (γ.extend (u k)) ∧ D a₀ a ≤ L * Sk k := by
    intro k
    induction k with
    | zero =>
      refine ⟨a₀, by rwa [hu0, γ.extend_zero], ?_⟩
      rw [hD₀]
      exact bot_le
    | succ k ih =>
      obtain ⟨a, ha, hDa⟩ := ih
      have haA : a ∈ A := hA a (hDa.trans_lt ((mul_le_mul_right (hSle k) L).trans_lt hγ))
      have hwS : γ.extend (u k) ∈ S := hAS a haA _ ha
      obtain ⟨w, hw⟩ := hleb _ hwS
      have h1 : γ.extend (u k) ∈ N w := hw (Metric.mem_ball_self hδ)
      have h2 : γ.extend (u (k + 1)) ∈ N w := hw (by
        rw [Metric.mem_ball, dist_comm]
        exact hstep k)
      obtain ⟨a', ha', hDa'⟩ := hN w w.2 _ h1 _ h2 a ha
      refine ⟨a', ha', ?_⟩
      calc D a₀ a' ≤ D a₀ a + D a a' := hD a₀ a a'
        _ ≤ L * Sk k + L * edist (γ.extend (u (k + 1))) (γ.extend (u k)) := by
            rw [edist_comm]
            exact add_le_add hDa hDa'
        _ = L * Sk (k + 1) := by
            rw [← mul_add]
            congr 1
            exact (Finset.sum_range_succ _ k).symm
  obtain ⟨b, hb, hDb⟩ := key K
  rw [huK, γ.extend_one] at hb
  exact ⟨b, hb, hDb.trans (mul_le_mul_right (hSle K) L)⟩

end Transport

end RicciFlow.Geometry

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

/-- Two chart points at a common time have the same space-time image if and only if they have
the same slice image. -/
theorem toSpaceTime_eq_iff_slice_eq (φ ψ : F.RegularChart) {s : ℝ} (hφ : s ∈ φ.times)
    (hψ : s ∈ ψ.times) (p : φ.Carrier) (q : ψ.Carrier) :
    φ.toSpaceTime (p, ⟨s, hφ⟩) = ψ.toSpaceTime (q, ⟨s, hψ⟩) ↔
      φ.slice ⟨s, hφ⟩ p = ψ.slice ⟨s, hψ⟩ q :=
  ⟨slice_eq_of_toSpaceTime_eq φ ψ hφ hψ, fun h => by
    change (⟨⟨s, φ.times_subset hφ⟩, φ.slice ⟨s, hφ⟩ p⟩ : F.SpaceTime) = ⟨_, _⟩
    rw [h]⟩

/-- **Chart worldlines that meet once agree on a common time interval** (uniqueness of
integral curves of `∂_t`, chart-wise). If slice transitions are time independent, `[a, b]` lies in
the relative interiors of the intervals of two regular charts `φ`, `ψ`, and the worldlines
`s ↦ φ(p, s)`, `s ↦ ψ(q, s)` meet at one time of `[a, b]`, then they agree at every time of
`[a, b]`. The set of times of agreement is closed (the regular part is Hausdorff) and open
(`TransitionsTimeIndependent`), and `[a, b]` is connected. -/
theorem toSpaceTime_eq_of_transitionsTimeIndependent (hTI : F.TransitionsTimeIndependent)
    (φ ψ : F.RegularChart) {a b : ℝ} (hφ : Icc a b ⊆ φ.openTimes) (hψ : Icc a b ⊆ ψ.openTimes)
    {p : φ.Carrier} {q : ψ.Carrier} {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc a b) (hs₁ : s₁ ∈ Icc a b)
    (h : φ.toSpaceTime (p, ⟨s₀, (hφ hs₀).1⟩) = ψ.toSpaceTime (q, ⟨s₀, (hψ hs₀).1⟩)) :
    φ.toSpaceTime (p, ⟨s₁, (hφ hs₁).1⟩) = ψ.toSpaceTime (q, ⟨s₁, (hψ hs₁).1⟩) := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  let f : Icc a b → F.regularPart := fun u =>
    ⟨φ.toSpaceTime (p, ⟨u, (hφ u.2).1⟩), φ.isRegularPoint _ (hφ u.2).2⟩
  let g : Icc a b → F.regularPart := fun u =>
    ⟨ψ.toSpaceTime (q, ⟨u, (hψ u.2).1⟩), ψ.isRegularPoint _ (hψ u.2).2⟩
  have hf : Continuous f := (φ.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hg : Continuous g := (ψ.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hopen : IsOpen {u | f u = g u} := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hu' : φ.toSpaceTime (p, ⟨u, (hφ u.2).1⟩) = ψ.toSpaceTime (q, ⟨u, (hψ u.2).1⟩) :=
      congrArg Subtype.val hu
    obtain ⟨χ, U, hU, J, hJ, hχ⟩ := hTI φ ψ p q u (hφ u.2) (hψ u.2) hu'
    have huJ : (u : ℝ) ∈ J := mem_of_mem_nhdsWithin (φ.times_subset (hφ u.2).1) hJ
    have hχp : χ p = q := by
      have h1 := hχ p (mem_of_mem_nhds hU) u (hφ u.2).1 (hψ u.2).1 huJ
      exact congrArg Prod.fst (ψ.injective_toSpaceTime (hu'.symm.trans h1)).symm
    have hJ' : J ∈ 𝓝[Icc a b] (u : ℝ) :=
      nhdsWithin_mono _ (fun x hx => φ.times_subset (hφ hx).1) hJ
    rw [nhdsWithin_eq_map_subtype_coe u.2] at hJ'
    filter_upwards [hJ'] with v hv
    apply Subtype.ext
    change φ.toSpaceTime (p, ⟨v, (hφ v.2).1⟩) = ψ.toSpaceTime (q, ⟨v, (hψ v.2).1⟩)
    rw [hχ p (mem_of_mem_nhds hU) v (hφ v.2).1 (hψ v.2).1 hv, hχp]
  have hcl : IsClopen {u | f u = g u} := ⟨isClosed_eq hf hg, hopen⟩
  have huniv := hcl.eq_univ ⟨⟨s₀, hs₀⟩, Subtype.ext h⟩
  have hmem : (⟨s₁, hs₁⟩ : Icc a b) ∈ {u | f u = g u} := huniv ▸ mem_univ _
  exact congrArg Subtype.val hmem

end RegularChart

variable (F) in
/-- **Points linked by a chart worldline.** `a ∈ X_t` and `w ∈ X_s` are linked when there are a
regular chart `φ` whose relative interior contains `[s, t]` and a point `p` of its manifold with
`φ_t(p) = a` and `φ_s(p) = w`: `w` is the point of the worldline of `a` (an integral curve of
`∂_t`) at time `s`. For `s ≤ t`, given `TransitionsTimeIndependent`, this is a partial bijection
(`WorldlineLink.eq_iff`): the backward flow of `∂_t` read on slices. -/
def WorldlineLink (s t : I) (a : F.Slice t) (w : F.Slice s) : Prop :=
  ∃ (φ : F.RegularChart) (_ : Icc (s : ℝ) t ⊆ φ.openTimes) (p : φ.Carrier)
    (hs : (s : ℝ) ∈ φ.times) (ht : (t : ℝ) ∈ φ.times),
    φ.slice ⟨t, ht⟩ p = a ∧ φ.slice ⟨s, hs⟩ p = w

/-- A chart whose relative interior contains `[s, t]` links its own worldline points
`φ_t(p)` and `φ_s(p)`. -/
theorem RegularChart.worldlineLink (φ : F.RegularChart) {s t : I}
    (h : Icc (s : ℝ) t ⊆ φ.openTimes) (hs : (s : ℝ) ∈ φ.times) (ht : (t : ℝ) ∈ φ.times)
    (p : φ.Carrier) : F.WorldlineLink s t (φ.slice ⟨t, ht⟩ p) (φ.slice ⟨s, hs⟩ p) :=
  ⟨φ, h, p, hs, ht, rfl, rfl⟩

/-- **Worldline links are a partial bijection.** If slice transitions are time independent,
two linked pairs `(a, w)`, `(a', w')` over `[s, t]` have `a = a'` if and only if `w = w'`: both
links are chart worldlines over `[s, t]`, which agree at one end if and only if they agree at the
other (`RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent`). -/
theorem WorldlineLink.eq_iff (hTI : F.TransitionsTimeIndependent) {s t : I} (hst : s ≤ t)
    {a a' : F.Slice t} {w w' : F.Slice s} (h : F.WorldlineLink s t a w)
    (h' : F.WorldlineLink s t a' w') : a = a' ↔ w = w' := by
  obtain ⟨φ, hφ, p, hs, ht, rfl, rfl⟩ := h
  obtain ⟨ψ, hψ, q, hs', ht', rfl, rfl⟩ := h'
  have hsI : (s : ℝ) ∈ Icc (s : ℝ) t := ⟨le_rfl, hst⟩
  have htI : (t : ℝ) ∈ Icc (s : ℝ) t := ⟨hst, le_rfl⟩
  rw [← RegularChart.toSpaceTime_eq_iff_slice_eq, ← RegularChart.toSpaceTime_eq_iff_slice_eq]
  exact ⟨RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI φ ψ hφ hψ htI hsI,
    RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI φ ψ hφ hψ hsI htI⟩

namespace RegularChart

variable (φ : F.RegularChart)

/-- An admissible chart at a left-accumulation time `t` has times below `t`. -/
theorem exists_lt_mem_times {t : ℝ} (ht : t ∈ φ.openTimes) (hacc : IsLeftAccumulationTime I t) :
    ∃ c ∈ φ.times, c < t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ht.2
  obtain ⟨c, hcI, hc₁, hc₂⟩ := hacc ε hε
  refine ⟨c, hsub ⟨?_, hcI⟩, hc₂⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- **Uniform windows.** Near an admissible time `t`, from below, `[s, t]` lies in the relative
interior of the chart interval. -/
theorem eventually_Icc_subset_openTimes (hI : I.OrdConnected) {t : ℝ} (htI : t ∈ I)
    (ht : t ∈ φ.openTimes) : ∀ᶠ s in 𝓝[<] t, s ∈ I → Icc s t ⊆ φ.openTimes := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (φ.openTimes_mem_nhdsWithin t ht)
  filter_upwards [Ioo_mem_nhdsLT (show t - ε < t by linarith)] with s hs hsI r hr
  refine hsub ⟨?_, hI.out hsI htI hr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hr.1, hr.2, hs.1]

/-- **The chart metrics `g'_s` and `g'_t` are locally `L`-comparable near `t`, uniformly on a
compact set.** -/
theorem eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul {c t : ℝ} (hc : c ∈ φ.times)
    (ht : t ∈ φ.times) (hct : c < t) {K : Set φ.Carrier} (hK : IsCompact K) {L : ℝ}
    (hL : 1 < L) :
    ∀ᶠ s in 𝓝[<] t, ∀ p ∈ K, ∃ N ∈ 𝓝 p, ∀ a ∈ N, ∀ b ∈ N,
      riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b ≤
        ENNReal.ofReal L * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric s) a b := by
  have h := RicciFlow.Geometry.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul
    (φ.isRicciFlowOn.locallySmooth c hc t ht hct.le) hct.le ⟨hct.le, le_rfl⟩ hK hL
  exact h.filter_mono (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hct)
    Ioo_subset_Icc_self))

end RegularChart

/-- **Flow-back data for a compact subset of `R_t`.** Let slice transitions be time
independent, `I` an interval all of whose times are left-accumulation times, `K ⊆ R_t` compact
and `L > 1`. There are an earlier time `τ ∈ I` and a compact set `Q` of regular points (the tube
of chart worldlines through `K` over `[τ, t]`) with `Q ∩ X_t ⊆ K`, such that at every time
`s ∈ (τ, t)`:
- the worldline points of `K` at time `s` lie in `Q`;
- they lie in a compact `S ⊆ X_s`, every point of which has an open neighbourhood `N` such that a
  point linked to `w₁ ∈ N` moves to a point linked to `w₂ ∈ N` at `d_{g_t}`-cost at most
  `L d_s(w₁, w₂)`.

The proof covers `K` by finitely many admissible charts with compact pieces, takes a common time
window (`RegularChart.eventually_Icc_subset_openTimes`) on which the chart metrics satisfy
`d_{g'_t} ≤ L d_{g'_s}` locally
(`RegularChart.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul`), and uses condition
(3) at time `s` and the chart bound `d_{g_t} ≤ d_{g'_t}`. -/
theorem exists_flowBack (hTI : F.TransitionsTimeIndependent) (hI : I.OrdConnected)
    (hacc : ∀ s : I, IsLeftAccumulationTime I s) {t : I} {K : Set (F.Slice t)}
    (hK : IsCompact K) (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart) {L : ℝ}
    (hL : 1 < L) :
    ∃ τ : I, τ < t ∧ ∃ Q : Set F.SpaceTime, IsCompact Q ∧ Q ⊆ F.regularPart ∧
      (∀ y : F.Slice t, (⟨t, y⟩ : F.SpaceTime) ∈ Q → y ∈ K) ∧
      ∀ s : I, τ < s → s < t →
        (∀ a ∈ K, ∀ w, F.WorldlineLink s t a w → (⟨s, w⟩ : F.SpaceTime) ∈ Q) ∧
        ∃ S : Set (F.Slice s), IsCompact S ∧ (∀ a ∈ K, ∀ w, F.WorldlineLink s t a w → w ∈ S) ∧
          ∀ w ∈ S, ∃ N : Set (F.Slice s), IsOpen N ∧ w ∈ N ∧ ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ a₁,
            F.WorldlineLink s t a₁ w₁ → ∃ a₂, F.WorldlineLink s t a₂ w₂ ∧
              F.regularSliceEDist t a₁ a₂ ≤ ENNReal.ofReal L * edist w₁ w₂ := by
  classical
  -- admissible charts at the points of `K`, and compact neighbourhoods in them
  have hch : ∀ z : K, ∃ (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.openTimes) (p : φ.Carrier),
      φ.slice ⟨t, ht.1⟩ p = z := fun z => F.exists_slice_eq_of_mem_regularPart (hKR z z.2)
  choose φ htφ p hp using hch
  have hD : ∀ z : K, ∃ D : Set (φ z).Carrier, IsCompact D ∧ D ∈ 𝓝 (p z) := fun z => by
    have : LocallyCompactSpace (φ z).Carrier :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡 (φ z).dim)
    exact exists_compact_mem_nhds (p z)
  choose D hDc hDn using hD
  -- a finite subcover of `K` by the open chart images
  set V : K → Set (F.Slice t) := fun z => (φ z).slice ⟨t, (htφ z).1⟩ '' interior (D z)
    with hVdef
  have hVo : ∀ z, IsOpen (V z) := fun z =>
    (φ z).isOpenMap_slice (htφ z).1 (hacc t) _ isOpen_interior
  have hKV : K ⊆ ⋃ z, V z := fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, p ⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hDn _), hp _⟩
  obtain ⟨fs, hfs⟩ := hK.elim_finite_subcover V hVo hKV
  -- uniform windows and uniform metric comparison along `𝓝[<] t`
  have hc : ∀ z : K, ∃ c ∈ (φ z).times, c < t := fun z =>
    (φ z).exists_lt_mem_times (htφ z) (hacc t)
  choose c hcm hct using hc
  have hev : ∀ᶠ s in 𝓝[<] (t : ℝ), ∀ z ∈ fs, (s ∈ I → Icc s t ⊆ (φ z).openTimes) ∧
      ∀ q ∈ D z, ∃ N ∈ 𝓝 q, ∀ α ∈ N, ∀ β ∈ N,
        riemannianEDistOf (I := 𝓡 (φ z).dim) ((φ z).metric t) α β ≤
          ENNReal.ofReal L * riemannianEDistOf (I := 𝓡 (φ z).dim) ((φ z).metric s) α β := by
    rw [Filter.eventually_all_finset]
    intro z _
    exact ((φ z).eventually_Icc_subset_openTimes hI t.2 (htφ z)).and
      ((φ z).eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul (hcm z) (htφ z).1
        (hct z) (hDc z) hL)
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨τ₀, hτ₀I, hlτ, hτt⟩ := hacc t ((t : ℝ) - l) (by linarith [mem_Iio.1 hl])
  have hlτ' : l < τ₀ := by linarith
  have hwin : ∀ z ∈ fs, Icc τ₀ (t : ℝ) ⊆ (φ z).openTimes := fun z hz =>
    ((hlsub ⟨hlτ', hτt⟩) z hz).1 hτ₀I
  -- the compact set `Q` of the worldlines through `K` over `[τ₀, t]`
  set E : ∀ z : K, Set (φ z).Carrier := fun z => D z ∩ (φ z).slice ⟨t, (htφ z).1⟩ ⁻¹' K
    with hEdef
  have hEc : ∀ z, IsCompact (E z) := fun z =>
    (hDc z).inter_right (hK.isClosed.preimage ((φ z).continuous_slice _))
  set Ts : ∀ z : K, Set (φ z).times := fun z => ((↑) : (φ z).times → ℝ) ⁻¹' Icc τ₀ t
    with hTsdef
  have hTc : ∀ z ∈ fs, IsCompact (Ts z) := fun z hz => by
    rw [hTsdef, Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun r hr => (hwin z hz hr).1]
    exact isCompact_Icc
  set Q : Set F.SpaceTime := ⋃ z ∈ fs, (φ z).toSpaceTime '' (E z ×ˢ Ts z) with hQdef
  -- every point of `K` is a chart point of the subcover
  have hKfs : ∀ a ∈ K, ∃ z ∈ fs, ∃ q ∈ E z, (φ z).slice ⟨t, (htφ z).1⟩ q = a := by
    intro a ha
    obtain ⟨z, hz, q, hq, rfl⟩ := mem_iUnion₂.1 (hfs ha)
    exact ⟨z, hz, q, ⟨interior_subset hq, ha⟩, rfl⟩
  refine ⟨⟨τ₀, hτ₀I⟩, hτt, Q, ?_, ?_, ?_, ?_⟩
  · exact fs.isCompact_biUnion fun z hz =>
      ((hEc z).prod (hTc z hz)).image (φ z).isOpenEmbedding_toSpaceTime.continuous
  · intro x hx
    obtain ⟨z, hz, ⟨q, u⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion₂.1 hx
    exact (φ z).isRegularPoint (q, u) (hwin z hz hu).2
  · intro y hy
    obtain ⟨z, hz, ⟨q, u⟩, ⟨hq, hu⟩, heq⟩ := mem_iUnion₂.1 hy
    obtain ⟨-, hy'⟩ := (φ z).eq_slice_of_toSpaceTime_eq (t := ⟨t, (htφ z).1⟩) heq
    rw [← hy']
    exact hq.2
  intro s hτs hst
  have hτs' : τ₀ < s := hτs
  have hst' : (s : ℝ) < t := hst
  have hsIcc : Icc (s : ℝ) t ⊆ Icc τ₀ t := Icc_subset_Icc_left hτs'.le
  have hwins : ∀ z ∈ fs, Icc (s : ℝ) t ⊆ (φ z).openTimes := fun z hz =>
    hsIcc.trans (hwin z hz)
  have hsφ : ∀ z ∈ fs, (s : ℝ) ∈ (φ z).times := fun z hz =>
    (hwins z hz ⟨le_rfl, hst'.le⟩).1
  -- linked points of `K` are worldline points of the subcover
  have hlink : ∀ a ∈ K, ∀ w, F.WorldlineLink s t a w → ∃ z, ∃ hz : z ∈ fs, ∃ q ∈ E z,
      (φ z).slice ⟨t, (htφ z).1⟩ q = a ∧ (φ z).slice ⟨s, hsφ z hz⟩ q = w := by
    intro a ha w hw
    obtain ⟨z, hz, q, hq, rfl⟩ := hKfs a ha
    have hw' := (φ z).worldlineLink (hwins z hz) (hsφ z hz) (htφ z).1 q
    exact ⟨z, hz, q, hq, rfl, ((WorldlineLink.eq_iff hTI hst.le hw' hw).1 rfl)⟩
  refine ⟨?_, ?_⟩
  · intro a ha w hw
    obtain ⟨z, hz, q, hq, -, rfl⟩ := hlink a ha w hw
    exact mem_iUnion₂.2 ⟨z, hz, (q, ⟨s, hsφ z hz⟩), ⟨hq, hsIcc ⟨le_rfl, hst'.le⟩⟩, rfl⟩
  set Sz : K → Set (F.Slice s) := fun z =>
    if h : (s : ℝ) ∈ (φ z).times then (φ z).slice ⟨s, h⟩ '' E z else ∅ with hSzdef
  refine ⟨⋃ z ∈ fs, Sz z, fs.isCompact_biUnion fun z _ => ?_, ?_, ?_⟩
  · simp only [hSzdef]
    split_ifs with h
    · exact (hEc z).image ((φ z).continuous_slice _)
    · exact isCompact_empty
  · intro a ha w hw
    obtain ⟨z, hz, q, hq, -, rfl⟩ := hlink a ha w hw
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    simp only [hSzdef, dite_eq_left (hsφ z hz)]
    exact mem_image_of_mem _ hq
  · intro w hw
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
    simp only [hSzdef, dite_eq_left (hsφ z hz)] at hwz
    obtain ⟨q, hq, rfl⟩ := hwz
    obtain ⟨Nq, hNq, hcmp⟩ := ((hlsub ⟨hlτ'.trans hτs', hst'⟩) z hz).2 q hq.1
    obtain ⟨Uq, hUq, hiso⟩ := (φ z).localIsometry ⟨s, hsφ z hz⟩ q
    refine ⟨(φ z).slice ⟨s, hsφ z hz⟩ '' (interior Nq ∩ interior Uq),
      (φ z).isOpenMap_slice (hsφ z hz) (hacc s) _ (isOpen_interior.inter isOpen_interior),
      mem_image_of_mem _ ⟨mem_interior_iff_mem_nhds.2 hNq, mem_interior_iff_mem_nhds.2 hUq⟩,
      ?_⟩
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a₁ ha₁
    have hlα := (φ z).worldlineLink (hwins z hz) (hsφ z hz) (htφ z).1 α
    have hlβ := (φ z).worldlineLink (hwins z hz) (hsφ z hz) (htφ z).1 β
    have ha₁' : a₁ = (φ z).slice ⟨t, (htφ z).1⟩ α :=
      (WorldlineLink.eq_iff hTI hst.le ha₁ hlα).2 rfl
    refine ⟨_, hlβ, ?_⟩
    rw [ha₁', hiso α (interior_subset hα.2) β (interior_subset hβ.2)]
    exact (F.regularSliceEDist_le_riemannianEDistOf (φ z) (htφ z) α β).trans
      (hcmp α (interior_subset hα.1) β (interior_subset hβ.1))

/-- **The flow-back estimate behind Proposition 9.17(c).** Let `X` be `H`-concentrated and
almost always intrinsic over a left-open interval, with time-independent slice transitions. Let
`x ∈ R_t`, let `K ⊆ R_t` be compact and contain the ball `B_{g_t}(x, r)`, and let `L > 1` with
`L d_t(x, y) < r`. Then `d_{g_t}(x, y) ≤ L d_t(x, y)`. A near-shortest `d_{s_n}`-path between
`H`-centers of `x` and `y` at intrinsic times `s_n ↗ t` is transported to time `t` along chart
worldlines (`exists_flowBack`, `RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path`); the
worldline tube shows `y ∈ K`, and charts at `x` and `y` control the endpoints. -/
theorem regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) (hTI : F.TransitionsTimeIndependent) {t : I}
    {x y : F.Slice t} (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart) {r : ℝ}
    {K : Set (F.Slice t)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, (⟨t, z⟩ : F.SpaceTime) ∈ F.regularPart)
    (hball : ∀ z, F.regularSliceEDist t x z < ENNReal.ofReal r → z ∈ K) {L : ℝ} (hL : 1 < L)
    (hLr : ENNReal.ofReal L * edist x y < ENNReal.ofReal r) :
    F.regularSliceEDist t x y ≤ ENNReal.ofReal L * edist x y := by
  have hacc : ∀ s : I, IsLeftAccumulationTime I s := fun s =>
    isLeftAccumulationTime_of_ordConnected hI s
      (by obtain ⟨r, hr, hrs⟩ := hIl _ s.2; exact ⟨⟨r, hr⟩, hrs⟩)
  obtain ⟨d, hd0, hdE⟩ : ∃ d : ℝ, 0 ≤ d ∧ edist x y = ENNReal.ofReal d :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (edist_ne_top x y)).symm⟩
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hLd : L * d < r := by
    rw [hdE, ← ENNReal.ofReal_mul hL0.le] at hLr
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hLr
  obtain ⟨τ, hτt, Q, hQc, hQR, hQK, hfb⟩ := exists_flowBack hTI hI hacc hK hKR hL
  -- intrinsic times `s_n ↗ t` and `H`-centers
  obtain ⟨sn, hsnt, hsnint, hsnlim⟩ := hai.exists_seq_isIntrinsicAt_tendsto hI (hIl t t.2)
  have hle : ∀ n, sn n ≤ t := fun n => (hsnt n).le
  choose z₁ hz₁ using fun n => F.exists_isHCenter hH (sn n) t (hle n) x
  choose z₂ hz₂ using fun n => F.exists_isHCenter hH (sn n) t (hle n) y
  have hlimLT : Tendsto (fun n => (sn n : ℝ)) atTop (𝓝[<] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hsnlim, Eventually.of_forall hsnt⟩
  have hc : Tendsto (fun n => 2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - sn n))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt ((H : ℝ) * ((t : ℝ) - sn n))) atTop (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := (t : ℝ))).sub hsnlim).const_mul (H : ℝ) |>.sqrt
      simpa using h0
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofNat_ne_top)
  have hE1 : ∀ᶠ n in atTop, τ < sn n := hsnlim.eventually (lt_mem_nhds hτt)
  -- the chart at `x`
  obtain ⟨φx, htx, px, rfl⟩ := F.exists_slice_eq_of_mem_regularPart hx
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ) < δ := hδ
  set η : ℝ := min ((r - L * d) / (8 * L)) (δ / (8 * L)) with hηdef
  set ε : ℝ := min ((r - L * d) / 4) (δ / 4) with hεdef
  have hη : 0 < η := lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hη₁ : L * η ≤ (r - L * d) / 8 := by
    have := min_le_left ((r - L * d) / (8 * L)) (δ / (8 * L))
    rw [← hηdef] at this
    calc L * η ≤ L * ((r - L * d) / (8 * L)) := by gcongr
      _ = (r - L * d) / 8 := by field_simp
  have hη₂ : L * η ≤ δ / 8 := by
    have := min_le_right ((r - L * d) / (8 * L)) (δ / (8 * L))
    rw [← hηdef] at this
    calc L * η ≤ L * (δ / (8 * L)) := by gcongr
      _ = δ / 8 := by field_simp
  have hε₁ : ε ≤ (r - L * d) / 4 := min_le_left _ _
  have hε₂ : ε ≤ δ / 4 := min_le_right _ _
  have hA₁ : L * (d + 2 * η) + ε < r := by nlinarith
  have hLdη : 0 ≤ L * (d + 2 * η) := by positivity
  have hUx : {q | riemannianEDistOf (I := 𝓡 φx.dim) (φx.metric t) px q < ENNReal.ofReal ε} ∈
      𝓝 px := by
    have hcont : Continuous fun q => riemannianEDistOf (I := 𝓡 φx.dim) (φx.metric t) px q :=
      DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (φx.metric t) px
    refine (isOpen_lt hcont continuous_const).mem_nhds ?_
    simp only [mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hε
  have hE2 := φx.eventually_exists_slice_eq_of_isHCenter htx.1 hUx hle hsnlim hz₁
  have hE3 : ∀ᶠ n in atTop, Icc (sn n : ℝ) t ⊆ φx.openTimes :=
    (hlimLT.eventually (φx.eventually_Icc_subset_openTimes hI t.2 htx)).mono
      fun n hn => hn (sn n).2
  have hE4 : ∀ᶠ n in atTop,
      2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - sn n))) < ENNReal.ofReal η :=
    hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))
  -- the main step at a single intrinsic time
  have key : ∀ᶠ n in atTop, ∃ a₀ b, F.WorldlineLink (sn n) t a₀ (z₁ n) ∧
      F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ < ENNReal.ofReal ε ∧
      F.WorldlineLink (sn n) t b (z₂ n) ∧ b ∈ K ∧
      F.regularSliceEDist t a₀ b ≤ ENNReal.ofReal (L * (d + 2 * η)) := by
    filter_upwards [hE1, hE2, hE3, hE4] with n h1 h2 h3 h4
    obtain ⟨hi, q, hqU, hqz⟩ := h2
    set a₀ := φx.slice ⟨t, htx.1⟩ q with ha₀def
    have ha₀ : F.WorldlineLink (sn n) t a₀ (z₁ n) := hqz ▸ φx.worldlineLink h3 hi htx.1 q
    have hxa₀ : F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ < ENNReal.ofReal ε :=
      (F.regularSliceEDist_le_riemannianEDistOf φx htx px q).trans_lt hqU
    have ha₀R : (⟨t, a₀⟩ : F.SpaceTime) ∈ F.regularPart := φx.slice_mem_regularPart htx q
    obtain ⟨-, S, hSc, hKS, hloc⟩ := hfb (sn n) h1 (hsnt n)
    -- a near-shortest path at the intrinsic time `s_n`
    have hdz : edist (z₁ n) (z₂ n) < ENNReal.ofReal (d + 2 * η) := by
      calc edist (z₁ n) (z₂ n) ≤ edist (φx.slice ⟨t, htx.1⟩ px) y +
            2 * ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - sn n))) :=
            F.edist_le_edist_add_of_isHCenter (hle n) (hz₁ n) (hz₂ n)
        _ < ENNReal.ofReal d + ENNReal.ofReal η := by
            rw [hdE]
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h4
        _ ≤ ENNReal.ofReal (d + 2 * η) := by
            rw [← ENNReal.ofReal_add hd0 hη.le]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨γ, hγ⟩ := IsLengthSpace.exists_eLength_lt (hsnint n) hdz
    have hLγ : ENNReal.ofReal L * γ.eLength ≤ ENNReal.ofReal (L * (d + 2 * η)) := by
      rw [ENNReal.ofReal_mul hL0.le]
      exact mul_le_mul_right hγ.le _
    have hρ : ENNReal.ofReal (L * (d + 2 * η)) < ENNReal.ofReal (r - ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hεr : ENNReal.ofReal ε + ENNReal.ofReal (r - ε) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add hε.le (by linarith)]
      congr 1
      ring
    obtain ⟨b, hb, hDb⟩ := RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path
      (F.regularSliceEDist t) (F.regularSliceEDist_triangle) (F.WorldlineLink (sn n) t)
      (A := {a | F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a < ENNReal.ofReal r})
      hSc (fun a ha w hw => hKS a (hball a ha) w hw) hloc
      (a₀ := a₀) (ρ := ENNReal.ofReal (r - ε))
      (fun a ha => (F.regularSliceEDist_triangle _ a₀ a).trans_lt
        ((ENNReal.add_lt_add hxa₀ ha).trans_eq hεr))
      (F.regularSliceEDist_self ha₀R) ha₀ γ (hLγ.trans_lt hρ)
    refine ⟨a₀, b, ha₀, hxa₀, hb, hball b ?_, hDb.trans hLγ⟩
    calc F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) b
        ≤ F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ + F.regularSliceEDist t a₀ b :=
          F.regularSliceEDist_triangle _ a₀ b
      _ ≤ F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ + ENNReal.ofReal (r - ε) :=
          add_le_add le_rfl (hDb.trans (hLγ.trans hρ.le))
      _ < ENNReal.ofReal ε + ENNReal.ofReal (r - ε) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hxa₀
      _ = ENNReal.ofReal r := hεr
  -- the endpoint: `y ∈ K`
  have hyK : y ∈ K := by
    by_contra hyK
    have hyQ : (⟨t, y⟩ : F.SpaceTime) ∉ Q := fun h => hyK (hQK y h)
    obtain ⟨n, hn, hkey, hn₁⟩ :=
      ((eventually_notMem_of_isHCenter hQc hQR hyQ hle hsnlim hz₂).and (key.and hE1)).exists
    obtain ⟨a₀, b, -, -, hb, hbK, -⟩ := hkey
    exact hn ((hfb (sn n) hn₁ (hsnt n)).1 b hbK (z₂ n) hb)
  -- the chart at `y`, and the conclusion
  obtain ⟨φy, hty, py, rfl⟩ := F.exists_slice_eq_of_mem_regularPart (hKR y hyK)
  have hUy : {q | riemannianEDistOf (I := 𝓡 φy.dim) (φy.metric t) py q < ENNReal.ofReal ε} ∈
      𝓝 py := by
    have hcont : Continuous fun q => riemannianEDistOf (I := 𝓡 φy.dim) (φy.metric t) py q :=
      DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (φy.metric t) py
    refine (isOpen_lt hcont continuous_const).mem_nhds ?_
    simp only [mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hε
  have hE5 := φy.eventually_exists_slice_eq_of_isHCenter hty.1 hUy hle hsnlim hz₂
  have hE6 : ∀ᶠ n in atTop, Icc (sn n : ℝ) t ⊆ φy.openTimes :=
    (hlimLT.eventually (φy.eventually_Icc_subset_openTimes hI t.2 hty)).mono
      fun n hn => hn (sn n).2
  obtain ⟨n, hkey, ⟨hi, q, hqU, hqz⟩, h6⟩ := (key.and (hE5.and hE6)).exists
  obtain ⟨a₀, b, -, hxa₀, hb, -, hDb⟩ := hkey
  have hb' : F.WorldlineLink (sn n) t (φy.slice ⟨t, hty.1⟩ q) (z₂ n) :=
    hqz ▸ φy.worldlineLink h6 hi hty.1 q
  have hbb : b = φy.slice ⟨t, hty.1⟩ q := (WorldlineLink.eq_iff hTI (hle n) hb hb').2 rfl
  have hby : F.regularSliceEDist t b (φy.slice ⟨t, hty.1⟩ py) < ENNReal.ofReal ε := by
    rw [hbb]
    refine (F.regularSliceEDist_le_riemannianEDistOf φy hty q py).trans_lt ?_
    rw [riemannianEDistOf_comm]
    exact hqU
  have hsum : ε + (L * (d + 2 * η) + ε) ≤ L * d + δ := by
    have : L * (d + 2 * η) = L * d + 2 * (L * η) := by ring
    linarith
  rw [hdE]
  calc F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) (φy.slice ⟨t, hty.1⟩ py)
      ≤ F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ +
          F.regularSliceEDist t a₀ (φy.slice ⟨t, hty.1⟩ py) :=
        F.regularSliceEDist_triangle _ a₀ _
    _ ≤ F.regularSliceEDist t (φx.slice ⟨t, htx.1⟩ px) a₀ +
          (F.regularSliceEDist t a₀ b + F.regularSliceEDist t b (φy.slice ⟨t, hty.1⟩ py)) :=
        add_le_add le_rfl (F.regularSliceEDist_triangle _ b _)
    _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal (L * (d + 2 * η)) + ENNReal.ofReal ε) :=
        add_le_add hxa₀.le (add_le_add hDb hby.le)
    _ = ENNReal.ofReal (ε + (L * (d + 2 * η) + ε)) := by
        rw [ENNReal.ofReal_add hε.le (by positivity), ENNReal.ofReal_add hLdη hε.le]
    _ ≤ ENNReal.ofReal (L * d + δ) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal L * ENNReal.ofReal d + δ := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_mul hL0.le,
          ENNReal.ofReal_coe_nnreal]

/-- **Journal Proposition 9.17(c) at one time, given time independence of slice
transitions.** For an `H`-concentrated, almost always intrinsic metric flow over a left-open
interval whose slice transitions are time independent, `RegularBallsAgreeAt` holds at every time:
if `B_{g_t}(x, r)` lies in a compact subset of `R_t`, then `B_{g_t}(x, r) = B(x, r)` and
`d_{g_t} = d_t` on `B(x, r)`. The bound `d_{g_t} ≤ d_t` on `B(x, r)` is the limit `L → 1` of
`regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent`; the reverse is (a). -/
theorem regularBallsAgreeAt_of_transitionsTimeIndependent {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    (hTI : F.TransitionsTimeIndependent) (t : I) : F.RegularBallsAgreeAt t := by
  intro x r _ hx ⟨K, hK, hKR, hball⟩ y
  have key : edist x y < ENNReal.ofReal r → F.regularSliceEDist t x y ≤ edist x y := by
    intro hxy
    have hT : Tendsto (fun L : ℝ => ENNReal.ofReal L * edist x y) (𝓝[>] 1)
        (𝓝 (edist x y)) := by
      have h := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))) (Or.inr (edist_ne_top x y))
      simpa using h
    have hev : ∀ᶠ L in 𝓝[>] (1 : ℝ),
        F.regularSliceEDist t x y ≤ ENNReal.ofReal L * edist x y := by
      filter_upwards [self_mem_nhdsWithin, hT.eventually (gt_mem_nhds hxy)] with L hL hLr
      exact regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent hH hai hI hIl hTI hx
        hK hKR hball hL hLr
    exact ge_of_tendsto hT hev
  refine ⟨⟨fun hg => (F.edist_le_regularSliceEDist x y).trans_lt hg,
    fun hxy => (key hxy).trans_lt hxy⟩,
    fun hxy => le_antisymm (key hxy) (F.edist_le_regularSliceEDist x y)⟩

/-- **Journal Proposition 9.17(c), given time independence of slice transitions (C).** An
`H`-concentrated, almost always intrinsic metric flow over a left-open interval with
time-independent slice transitions satisfies `RegularBallsAgree`. -/
theorem regularBallsAgree_of_transitionsTimeIndependent {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    (hTI : F.TransitionsTimeIndependent) : F.RegularBallsAgree :=
  regularBallsAgree_iff_forall_regularBallsAgreeAt.2
    (regularBallsAgreeAt_of_transitionsTimeIndependent hH hai hI hIl hTI)

open RicciFlow.Analysis.Heat in
/-- **Journal Proposition 9.17(c), conditional on `LocalInitialRegularity`.** Every
`H`-concentrated, almost always intrinsic metric flow over a left-open interval satisfies
`RegularBallsAgree`: if the ball `B_{g_t}(x, r)` of `R_t` is relatively compact in `R_t`, then
`B_{g_t}(x, r) = B(x, r)` and `d_{g_t} = d_t` on it. The only hypothesis beyond the paper's is the
named analytic statement `LocalInitialRegularity`, which gives the time independence of slice
transitions for `H`-concentrated flows (`transitionsTimeIndependent_of_isHConcentrated`).
Lemma 9.19 is not used. `LocalInitialRegularity` is proved (`localInitialRegularity`, IC-31); the
unconditional form is `regularBallsAgree_of_isHConcentrated` (module `RegularPartUnconditional`).
-/
theorem regularBallsAgree_of_localInitialRegularity (hreg : LocalInitialRegularity.{u})
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) : F.RegularBallsAgree :=
  regularBallsAgree_of_transitionsTimeIndependent hH hai hI hIl
    (transitionsTimeIndependent_of_isHConcentrated hreg hH)

end Bamler.MetricFlow
