/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsic
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonRoundSphere
import RicciFlow.Topology.MetricSpace.LengthSpaceRiemannian

/-!
# Proposition 9.17 on smooth Ricci flows: non-vacuity

Consumers of `RegularSliceDistance` and `RegularPartIntrinsic` (Bamler, *Compactness theory of
the space of super Ricci flows*, Inventiones 2023, Proposition 9.17) on the metric flow of a
smooth Ricci flow, where the regular part is everything (`regularPart_..._eq_univ`, IC-6).

## A smooth Ricci flow on a compact connected manifold

For a smooth Ricci flow `g` over an interval `J` without least element, and the evolving metric
flow `𝓕` of journal Theorem 3.36 (any heat kernel):
- `regularSliceEDist_evolving`: `d_{g_t} = d_t` on `X_t = R_t`, and both are the Riemannian
  distance `d_{g(t)}` of the manifold. The upper bound is the chart bound for the identity
  chart (`evolvingRegularChart`); the lower bound is Proposition 9.17(a). This exercises the
  definition of `d_{g_t}` and (a) on a flow whose regular part is everything.
- `RiemannianSlice.isLengthSpace`, `isIntrinsic_evolving`: every slice is a length space, so `𝓕`
  is intrinsic, and `regularBallsAgree_evolving`: the assertion of Proposition 9.17(c) holds.

## The shrinking round 2-sphere

`sphereFlow` is the metric flow over `(-∞, 0)` of the shrinking round sphere `g_t = |t| g₀`
(`ShrinkingRoundSphere.flow`) built from the heat kernel of the compact evolving heat-kernel
theorem; no hypothesis remains. On it:
- `regularPart_sphereFlow`, `regularSliceEDist_sphereFlow`: `R = X` and
  `d_{g_t} = d_t = d_{|t| g₀}`;
- `isHConcentrated_sphereFlow`, `isAlmostAlwaysIntrinsic_sphereFlow`: the standing hypotheses of
  Proposition 9.17 (`H₂`-concentrated, intrinsic at every time, over a left-open interval);
- `regularBallsAgree_sphereFlow`: the assertion of (c);
- **non-vacuity of the corrected (b)**: `lowerSemicontinuity_sphereFlow` (the corrected limit
  hypothesis, from `edist_sphereFlow`: `d_s = √(-s) d_{g₀}`, jointly continuous in the natural
  topology, which is the product topology) and `compactBalls_sphereFlow` (the corrected
  compactness hypothesis, with `K = X_s`), so `regularSliceEDist_eq_edist_sphereFlow` applies
  `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist` with every hypothesis discharged;
- `lowerSemicontinuity_sphereFlow_of_worldlines`: the hypotheses of
  `lowerSemicontinuity_of_chart_worldlines` (continuity of the chart distance of the identity
  chart `sphereChart`, and the worldline `liminf`) hold, and it yields the corrected hypothesis.

On a smooth flow `d_{g_t} = d_t` holds anyway; these instances show that the hypotheses of the
corrected statements are satisfiable together with the standing hypotheses, not that the
conclusion is new there.
-/

open Set Filter Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

section LengthSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **The slice of a smooth flow is a length space**: `RiemannianSlice g` carries the Riemannian
distance of `g`, which is the infimum of the variations of continuous paths
(`IsRiemannianManifold.isLengthSpace`). -/
theorem RiemannianSlice.isLengthSpace (g : SmoothRiemannianMetric I M) :
    IsLengthSpace (RiemannianSlice g) := by
  let : ChartedSpace H (RiemannianSlice g) := ‹ChartedSpace H M›
  let : RiemannianBundle (fun x : RiemannianSlice g => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold I (RiemannianSlice g) := ⟨fun _ _ => rfl⟩
  exact IsRiemannianManifold.isLengthSpace I

end LengthSpace

section Evolving

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}

/-- The model `ℝⁿ`, `n ≥ 1`, has positive dimension. -/
private theorem neZero_finrank_euclideanSpace' :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace' borelOf

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf

include hJl hrf in
/-- **`d_{g_t} = d_t` on the metric flow of a smooth Ricci flow**, and both are the Riemannian
distance of `g(t)`: the identity chart bounds `d_{g_t}` by `d_{g(t)}`, which is `d_t`, and
Proposition 9.17(a) gives the reverse inequality. -/
theorem regularSliceEDist_evolving (t : J) (x y : (𝓕).Slice t) :
    (𝓕).regularSliceEDist t x y = edist x y ∧
      edist x y = riemannianEDistOf (I := 𝓡 n) (g t) x y := by
  refine ⟨le_antisymm ?_ ((𝓕).edist_le_regularSliceEDist x y), rfl⟩
  exact (𝓕).regularSliceEDist_le_riemannianEDistOf (evolvingRegularChart hJ hJl hrf hg hK hsrf)
    ⟨t.2, self_mem_nhdsWithin⟩ x y

/-- **The metric flow of a smooth flow on a compact connected manifold is intrinsic**: every
slice is a length space. -/
theorem isIntrinsic_evolving : (𝓕).IsIntrinsic :=
  fun t => RiemannianSlice.isLengthSpace (g t)

include hJl in
/-- **Proposition 9.17(c) holds on the metric flow of a smooth flow** over an interval without
least element (from the intrinsic case `regularBallsAgree_of_isIntrinsic`). -/
theorem regularBallsAgree_evolving : (𝓕).RegularBallsAgree :=
  regularBallsAgree_of_isIntrinsic (isIntrinsic_evolving hJ hg hK hsrf) fun t =>
    isLeftAccumulationTime_of_ordConnected hJ t
      (by obtain ⟨s, hs, hst⟩ := hJl t t.2; exact ⟨⟨s, hs⟩, hst⟩)

end Evolving

namespace ShrinkingRoundSphere

/-- The negative half-line has no least element. -/
theorem forall_exists_lt_Iio : ∀ t ∈ Iio (0 : ℝ), ∃ s ∈ Iio (0 : ℝ), s < t :=
  fun t ht => ⟨t - 1, by simp only [mem_Iio] at ht ⊢; linarith, by linarith⟩

/-- **The metric flow of the shrinking round 2-sphere** `g_t = |t| g₀` over `(-∞, 0)`, built from
the heat kernel of the compact evolving heat-kernel theorem (journal Theorem 3.36). -/
abbrev sphereFlow : MetricFlow (Iio (0 : ℝ)) :=
  evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Iio
    (metricFamilySmoothOn_of_forall_locallySmooth isRicciFlowOn_flow.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth flow ordConnected_Iio
      isRicciFlowOn_flow.locallySmooth)
    (isRicciFlowOn_flow.isSuperRicciFlowOn.mono interior_subset)

/-- **Every point of the shrinking-sphere flow is regular** (IC-6). -/
theorem regularPart_sphereFlow : sphereFlow.regularPart = univ :=
  regularPart_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ_of_isRicciFlowOn ordConnected_Iio
    forall_exists_lt_Iio isRicciFlowOn_flow

/-- **`d_{g_t} = d_t = d_{|t| g₀}` on the shrinking-sphere flow.** -/
theorem regularSliceEDist_sphereFlow (t : Iio (0 : ℝ)) (x y : sphereFlow.Slice t) :
    sphereFlow.regularSliceEDist t x y = edist x y ∧
      edist x y = riemannianEDistOf (I := 𝓡 2) (flow t) x y :=
  regularSliceEDist_evolving ordConnected_Iio forall_exists_lt_Iio isRicciFlowOn_flow _ _ _ t x y

/-- The shrinking-sphere flow is `H₂`-concentrated (journal Theorem 3.36(B)). -/
theorem isHConcentrated_sphereFlow :
    sphereFlow.IsHConcentrated (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_of_locallySmooth ordConnected_Iio
    isRicciFlowOn_flow.locallySmooth (isRicciFlowOn_flow.isSuperRicciFlowOn.mono interior_subset)

/-- The shrinking-sphere flow is intrinsic, hence almost always intrinsic. -/
theorem isAlmostAlwaysIntrinsic_sphereFlow : sphereFlow.IsAlmostAlwaysIntrinsic :=
  (isIntrinsic_evolving ordConnected_Iio _ _ _).isAlmostAlwaysIntrinsic

/-- **Proposition 9.17(c) holds on the shrinking-sphere flow.** -/
theorem regularBallsAgree_sphereFlow : sphereFlow.RegularBallsAgree :=
  regularBallsAgree_evolving ordConnected_Iio forall_exists_lt_Iio _ _ _

/-- **The distance of `g_s = |s| g₀` is `√(-s)` times that of `g₀`**, for `s < 0`; `d_{g₀}` is
read as the (finite) distance of the slice `RiemannianSlice metric`. -/
theorem riemannianEDistOf_flow {s : ℝ} (hs : s < 0) (a b : S2) :
    riemannianEDistOf (I := 𝓡 2) (flow s) a b = ENNReal.ofReal (Real.sqrt (-s) *
      dist (RiemannianSlice.ofManifold metric a) (RiemannianSlice.ofManifold metric b)) := by
  have hs' : (0 : ℝ) < -s := neg_pos.2 hs
  have hscale : riemannianEDistOf (I := 𝓡 2) (flow s) a b =
      ENNReal.ofReal (Real.sqrt (-s)) * riemannianEDistOf (I := 𝓡 2) metric a b :=
    le_antisymm (edistOf_le_of_quad metric (flow s) hs' (fun x v => (flow_inner hs x v v).le) _ _)
      (le_edistOf_of_quad metric (flow s) hs' (fun x v => (flow_inner hs x v v).ge) _ _)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← edist_dist]
  exact hscale

/-- **Distances of the shrinking-sphere flow are rescaled distances of `g₀`**:
`d_s(y₁, y₂) = √(-s) d_{g₀}(y₁, y₂)` for `s < 0`. -/
theorem edist_sphereFlow (s : Iio (0 : ℝ)) (y₁ y₂ : sphereFlow.Slice s) :
    edist y₁ y₂ = ENNReal.ofReal (Real.sqrt (-(s : ℝ)) *
      dist (RiemannianSlice.ofManifold metric y₁) (RiemannianSlice.ofManifold metric y₂)) :=
  riemannianEDistOf_flow s.2 y₁ y₂

/-- **The corrected limit hypothesis of Proposition 9.17(b) holds on the shrinking-sphere flow**:
`d_{g_t}(x₁, x₂) ≤ d_{g_s}(y₁, y₂) + δ` for all `s < t` and `y_j` near `x_j` in the natural
topology. The distance `√(-s) d_{g₀}(y₁, y₂)` is jointly continuous on space-time pairs, since
the natural topology is the product topology (journal Theorem 3.36). -/
theorem lowerSemicontinuity_sphereFlow (t : Iio (0 : ℝ)) (x₁ x₂ : sphereFlow.Slice t)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ U₁ ∈ 𝓝 (⟨t, x₁⟩ : sphereFlow.SpaceTime), ∃ U₂ ∈ 𝓝 (⟨t, x₂⟩ : sphereFlow.SpaceTime),
      ∀ s : Iio (0 : ℝ), s < t → ∀ y₁ y₂ : sphereFlow.Slice s,
        (⟨s, y₁⟩ : sphereFlow.SpaceTime) ∈ U₁ → (⟨s, y₂⟩ : sphereFlow.SpaceTime) ∈ U₂ →
          sphereFlow.regularSliceEDist t x₁ x₂ ≤ sphereFlow.regularSliceEDist s y₁ y₂ + δ := by
  obtain ⟨η, hη, hηδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  set G : sphereFlow.SpaceTime × sphereFlow.SpaceTime → ℝ := fun pq =>
    Real.sqrt (-((pq.1.time : ℝ))) * dist (RiemannianSlice.ofManifold metric pq.1.point)
      (RiemannianSlice.ofManifold metric pq.2.point) with hG
  have hP := continuous_evolvingIntervalSpaceTimeToProd ordConnected_Iio
    (metricFamilySmoothOn_of_forall_locallySmooth isRicciFlowOn_flow.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth flow ordConnected_Iio
      isRicciFlowOn_flow.locallySmooth)
    (isRicciFlowOn_flow.isSuperRicciFlowOn.mono interior_subset)
  have hpt : Continuous fun p : sphereFlow.SpaceTime => (RiemannianSlice.ofManifold metric
      p.point) := continuous_fst.comp hP
  have htime : Continuous fun p : sphereFlow.SpaceTime => (p.time : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp hP)
  have hGc : Continuous G :=
    ((htime.comp continuous_fst).neg.sqrt).mul
      ((hpt.comp continuous_fst).dist (hpt.comp continuous_snd))
  have hev : ∀ᶠ pq in 𝓝 ((⟨t, x₁⟩, ⟨t, x₂⟩) : sphereFlow.SpaceTime × sphereFlow.SpaceTime),
      G (⟨t, x₁⟩, ⟨t, x₂⟩) - η < G pq :=
    (hGc.tendsto _).eventually (lt_mem_nhds (by linarith))
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.1 hev
  refine ⟨U₁, hU₁, U₂, hU₂, fun s _ y₁ y₂ hy₁ hy₂ => ?_⟩
  have hlt : G (⟨t, x₁⟩, ⟨t, x₂⟩) - η < G (⟨s, y₁⟩, ⟨s, y₂⟩) := hsub (mk_mem_prod hy₁ hy₂)
  rw [(regularSliceEDist_sphereFlow t x₁ x₂).1, (regularSliceEDist_sphereFlow s y₁ y₂).1,
    edist_sphereFlow, edist_sphereFlow]
  calc ENNReal.ofReal (G (⟨t, x₁⟩, ⟨t, x₂⟩))
      ≤ ENNReal.ofReal (G (⟨s, y₁⟩, ⟨s, y₂⟩) + η) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (G (⟨s, y₁⟩, ⟨s, y₂⟩)) + ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (G (⟨s, y₁⟩, ⟨s, y₂⟩)) + δ := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add le_rfl hηδ.le

/-- **The corrected compactness hypothesis of Proposition 9.17(b) holds on the shrinking-sphere
flow**, with `U = X`, `ε = 1` and `K = X_s`: every slice is compact and regular. -/
theorem compactBalls_sphereFlow (t : Iio (0 : ℝ)) (x₁ x₂ : sphereFlow.Slice t) :
    ∃ U ∈ 𝓝 (⟨t, x₁⟩ : sphereFlow.SpaceTime), ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : Iio (0 : ℝ), s < t →
      sphereFlow.IsIntrinsicAt s → ∀ y : sphereFlow.Slice s,
        (⟨s, y⟩ : sphereFlow.SpaceTime) ∈ U →
        ∃ K : Set (sphereFlow.Slice s), IsCompact K ∧
          (∀ z ∈ K, (⟨s, z⟩ : sphereFlow.SpaceTime) ∈ sphereFlow.regularPart) ∧
          ∀ z, sphereFlow.regularSliceEDist s y z < edist x₁ x₂ + ε → z ∈ K :=
  ⟨univ, univ_mem, 1, one_pos, fun s _ _ _ _ =>
    have : CompactSpace (sphereFlow.Slice s) := RiemannianSlice.instCompactSpace (flow s)
    ⟨univ, isCompact_univ, fun _ _ => regularPart_sphereFlow ▸ mem_univ _,
      fun _ _ => mem_univ _⟩⟩

/-- **Non-vacuity of the corrected Proposition 9.17(b)**: on the shrinking-sphere flow every
hypothesis of `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist` holds for every time and every
pair of points (`H₂`-concentration, intrinsic at every time, the left-open interval `(-∞, 0)`,
`R = X`, `lowerSemicontinuity_sphereFlow`, `compactBalls_sphereFlow`), and the theorem applies. -/
theorem regularSliceEDist_eq_edist_sphereFlow (t : Iio (0 : ℝ)) (x₁ x₂ : sphereFlow.Slice t) :
    sphereFlow.regularSliceEDist t x₁ x₂ = edist x₁ x₂ :=
  isAlmostAlwaysIntrinsic_sphereFlow.regularSliceEDist_eq_edist isHConcentrated_sphereFlow
    ordConnected_Iio forall_exists_lt_Iio (regularPart_sphereFlow ▸ mem_univ _)
    (lowerSemicontinuity_sphereFlow t x₁ x₂) (compactBalls_sphereFlow t x₁ x₂)

/-- The identity chart of the shrinking-sphere flow (`evolvingRegularChart`). -/
abbrev sphereChart : sphereFlow.RegularChart :=
  evolvingRegularChart ordConnected_Iio forall_exists_lt_Iio isRicciFlowOn_flow _ _ _

/-- The identity chart is admissible at every time. -/
theorem mem_openTimes_sphereChart (t : Iio (0 : ℝ)) : (t : ℝ) ∈ sphereChart.openTimes :=
  ⟨t.2, self_mem_nhdsWithin⟩

/-- **Non-vacuity of `lowerSemicontinuity_of_chart_worldlines`**: on the shrinking-sphere flow,
with the identity chart, the chart distance `d_{g_s}(a, b) = √(-s) d_{g₀}(a, b)` is continuous at
`(t, a)`, and along the worldlines `s ↦ (s, a_j)` the distance `√(-s) d_{g₀}(a₁, a₂)` does not
increase as `s ↗ t`; so the derivation applies and yields the corrected hypothesis. -/
theorem lowerSemicontinuity_sphereFlow_of_worldlines (t : Iio (0 : ℝ)) (a₁ a₂ : S2) (δ : ℝ≥0∞)
    (hδ : 0 < δ) :
    ∃ U₁ ∈ 𝓝 (⟨t, sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₁⟩ :
        sphereFlow.SpaceTime),
      ∃ U₂ ∈ 𝓝 (⟨t, sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₂⟩ :
        sphereFlow.SpaceTime), ∀ s : Iio (0 : ℝ), s < t →
        ∀ y₁ y₂ : sphereFlow.Slice s, (⟨s, y₁⟩ : sphereFlow.SpaceTime) ∈ U₁ →
          (⟨s, y₂⟩ : sphereFlow.SpaceTime) ∈ U₂ →
          sphereFlow.regularSliceEDist t
              (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₁)
              (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₂) ≤
            sphereFlow.regularSliceEDist s y₁ y₂ + δ := by
  have hc : ∀ a : S2, ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ q in 𝓝[Iic (t : ℝ) ∩ sphereChart.times] (t : ℝ) ×ˢ 𝓝 a,
        riemannianEDistOf (I := 𝓡 sphereChart.dim) (sphereChart.metric q.1) a q.2 < ε := by
    intro a ε hε
    obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hη' : (0 : ℝ) < η := by exact_mod_cast hη
    have hcont : Continuous fun q : ℝ × S2 => Real.sqrt (-q.1) *
        dist (RiemannianSlice.ofManifold metric a) (RiemannianSlice.ofManifold metric q.2) :=
      (continuous_fst.neg.sqrt).mul (continuous_const.dist
        ((RiemannianSlice.homeomorph metric).continuous.comp continuous_snd))
    have h0 : Real.sqrt (-(t : ℝ)) *
        dist (RiemannianSlice.ofManifold metric a) (RiemannianSlice.ofManifold metric a) = 0 := by
      rw [dist_self, mul_zero]
    have hev : ∀ᶠ q in 𝓝 ((t : ℝ), a), (q.1 < 0 ∧ Real.sqrt (-q.1) *
        dist (RiemannianSlice.ofManifold metric a) (RiemannianSlice.ofManifold metric q.2) <
          η) :=
      ((continuous_fst.tendsto _).eventually (gt_mem_nhds t.2)).and
        ((hcont.tendsto _).eventually (gt_mem_nhds (h0.symm ▸ hη')))
    have hev' := (Filter.prod_mono nhdsWithin_le_nhds le_rfl :
      𝓝[Iic (t : ℝ) ∩ sphereChart.times] (t : ℝ) ×ˢ 𝓝 a ≤ 𝓝 (t : ℝ) ×ˢ 𝓝 a)
      (by rw [← nhds_prod_eq]; exact hev)
    filter_upwards [hev'] with q hq
    change riemannianEDistOf (I := 𝓡 2) (flow q.1) a q.2 < ε
    rw [riemannianEDistOf_flow hq.1]
    refine lt_of_lt_of_le ?_ hηε.le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hη').2 hq.2
  refine lowerSemicontinuity_of_chart_worldlines sphereChart sphereChart
    (mem_openTimes_sphereChart t) (mem_openTimes_sphereChart t) a₁ a₂ (hc a₁) (hc a₂)
    (fun δ' _ => ⟨(t : ℝ) - 1, by linarith, fun s _ hst hs₁ hs₂ => ?_⟩) δ hδ
  refine le_trans ?_ le_self_add
  calc sphereFlow.regularSliceEDist t a₁ a₂
      = ENNReal.ofReal (Real.sqrt (-(t : ℝ)) * dist (RiemannianSlice.ofManifold metric a₁)
          (RiemannianSlice.ofManifold metric a₂)) :=
        (regularSliceEDist_sphereFlow t a₁ a₂).1.trans (edist_sphereFlow t a₁ a₂)
    _ ≤ ENNReal.ofReal (Real.sqrt (-(s : ℝ)) * dist (RiemannianSlice.ofManifold metric a₁)
          (RiemannianSlice.ofManifold metric a₂)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
        exact Real.sqrt_le_sqrt (by have : (s : ℝ) < t := hst; linarith)
    _ = sphereFlow.regularSliceEDist s a₁ a₂ :=
        ((regularSliceEDist_sphereFlow s a₁ a₂).1.trans (edist_sphereFlow s a₁ a₂)).symm

end ShrinkingRoundSphere

end Bamler.SmoothFlow

end
