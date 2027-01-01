/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingTopology
import RicciFlow.Bamler.MetricFlow.SmoothFlowStaticConcentrationBound
import RicciFlow.Geometry.DistanceTimeDerivative
import RicciFlow.Analysis.Heat.EvolvingVarianceHeat
import DifferentialGeometry.Geometry.Comparison.DistanceFamily

/-!
# `H_n`-concentration of the evolving metric flow of a super Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36(B),
`H_n`-concentration with `H_n = (n - 1)π²/2 + 4`, evolving case: the metric flow (3.11) of a
smooth super Ricci flow `∂_t g ≥ -2 Ric` on a compact connected boundaryless `n`-manifold
satisfies `Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_t(x, y)² + H_n (t - s)`.

The source cites [7, Corollary 3.8], which follows from [7, Theorem 3.5]:
`(∂_t - Δ_x - Δ_y) d_t²(x, y) ≥ -H_n` in the barrier sense, and a maximum principle on `M × M`.
This file carries out that maximum principle for the two-point heat evolution
`V(t, x, y) = ∫∫ K(x,t;a,s) K(y,t;b,s) d_s(a,b)²` (`productEvolution`), which is the variance of
the conjugate heat-kernel measures (`metricVariance_evolvingFlowOn_eq`). At a first time where
`V - d_t² - (H_n + δ)(t - s)` reaches a positive level at `(x₀, y₀)`:
- space: the two-point second variation barrier
  `exists_minimizingGeodesic_twoPoint_barrier` along one minimizing `g_t`-geodesic `σ` gives
  `Δ_x V + Δ_y V ≤ H_n - 2d ∫ Ric(σ', σ') + ε` (and `≤ 4n ≤ H_n` on the diagonal);
- time: `eventually_sq_riemannianEDistOf_le` (the super Ricci flow inequality along `σ`) gives
  `∂_t V ≥ H_n + δ - 2d ∫ Ric(σ', σ') - ε`;
- `∂_t V = Δ_x V + Δ_y V` (`hasDerivAt_productEvolution`), a contradiction.
The initial time uses the uniform initial limit of `V` and the uniform continuity of `d_t` in `t`.

The only analytic hypothesis is the heat-kernel contract `IsEvolvingHeatKernel g a b K`
(heat-kernel existence, unproved in this repository). The flow hypotheses are smoothness
(`MetricFamilySmoothOn` on the closed slab) and the super Ricci flow inequality on `(a, b)`.

Main results:
- `productEvolution_sqDistAt_le`: the maximum principle,
  `∫∫ K(x,τ;·,s) K(y,τ;·,s) d_s² ≤ d_τ(x, y)² + H_n (τ - s)` for `a ≤ s < τ ≤ b`;
- `metricVariance_timeKernel_le`: `Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_t(x, y)² + H_n (t - s)`;
- `isHConcentrated_evolvingFlowOn_bamlerHn`: **journal Theorem 3.36(B)**, the flow
  `evolvingFlowOn hab hg hK hsrf hJ` is `H_n`-concentrated for every `J ⊆ [a, b]`;
- `exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow`: the existence form from
  `CompactEvolvingHeatKernelConclusion g a b`.

The primed names `isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'_bamlerHn` and
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'` (before 2026-11-01) are deprecated
aliases.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn ricciTensor)
open DifferentialGeometry.Geometry.Riemannian.Variation (curveVelocity)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

attribute [local instance] borelOf

/-- The squared Riemannian distance of `g_t` on `M × M`. -/
def sqDistAt (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M × M) : ℝ :=
  (riemannianEDistOf (I := I) (g t) p.1 p.2).toReal ^ 2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The squared distance of a fixed time is continuous on `M × M`. -/
theorem continuous_sqDistAt (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    Continuous (sqDistAt g t) := by
  have h : Continuous fun p : M × M =>
      dist (RiemannianSlice.ofManifold (g t) p.1) (RiemannianSlice.ofManifold (g t) p.2) ^ 2 :=
    (((continuous_ofManifold (g t)).comp continuous_fst).dist
      ((continuous_ofManifold (g t)).comp continuous_snd)).pow 2
  simp only [RiemannianSlice.dist_ofManifold] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
/-- **Joint continuity of the distance in time and both points** on the closed slab. -/
theorem continuousOn_dist_time (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) :
    ContinuousOn (fun q : ℝ × M × M => (riemannianEDistOf (I := I) (g q.1) q.2.1 q.2.2).toReal)
      (Icc a b ×ˢ univ) := by
  have hR (O : M) : ContinuousOn
      (fun p : ℝ × M => (riemannianEDistOf (I := I) (g p.1) O p.2).toReal) (Icc a b ×ˢ univ) := by
    have h := Geometry.Riemannian.continuousOn_riemannianEDistOf (I := I) g ordConnected_Icc
      hg.metricTensor_cont (fun t _ => RiemannianMetricComplete.of_compact (g t)) O
    exact ENNReal.continuousOn_toReal.comp h fun p _ =>
      riemannianEDistOf_ne_top (I := I) (g p.1) O p.2
  intro q₀ hq₀
  set f : ℝ × M × M → ℝ := fun q => (riemannianEDistOf (I := I) (g q.1) q.2.1 q.2.2).toReal
  set F1 : ℝ × M × M → ℝ := fun q => (riemannianEDistOf (I := I) (g q.1) q₀.2.1 q.2.1).toReal
  set F2 : ℝ × M × M → ℝ := fun q => (riemannianEDistOf (I := I) (g q.1) q₀.2.1 q.2.2).toReal
  have hmaps1 : MapsTo (fun q : ℝ × M × M => (q.1, q.2.1)) (Icc a b ×ˢ univ)
      (Icc a b ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have hmaps2 : MapsTo (fun q : ℝ × M × M => (q.1, q.2.2)) (Icc a b ×ˢ univ)
      (Icc a b ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have hF1 : ContinuousWithinAt F1 (Icc a b ×ˢ univ) q₀ :=
    ((hR q₀.2.1).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn hmaps1) q₀ hq₀
  have hF2 : ContinuousWithinAt F2 (Icc a b ×ˢ univ) q₀ :=
    ((hR q₀.2.1).comp (continuous_fst.prodMk continuous_snd.snd).continuousOn hmaps2) q₀ hq₀
  have hF10 : F1 q₀ = 0 := by
    simp only [F1, riemannianEDistOf_self, ENNReal.toReal_zero]
  have hF20 : F2 q₀ = f q₀ := rfl
  have hbound (q : ℝ × M × M) : |f q - F2 q| ≤ F1 q := by
    simp only [f, F1, F2]
    rw [← RiemannianSlice.dist_ofManifold (g q.1) q.2.1 q.2.2,
      ← RiemannianSlice.dist_ofManifold (g q.1) q₀.2.1 q.2.1,
      ← RiemannianSlice.dist_ofManifold (g q.1) q₀.2.1 q.2.2,
      dist_comm (RiemannianSlice.ofManifold (g q.1) q₀.2.1)
        (RiemannianSlice.ofManifold (g q.1) q.2.1)]
    exact abs_dist_sub_le (RiemannianSlice.ofManifold (g q.1) q.2.1)
      (RiemannianSlice.ofManifold (g q.1) q₀.2.1) (RiemannianSlice.ofManifold (g q.1) q.2.2)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto F1 (𝓝[Icc a b ×ˢ univ] q₀) (𝓝 0) := by
    rw [← hF10]
    exact hF1
  have h2 : Tendsto (fun q => |F2 q - f q₀|) (𝓝[Icc a b ×ˢ univ] q₀) (𝓝 0) := by
    rw [← hF20]
    have := (hF2.sub_const (F2 q₀)).abs
    simpa only [sub_self, abs_zero] using this
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) (by simpa using h1.add h2)
  rw [Real.norm_eq_abs]
  calc |f q - f q₀| = |(f q - F2 q) + (F2 q - f q₀)| := by ring_nf
    _ ≤ |f q - F2 q| + |F2 q - f q₀| := abs_add_le _ _
    _ ≤ F1 q + |F2 q - f q₀| := by linarith [hbound q]

omit [NeZero (Module.finrank ℝ E)] in
/-- **Uniform continuity of the squared distance in time.** For `s ∈ [a, b]` and `η > 0`, for all
`t ∈ [a, b]` near `s`, `|d_t(x, y)² - d_s(x, y)²| < η` for all `x, y`. -/
theorem eventually_abs_sqDistAt_sub_lt (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) {s : ℝ} (hs : s ∈ Icc a b)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 s, t ∈ Icc a b → ∀ p : M × M, |sqDistAt g t p - sqDistAt g s p| < η := by
  set S : Set (ℝ × M × M) := Icc a b ×ˢ univ with hS
  have hc : ContinuousOn (fun q : ℝ × M × M => sqDistAt g q.1 q.2) S :=
    (continuousOn_dist_time hab hg).pow 2
  have h := (isCompact_univ (X := M × M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t p => t ∈ Icc a b → |sqDistAt g t p - sqDistAt g s p| < η) (fun p₀ _ => by
      have hq₀ : ((s, p₀) : ℝ × M × M) ∈ S := ⟨hs, mem_univ _⟩
      have hev1 := (hc (s, p₀) hq₀).eventually (eventually_abs_sub_lt _ (half_pos hη))
      rw [eventually_nhdsWithin_iff] at hev1
      have hev2 := ((continuous_sqDistAt g s).comp continuous_snd).continuousAt
        (x := ((s, p₀) : ℝ × M × M)) |>.eventually (eventually_abs_sub_lt _ (half_pos hη))
      filter_upwards [hev1, hev2] with q h1 h2 hq1
      have h1' := h1 ⟨hq1, mem_univ _⟩
      simp only [Function.comp_apply] at h2
      calc |sqDistAt g q.1 q.2 - sqDistAt g s q.2|
          = |(sqDistAt g q.1 q.2 - sqDistAt g s p₀) - (sqDistAt g s q.2 - sqDistAt g s p₀)| := by
            ring_nf
        _ ≤ |sqDistAt g q.1 q.2 - sqDistAt g s p₀| + |sqDistAt g s q.2 - sqDistAt g s p₀| :=
            abs_sub _ _
        _ < η / 2 + η / 2 := add_lt_add h1' h2
        _ = η := add_halves η)
  filter_upwards [h] with t ht hts p using ht p (mem_univ p) hts

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **The variance of two conjugate heat-kernel measures is the two-point evolution of the
squared distance.** For `a ≤ s < t ≤ b`,
`Var(ν_{x,t;s}, ν_{y,t;s}) = ∫∫ K(x,t;·,s) K(y,t;·,s) d_s² d(g_s ⊗ g_s)`. -/
theorem metricVariance_timeKernel_eq (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    metricVariance (X := RiemannianSlice (g s)) (timeKernel (sliceVolume g) K s t x)
        (timeKernel (sliceVolume g) K s t y) =
      ENNReal.ofReal (productEvolution g K s (sqDistAt g s) t x y) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set Φ : M × M → ℝ := sqDistAt g s with hΦdef
  have hΦc : Continuous Φ := continuous_sqDistAt g s
  have hpt (u v : M) : riemannianEDistOf (I := I) (g s) u v ^ 2 = ENNReal.ofReal (Φ (u, v)) := by
    rw [hΦdef, sqDistAt, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (I := I) (g s) u v)]
  have hKc (z : M) : Continuous fun w => K z t w s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp
      (continuous_const.prodMk continuous_id)
  have hpos (z w : M) : 0 ≤ K z t w s := (hK.positive s t has hst htb z w).le
  change (∫⁻ u : M, ∫⁻ v : M, riemannianEDistOf (I := I) (g s) u v ^ 2
      ∂(timeKernel (sliceVolume g) K s t y) ∂(timeKernel (sliceVolume g) K s t x)) = _
  simp_rw [hpt]
  rw [timeKernel_eq_withDensity hK has hst htb x, timeKernel_eq_withDensity hK has hst htb y]
  have hmy := (hKc y).measurable.ennreal_ofReal
  have hmx := (hKc x).measurable.ennreal_ofReal
  have hinner (u : M) : ∫⁻ v, ENNReal.ofReal (Φ (u, v)) ∂(sliceVolume g s).withDensity
      (fun w => ENNReal.ofReal (K y t w s)) =
      ∫⁻ v, ENNReal.ofReal (K y t v s) * ENNReal.ofReal (Φ (u, v)) ∂sliceVolume g s :=
    lintegral_withDensity_eq_lintegral_mul _ hmy
      (hΦc.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  simp_rw [hinner]
  have hF : Measurable fun p : M × M => ENNReal.ofReal (K y t p.2 s) * ENNReal.ofReal (Φ p) :=
    (((hKc y).comp continuous_snd).measurable.ennreal_ofReal).mul hΦc.measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hmx hF.lintegral_prod_right']
  have hG : Measurable fun p : M × M => ENNReal.ofReal (K x t p.1 s) *
      (ENNReal.ofReal (K y t p.2 s) * ENNReal.ofReal (Φ p)) :=
    ((hKc x).comp continuous_fst).measurable.ennreal_ofReal.mul hF
  have hint : Integrable (fun p : M × M => Φ p * (K x t p.1 s * K y t p.2 s))
      ((sliceVolume g s).prod (sliceVolume g s)) := by
    have hc : Continuous (fun p : M × M => Φ p * (K x t p.1 s * K y t p.2 s)) :=
      hΦc.mul (((hKc x).comp continuous_fst).mul ((hKc y).comp continuous_snd))
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hΦnn (p : M × M) : 0 ≤ Φ p := sq_nonneg _
  rw [productEvolution, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p => mul_nonneg (hΦnn p) (mul_nonneg (hpos x p.1) (hpos y p.2)))]
  have hRHS : ∫⁻ p, ENNReal.ofReal (Φ p * (K x t p.1 s * K y t p.2 s))
      ∂((sliceVolume g s).prod (sliceVolume g s)) =
      ∫⁻ p, ENNReal.ofReal (K x t p.1 s) * (ENNReal.ofReal (K y t p.2 s) * ENNReal.ofReal (Φ p))
        ∂((sliceVolume g s).prod (sliceVolume g s)) := by
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_mul (hΦnn p), ENNReal.ofReal_mul (hpos x p.1)]
    ring
  rw [hRHS, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  have hm : Measurable fun v : M => ENNReal.ofReal (K y t v s) * ENNReal.ofReal (Φ (u, v)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul _ hm).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- A slope bound from a strict increment bound on the left. -/
private theorem slope_ge_of_sub_gt {f : ℝ → ℝ} {t₀ t c : ℝ} (ht : t < t₀)
    (h : c * (t₀ - t) < f t₀ - f t) : c ≤ slope f t₀ t := by
  rw [slope_def_field, le_div_iff_of_neg (by linarith)]
  linarith

/-- **The maximum principle on `M × M` ([7, Theorem 3.5 and Corollary 3.8]).** Along a smooth
super Ricci flow on `[a, b]` with heat kernel `K`, for `a ≤ s < τ < b` and all `x₀, y₀`,
`∫∫ K(x₀,τ;·,s) K(y₀,τ;·,s) d_s² ≤ d_τ(x₀, y₀)² + H_n (τ - s)`. -/
theorem productEvolution_sqDistAt_le_of_lt (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) {s τ : ℝ}
    (hs : s ∈ Ico a b) (hτ : τ ∈ Ioo s b) (x₀ y₀ : M) :
    productEvolution g K s (sqDistAt g s) τ x₀ y₀ ≤
      sqDistAt g τ (x₀, y₀) + (bamlerHn (Module.finrank ℝ E) : ℝ) * (τ - s) := by
  set n : ℕ := Module.finrank ℝ E with hndef
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  set Hn : ℝ := (bamlerHn n : ℝ) with hHndef
  have hHn : Hn = ((n : ℝ) - 1) * Real.pi ^ 2 / 2 + 4 := coe_bamlerHn hn
  have h4n : 4 * (n : ℝ) ≤ Hn := by
    have h := NNReal.coe_le_coe.mpr (four_mul_le_bamlerHn hn)
    push_cast at h
    exact h
  set Φ : M × M → ℝ := sqDistAt g s with hΦdef
  have hΦ : Continuous Φ := continuous_sqDistAt g s
  set V : ℝ → M → M → ℝ := fun t x y => productEvolution g K s Φ t x y with hVdef
  set D : ℝ → M → M → ℝ := fun t x y => sqDistAt g t (x, y) with hDdef
  change V τ x₀ y₀ ≤ D τ x₀ y₀ + Hn * (τ - s)
  by_contra hcon
  push Not at hcon
  have hτs : 0 < τ - s := sub_pos.mpr hτ.1
  set δ : ℝ := (V τ x₀ y₀ - D τ x₀ y₀ - Hn * (τ - s)) / (2 * (τ - s)) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  set Z : ℝ → M → M → ℝ := fun t x y => V t x y - D t x y - (Hn + δ) * (t - s) with hZdef
  have hZτ : Z τ x₀ y₀ = (V τ x₀ y₀ - D τ x₀ y₀ - Hn * (τ - s)) / 2 := by
    simp only [hZdef, hδdef]
    field_simp
    ring
  set η : ℝ := Z τ x₀ y₀ with hηdef
  have hη : 0 < η := by
    have h : 0 < (V τ x₀ y₀ - D τ x₀ y₀ - Hn * (τ - s)) / 2 := by linarith
    rwa [← hZτ] at h
  -- small times
  have hsmall_ev : ∀ᶠ t in 𝓝[Ioc s b] s, ∀ x y, Z t x y < η := by
    have h1 := eventually_abs_productEvolution_sub_lt hK hs hΦ (half_pos hη)
    have h2 := (eventually_abs_sqDistAt_sub_lt hab hg (Ico_subset_Icc_self hs)
      (half_pos hη)).filter_mono (nhdsWithin_le_nhds (s := Ioc s b))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 hts x y
    have hab' : t ∈ Icc a b := ⟨hs.1.trans hts.1.le, hts.2⟩
    have e1 := abs_lt.mp (ht1 x y)
    have e2 := abs_lt.mp (ht2 hab' (x, y))
    have e3 : 0 ≤ (Hn + δ) * (t - s) := mul_nonneg (by linarith) (by linarith [hts.1])
    simp only [hZdef, hVdef, hDdef]
    change productEvolution g K s Φ t x y - sqDistAt g t (x, y) - (Hn + δ) * (t - s) < η
    linarith [e1.2, e2.1]
  obtain ⟨u, hu, hIoo⟩ : ∃ u, s < u ∧ Ioo s u ⊆ {t | ∀ x y, Z t x y < η} := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hs.2] at hsmall_ev
    exact (mem_nhdsGT_iff_exists_Ioo_subset).mp hsmall_ev
  set t₁ : ℝ := min ((s + u) / 2) ((s + τ) / 2) with ht₁def
  have ht₁s : s < t₁ := lt_min (by linarith) (by linarith [hτ.1])
  have ht₁u : t₁ < u := (min_le_left _ _).trans_lt (by linarith)
  have ht₁τ : t₁ < τ := (min_le_right _ _).trans_lt (by linarith [hτ.1])
  have hsmall : ∀ t ∈ Ioc s t₁, ∀ x y, Z t x y < η := fun t ht =>
    hIoo ⟨ht.1, ht.2.trans_lt ht₁u⟩
  -- continuity of `Z` on `[t₁, τ] × M × M`
  set S : Set (ℝ × M × M) := Icc t₁ τ ×ˢ univ with hSdef
  have hZc : ContinuousOn (fun q : ℝ × M × M => Z q.1 q.2.1 q.2.2) S := by
    have hV := (continuousOn_productEvolution hK hs.1 ht₁s hΦ).mono
      (prod_mono (Icc_subset_Icc_right hτ.2.le) subset_rfl)
    have hD := ((continuousOn_dist_time hab hg).pow 2).mono
      (prod_mono (Icc_subset_Icc (hs.1.trans ht₁s.le) hτ.2.le) subset_rfl)
    exact (hV.sub hD).sub
      ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_univ
  set KS : Set (ℝ × M × M) := S ∩ (fun q : ℝ × M × M => Z q.1 q.2.1 q.2.2) ⁻¹' Ici η with hKS
  have hKSc : IsCompact KS :=
    hSc.of_isClosed_subset (hZc.preimage_isClosed_of_isClosed hSc.isClosed isClosed_Ici)
      inter_subset_left
  set A : Set ℝ := Prod.fst '' KS with hA
  have hAc : IsCompact A := hKSc.image continuous_fst
  have hτA : τ ∈ A :=
    ⟨(τ, x₀, y₀), ⟨⟨⟨ht₁τ.le, le_rfl⟩, mem_univ _⟩, show η ≤ Z τ x₀ y₀ from le_rfl⟩, rfl⟩
  set ts : ℝ := sInf A with htsdef
  obtain ⟨⟨tq0, p, p'⟩, hqK, hq⟩ : ts ∈ A := hAc.sInf_mem ⟨τ, hτA⟩
  simp only at hq
  rw [hq] at hqK
  have htsI : ts ∈ Icc t₁ τ := hqK.1.1
  have hZq : η ≤ Z ts p p' := hqK.2
  have hbdd : BddBelow A := hAc.bddBelow
  have ht₁ts : t₁ < ts := by
    rcases htsI.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hZq
      exact absurd (hsmall t₁ ⟨ht₁s, le_rfl⟩ p p') (not_lt.mpr hZq)
  have hbefore : ∀ t ∈ Ioo s ts, ∀ x y, Z t x y < η := by
    intro t ht x y
    by_cases htt : t ≤ t₁
    · exact hsmall t ⟨ht.1, htt⟩ x y
    · push Not at htt
      by_contra hge
      push Not at hge
      have htA : t ∈ A := ⟨(t, x, y), ⟨⟨⟨htt.le, ht.2.le.trans htsI.2⟩, mem_univ _⟩, hge⟩, rfl⟩
      exact absurd (csInf_le hbdd htA) (not_le.mpr ht.2)
  have htsb : ts < b := htsI.2.trans_lt hτ.2
  have hsts : s < ts := ht₁s.trans ht₁ts
  -- at the first time, `Z ts ≤ η` everywhere
  have hle_all : ∀ x y, Z ts x y ≤ η := by
    intro x y
    have hcont : ContinuousWithinAt (fun t => Z t x y) (Icc t₁ τ) ts :=
      (hZc.comp (continuous_id.prodMk (continuous_const (y := ((x, y) : M × M)))).continuousOn
        (fun t ht => ⟨ht, mem_univ _⟩)) ts htsI
    have ht : Tendsto (fun t => Z t x y) (𝓝[<] ts) (𝓝 (Z ts x y)) := by
      have h := hcont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl htsI.2))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT ht₁ts] at h
      exact h
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁ts] with t htI
    exact (hbefore t ⟨ht₁s.trans htI.1, htI.2⟩ x y).le
  have hZeq : Z ts p p' = η := le_antisymm (hle_all p p') hZq
  -- the spatial maxima at `(p, p')`
  have hmax₁ : IsLocalMax
      (fun z => V ts z p' - (riemannianEDistOf (I := I) (g ts) z p').toReal ^ 2) p := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h := hle_all z p'
    rw [← hZeq] at h
    simp only [hZdef, hDdef, sqDistAt] at h
    linarith
  have hmax₂ : IsLocalMax
      (fun z => V ts p z - (riemannianEDistOf (I := I) (g ts) p z).toReal ^ 2) p' := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h := hle_all p z
    rw [← hZeq] at h
    simp only [hZdef, hDdef, sqDistAt] at h
    linarith
  have hw₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => V ts z p') :=
    contMDiff_productEvolution_left hK hs.1 hsts htsb.le hΦ p'
  have hw₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => V ts p z) :=
    contMDiff_productEvolution_right hK hs.1 hsts htsb.le hΦ p
  -- the heat equation on `M × M` at `(ts, p, p')`
  set L : ℝ := sliceLaplacian g ts (fun z => V ts z p') p +
    sliceLaplacian g ts (fun z => V ts p z) p' with hLdef
  have hderiv : HasDerivAt (fun r => V r p p') L ts :=
    hasDerivAt_productEvolution hK hs.1 ⟨hsts, htsb⟩ hΦ p p'
  have hslope : Tendsto (slope (fun r => V r p p') ts) (𝓝[<] ts) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun t (ht : t < ts) => ne_of_lt ht)
  -- increments from the left
  have hinc : ∀ t ∈ Ioo t₁ ts,
      (Hn + δ) * (ts - t) + (D ts p p' - D t p p') < V ts p p' - V t p p' := by
    intro t ht
    have h := hbefore t ⟨ht₁s.trans ht.1, ht.2⟩ p p'
    rw [← hZeq] at h
    simp only [hZdef] at h
    linarith
  rcases eq_or_ne p p' with hpp | hpp
  · -- the diagonal: `Δ_x V + Δ_y V ≤ 4n ≤ H_n`
    subst hpp
    have hD0 (t : ℝ) : D t p p = 0 := by
      simp only [hDdef, sqDistAt, riemannianEDistOf_self, ENNReal.toReal_zero]
      norm_num
    have hlow : Hn + δ ≤ L := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁ts] with t ht
      refine slope_ge_of_sub_gt ht.2 ?_
      have h := hinc t ht
      rw [hD0, hD0, sub_zero, add_zero] at h
      exact h
    have hup : L ≤ 4 * n :=
      laplacian_add_le_of_isLocalMax_sub_sqDist_self (g ts) p hw₁ hw₂ hmax₁ hmax₂
    linarith
  · -- off the diagonal: the two-point barrier along a minimizing geodesic
    obtain ⟨σ, hσs, hσ0, hσd, hunit, hbar⟩ := exists_minimizingGeodesic_twoPoint_barrier (g ts) hpp
    set d : ℝ := (riemannianEDistOf (I := I) (g ts) p p').toReal with hddef
    set Rint : ℝ := ∫ u in (0 : ℝ)..d, ricciTensor (I := I) (g ts) (σ u)
      (curveVelocity (I := I) σ u) (curveVelocity (I := I) σ u) with hRint
    have hδ4 : 0 < δ / 4 := by positivity
    have hup : L ≤ ((n : ℝ) - 1) * Real.pi ^ 2 / 2 + 4 - 2 * d * Rint + δ / 4 :=
      hbar _ _ hw₁ hw₂ hmax₁ hmax₂ (δ / 4) hδ4
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hats : a < ts := hs.1.trans_lt hsts
    have htime := eventually_sq_riemannianEDistOf_le (D := RealTimeInterval.closed a b hab) hg hsrf
      (t₀ := ts) ⟨hats, htsb⟩ (Ioo_mem_nhds hats htsb) (hσs.of_le (by simp)) hunit hd0 hδ4
    rw [hσ0, hσd] at htime
    have hlow : Hn + δ - 2 * d * Rint - δ / 4 ≤ L := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁ts, htime] with t ht hdt
      refine slope_ge_of_sub_gt ht.2 ?_
      have h1 := hinc t ht
      have hDts : D ts p p' = d ^ 2 := rfl
      have hDt : D t p p' = (riemannianEDistOf (I := I) (g t) p p').toReal ^ 2 := rfl
      rw [hDts, hDt] at h1
      linarith
    rw [hHn] at hlow
    linarith

/-- **The maximum principle up to the final time.** For `a ≤ s < τ ≤ b` and all `x, y`,
`∫∫ K(x,τ;·,s) K(y,τ;·,s) d_s² ≤ d_τ(x, y)² + H_n (τ - s)`. -/
theorem productEvolution_sqDistAt_le (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) {s τ : ℝ}
    (hs : s ∈ Ico a b) (hτ : τ ∈ Ioc s b) (x y : M) :
    productEvolution g K s (sqDistAt g s) τ x y ≤
      sqDistAt g τ (x, y) + (bamlerHn (Module.finrank ℝ E) : ℝ) * (τ - s) := by
  rcases hτ.2.lt_or_eq with hlt | heq
  · exact productEvolution_sqDistAt_le_of_lt hab hg hK hsrf hs ⟨hτ.1, hlt⟩ x y
  set Hn : ℝ := (bamlerHn (Module.finrank ℝ E) : ℝ)
  set c : ℝ := (s + τ) / 2 with hcdef
  have hsc : s < c := by rw [hcdef]; linarith [hτ.1]
  have hcτ : c < τ := by rw [hcdef]; linarith [hτ.1]
  have hΦ : Continuous (sqDistAt g s) := continuous_sqDistAt g s
  have hV : ContinuousWithinAt (fun t => productEvolution g K s (sqDistAt g s) t x y)
      (Icc c b) τ :=
    ((continuousOn_productEvolution hK hs.1 hsc hΦ).comp
      (continuous_id.prodMk (continuous_const (y := ((x, y) : M × M)))).continuousOn
      (fun t ht => ⟨ht, mem_univ _⟩)) τ ⟨hcτ.le, hτ.2⟩
  have hD : ContinuousWithinAt (fun t => sqDistAt g t (x, y)) (Icc a b) τ :=
    (((continuousOn_dist_time hab hg).pow 2).comp
      (continuous_id.prodMk (continuous_const (y := ((x, y) : M × M)))).continuousOn
      (fun t ht => ⟨ht, mem_univ _⟩)) τ ⟨hs.1.trans hτ.1.le, hτ.2⟩
  have hsub1 : Ioo c τ ⊆ Icc c b := fun t ht => ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  have hsub2 : Ioo c τ ⊆ Icc a b := fun t ht => ⟨hs.1.trans (hsc.trans ht.1).le, ht.2.le.trans hτ.2⟩
  have hV' : Tendsto (fun t => productEvolution g K s (sqDistAt g s) t x y) (𝓝[<] τ)
      (𝓝 (productEvolution g K s (sqDistAt g s) τ x y)) := by
    have h := hV.mono hsub1
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hcτ] at h
  have hD' : Tendsto (fun t => sqDistAt g t (x, y) + Hn * (t - s)) (𝓝[<] τ)
      (𝓝 (sqDistAt g τ (x, y) + Hn * (τ - s))) := by
    have h := hD.mono hsub2
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hcτ] at h
    exact h.add ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto hV' hD' ?_
  filter_upwards [Ioo_mem_nhdsLT hcτ] with t ht
  exact productEvolution_sqDistAt_le_of_lt hab hg hK hsrf hs ⟨hsc.trans ht.1, heq ▸ ht.2⟩ x y

/-- **The variance bound for the conjugate heat-kernel measures.** For `a ≤ s < t ≤ b` and all
`x, y`, `Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_t(x, y)² + H_n (t - s)`. -/
theorem metricVariance_timeKernel_le (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) {s t : ℝ}
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    metricVariance (X := RiemannianSlice (g s)) (timeKernel (sliceVolume g) K s t x)
        (timeKernel (sliceVolume g) K s t y) ≤
      edist (RiemannianSlice.ofManifold (g t) x) (RiemannianSlice.ofManifold (g t) y) ^ 2 +
        ENNReal.ofReal ((bamlerHn (Module.finrank ℝ E) : ℝ) * (t - s)) := by
  rw [metricVariance_timeKernel_eq hK has hst htb x y]
  have hedist :
      edist (RiemannianSlice.ofManifold (g t) x) (RiemannianSlice.ofManifold (g t) y) ^ 2 =
        ENNReal.ofReal (sqDistAt g t (x, y)) := by
    rw [sqDistAt, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (I := I) (g t) x y)]
    rfl
  have hHn : (0 : ℝ) ≤ (bamlerHn (Module.finrank ℝ E) : ℝ) * (t - s) :=
    mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr hst.le)
  have hD : 0 ≤ sqDistAt g t (x, y) := sq_nonneg _
  rw [hedist, ← ENNReal.ofReal_add hD hHn]
  exact ENNReal.ofReal_le_ofReal
    (productEvolution_sqDistAt_le hab hg hK hsrf ⟨has, hst.trans_le htb⟩ ⟨hst, htb⟩ x y)

/-- **Journal Theorem 3.36(B), evolving case: `H_n`-concentration.** Let `g_t`, `t ∈ [a, b]`, be a
smooth super Ricci flow (`MetricFamilySmoothOn` on the closed slab and `∂_t g ≥ -2 Ric` on
`(a, b)`) on a compact connected boundaryless `n`-manifold, and let `K` be its heat kernel
(`IsEvolvingHeatKernel g a b K`, the only analytic hypothesis). Then for every set of times
`J ⊆ [a, b]` the metric flow `evolvingFlowOn hab hg hK hsrf hJ` is `H_n`-concentrated,
`H_n = (n - 1)π²/2 + 4`: `Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_t(x, y)² + H_n (t - s)`. -/
theorem isHConcentrated_evolvingFlowOn_bamlerHn (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) {J : Set ℝ}
    (hJ : J ⊆ Icc a b) :
    (evolvingFlowOn hab hg hK hsrf hJ).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := by
  intro s t hst x y
  rcases (Subtype.coe_le_coe.mpr hst).lt_or_eq with hlt | heq
  · exact metricVariance_timeKernel_le hab hg hK hsrf (hJ s.2).1 hlt (hJ t.2).2 x y
  · have hts : t = s := (Subtype.ext heq).symm
    subst hts
    rw [(evolvingFlowOn hab hg hK hsrf hJ).kernel_refl, Kernel.id_apply, Kernel.id_apply,
      metricVariance_dirac_dirac]
    exact le_self_add

/-- **`H_n`-concentration of the evolving metric flow on `[a, b]`** (the case `J = [a, b]` of
`isHConcentrated_evolvingFlowOn_bamlerHn`). -/
theorem isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_bamlerHn (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_evolvingFlowOn_bamlerHn hab hg hK hsrf (subset_refl (Icc a b))

/-- **`H_n`-concentration of the evolving metric flow on `[a, b]`**: the former name of
`isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_bamlerHn`. -/
@[deprecated (since := "2026-11-01")]
alias isHConcentrated_evolvingMetricFlowOfSuperRicciFlow'_bamlerHn :=
  isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_bamlerHn

/-- **Existence form, conditional only on heat-kernel existence.** For a smooth super Ricci flow
on `[a, b]` whose heat kernel exists (`CompactEvolvingHeatKernelConclusion g a b`), some heat
kernel `K` gives the metric flow `evolvingMetricFlowOfSuperRicciFlow` (journal Theorem 3.36,
first assertion), and that metric flow is `H_n`-concentrated (journal Theorem 3.36(B)). -/
theorem exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hex : CompactEvolvingHeatKernelConclusion g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).IsHConcentrated
        (bamlerHn (Module.finrank ℝ E)) := by
  obtain ⟨K, hK, -⟩ := hex
  exact ⟨K, hK, isHConcentrated_evolvingMetricFlowOfSuperRicciFlow_bamlerHn hab hg hK hsrf⟩

/-- **Existence form of journal Theorem 3.36, first assertion and (B)**: the former name of
`exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow`. -/
@[deprecated (since := "2026-11-01")]
alias exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow' :=
  exists_isHConcentrated_evolvingMetricFlowOfSuperRicciFlow

end Bamler.SmoothFlow

end
