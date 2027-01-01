/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingHeat
import RicciFlow.Bamler.MetricFlow.KernelTopology
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.MeasureTheory.WassersteinOne.Duality

/-!
# The natural topology of the evolving metric flow is the product topology

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
last assertion, evolving case: if `I` is left-open, the natural topology of the metric flow
(3.11) agrees with the product topology on `M × I`. The source cites "standard parabolic
estimates".

The flow is `evolvingFlowOn hab hg hK hsrf hJ`, the metric flow
`evolvingMetricFlowOfSuperRicciFlow` of a smooth super Ricci flow on `[a, b]` over a compact
connected boundaryless manifold, restricted to a set of times `J ⊆ [a, b]`. As for the first
assertion, the only analytic hypothesis is the evolving heat-kernel contract
`IsEvolvingHeatKernel g a b K` (heat-kernel existence, unproved here).

The parabolic estimates used are proved from the contract:
- `eventually_dist_kernel_lt`: the kernel `K(y, t'; z, s)` is continuous in `(t', y)`
  uniformly in `z` (local smooth extensions and compactness);
- `eventually_wassersteinOnePrimal_evolvingKernelProbability_lt`: for a fixed earlier time `s`,
  the rows `ν_{y, t'; s}` depend `W₁`-continuously on `(y, t')` (Kantorovich–Rubinstein duality);
- `tendsto_integral_timeKernel_point`: for continuous `φ` and `σ < t₀`, the function
  `x ↦ ∫ φ dν_{x, t₀; σ}`, read at the point of a space-time point, is continuous at the points
  of time `t₀` in the natural topology (backward-kernel continuity of metric flows, the
  semigroup law and uniform continuity of the solution in time);
- `eventually_point_mem_evolving`: these functions separate a point from closed sets (the contract's
  weak initial limit `weakEarlier`, Urysohn's lemma and compactness).
No uniform-in-time short-time estimate, and no regularity of the metrics beyond the contract,
is needed.

Main result: `evolvingSpaceTimeHomeomorph`, a homeomorphism from the space-time of the flow with
its natural topology (journal Definition 3.32) to `M × J` with the product topology, sending
`(t, x)` to `(x, t)`, whenever every time of `J` is a left-accumulation time (for an interval:
`J` is left-open). Continuity of the map to `M × J` holds for every `J ⊆ [a, b]`
(`continuous_evolvingSpaceTimeToProd`).
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

attribute [local instance] borelOf

section Analytic

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniform continuity of the kernel in the later variables.** For `a ≤ s < t₀ ≤ b` and
`η > 0`, if `(t, y)` is close to `(t₀, x₀)` with `s < t ≤ b`, then `|K(y, t; z, s) - K(x₀, t₀; z,
s)| < η` for all `z`. -/
theorem eventually_dist_kernel_lt (hK : IsEvolvingHeatKernel g a b K) {s t₀ : ℝ} (has : a ≤ s)
    (hst₀ : s < t₀) (ht₀b : t₀ ≤ b) (x₀ : M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × M in 𝓝[Ioc s b ×ˢ univ] (t₀, x₀), ∀ z : M,
      dist (K p.2 p.1 z s) (K x₀ t₀ z s) < η := by
  have hc : ContinuousOn (fun w : (ℝ × M) × M => K w.1.2 w.1.1 w.2 s)
      ((Ioc s b ×ˢ univ) ×ˢ univ) := by
    have h := (continuousOn_kernel_later hK.smooth has).comp
      ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
        (s := (Ioc s b ×ˢ (univ : Set M)) ×ˢ (univ : Set M)))
      (fun w hw => ⟨hw.1.1, mem_univ _⟩)
    simpa only [Function.comp_def] using h
  obtain ⟨v, hv, hvu⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun (p : ℝ × M) (z : M) => K p.2 p.1 z s) (by simpa only [Function.uncurry_def] using hc)
    (⟨⟨hst₀, ht₀b⟩, mem_univ _⟩ : ((t₀, x₀) : ℝ × M) ∈ Ioc s b ×ˢ (univ : Set M))
    (Metric.dist_mem_uniformity hη)
  filter_upwards [hv] with p hp z
  exact hvu p hp z (mem_univ z)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- For `a ≤ s < t ≤ b` and continuous `f`, `∫ f dν_{x,t;s} = ∫ K(x,t;z,s) (f z - c) dg_s(z) + c`
(unit mass of the rows). -/
theorem integral_timeKernel_eq_add (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) {f : M → ℝ} (hf : Continuous f) (c : ℝ) (x : M) :
    ∫ z, f z ∂timeKernel (sliceVolume g) K s t x =
      ∫ z, K x t z s * (f z - c) ∂sliceVolume g s + c := by
  have := borelSpace_borelOf M
  have hKc : Continuous fun z => K x t z s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp
      (continuous_const.prodMk continuous_id)
  have hi1 : Integrable (fun z => K x t z s * f z) (sliceVolume g s) :=
    (hKc.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun z => K x t z s * c) (sliceVolume g s) :=
    (hKc.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass := hK.mass s t has hst htb x
  rw [integral_timeKernel_eq_integral_mul hK has hst htb]
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_mul_const, hmass, one_mul, sub_add_cancel]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniform continuity in time of the evolution of continuous data.** For `a ≤ σ < t₀ ≤ b`,
continuous `φ` and `ε > 0`, if `t ∈ [σ, b]` is close to `t₀` then
`|∫ φ dν_{z,t;σ} - ∫ φ dν_{z,t₀;σ}| < ε` for all `z`. -/
theorem eventually_dist_integral_timeKernel_lt (hK : IsEvolvingHeatKernel g a b K) {σ t₀ : ℝ}
    (haσ : a ≤ σ) (hσt₀ : σ < t₀) (ht₀b : t₀ ≤ b) {φ : M → ℝ} (hφ : Continuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc σ b] t₀, ∀ z : M,
      dist (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t z)
        (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ z) < ε := by
  have hsol := hK.solvesContinuousData σ ⟨haσ, hσt₀.trans_le ht₀b⟩ φ hφ
  obtain ⟨v, hv, hvu⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun (t : ℝ) (z : M) => kernelEvolution g K σ φ t z) hsol.continuous
    (⟨hσt₀.le, ht₀b⟩ : t₀ ∈ Icc σ b) (Metric.dist_mem_uniformity hε)
  filter_upwards [hv, self_mem_nhdsWithin] with t ht htI z
  rw [integral_timeKernel_eq_kernelEvolution hK haσ htI.1 htI.2,
    integral_timeKernel_eq_kernelEvolution hK haσ hσt₀.le ht₀b]
  exact hvu t ht z (mem_univ z)

end Analytic

variable [ConnectedSpace M]
variable {hab : a ≤ b} {hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g}
  (hK : IsEvolvingHeatKernel g a b K) {hsrf : IsSuperRicciFlowOn g (Ioo a b)} {J : Set ℝ}
  {hJ : J ⊆ Icc a b}

/-- The evolving metric flow over `J`, in this file. -/
local notation "𝓕" => evolvingFlowOn hab hg hK hsrf hJ

/-- **`W₁`-continuity of the rows in the terminal point.** For `s < t` in `J` and `ε > 0`, the
rows `ν_{y, t'; s}` with `(y, t')` close to `(x, t)` are `W₁`-close to `ν_{x, t; s}`. -/
theorem eventually_wassersteinOnePrimal_evolvingKernelProbability_lt (s t : J) (hst : s < t) (x : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : M × J in 𝓝 (x, t), ∀ h : s ≤ q.2,
      wassersteinOnePrimal ((evolvingFlowOn hab hg hK hsrf hJ).kernelProbability s t hst.le x)
        ((evolvingFlowOn hab hg hK hsrf hJ).kernelProbability s q.2 h q.1) <
        ENNReal.ofReal ε := by
  have := borelSpace_borelOf M
  have has : a ≤ (s : ℝ) := (hJ s.2).1
  have htb : (t : ℝ) ≤ b := (hJ t.2).2
  have hst' : (s : ℝ) < t := hst
  set D : ℝ := Metric.diam (univ : Set (RiemannianSlice (g s))) with hDdef
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hD (p q : RiemannianSlice (g s)) : dist p q ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p) (mem_univ q)
  set V : ℝ := (sliceVolume g s).real univ with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (2 * ((D + 1) * (V + 1))) with hηdef
  have hpos : 0 < 2 * ((D + 1) * (V + 1)) := by positivity
  have hη : 0 < η := div_pos hε hpos
  have hlt : η * D * V < ε := by
    have h1 : η * (2 * ((D + 1) * (V + 1))) = ε := div_mul_cancel₀ ε hpos.ne'
    nlinarith [mul_nonneg hD0 hV0, mul_nonneg (mul_nonneg hη.le hD0) hV0]
  have htime : ∀ᶠ q : M × J in 𝓝 (x, t), (s : ℝ) < q.2 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hst')
  have hmap : Tendsto (fun q : M × J => ((q.2 : ℝ), q.1)) (𝓝 (x, t))
      (𝓝[Ioc (s : ℝ) b ×ˢ univ] ((t : ℝ), x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).tendsto (x, t)
    · filter_upwards [htime] with q hq
      exact ⟨⟨hq, (hJ q.2.2).2⟩, mem_univ _⟩
  have hker := hmap.eventually (eventually_dist_kernel_lt hK has hst' htb x hη)
  filter_upwards [htime, hker] with q hq hqk h
  have hqb : (q.2 : ℝ) ≤ b := (hJ q.2.2).2
  refine (wassersteinOnePrimal_le_wassersteinOne _ _).trans_lt ?_
  refine lt_of_le_of_lt ((wassersteinOne_le_iff _ _ _).mpr fun f hf => ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt)
  refine ENNReal.ofReal_le_ofReal ?_
  have hfc : Continuous fun z : M => f z := f.continuous
  set c : ℝ := f x with hc
  have e1 := integral_timeKernel_eq_add hK has hst' htb hfc c x
  have e2 := integral_timeKernel_eq_add hK has hq hqb hfc c q.1
  have hK₁ : Continuous fun z => K x t z s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst' htb).comp
      (continuous_const.prodMk continuous_id)
  have hK₂ : Continuous fun z => K q.1 q.2 z s :=
    (continuous_of_kernelSmoothOn hK.smooth has hq hqb).comp
      (continuous_const.prodMk continuous_id)
  have hi₁ : Integrable (fun z => K x t z s * (f z - c)) (sliceVolume g s) :=
    (hK₁.mul (hfc.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₂ : Integrable (fun z => K q.1 q.2 z s * (f z - c)) (sliceVolume g s) :=
    (hK₂.mul (hfc.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  change ∫ z, f z ∂timeKernel (sliceVolume g) K s t x -
    ∫ z, f z ∂timeKernel (sliceVolume g) K s q.2 q.1 ≤ _
  rw [e1, e2, add_sub_add_right_eq_sub, ← integral_sub hi₁ hi₂]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := sliceVolume g s)
    (C := η * D) (f := fun z => K x t z s * (f z - c) - K q.1 q.2 z s * (f z - c))
    (ae_of_all _ fun z => by
      rw [← sub_mul, norm_mul]
      have h1 : ‖K x t z s - K q.1 q.2 z s‖ ≤ η := by
        rw [← dist_eq_norm, dist_comm]
        exact (hqk z).le
      have h2 : ‖f z - c‖ ≤ D := by
        rw [← dist_eq_norm, hc]
        have := hf.dist_le_mul z x
        simp only [NNReal.coe_one, one_mul] at this
        exact this.trans (hD _ _)
      exact mul_le_mul h1 h2 (norm_nonneg _) hη.le)
  calc _ ≤ η * D * (sliceVolume g s).real univ := hb
    _ = η * D * V := rfl

/-- The identification of space-time with `M × J`: `(t, x) ↦ (x, t)`. -/
def evolvingSpaceTimeToProd (p : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime) : M × J :=
  (p.point, p.time)

/-- The identification of `M × J` with space-time: `(x, t) ↦ (t, x)`. -/
def evolvingProdToSpaceTime (q : M × J) : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime :=
  ⟨q.2, q.1⟩

/-- **Natural continuity of the evolution read at the point.** Let `t₀ ∈ J` be a
left-accumulation time of `J`, `a ≤ σ < t₀` and `φ` continuous. Then
`p ↦ ∫ φ dν_{p.point, t₀; σ}` is continuous at `(t₀, x₀)` in the natural topology. -/
theorem tendsto_integral_timeKernel_point {t₀ : J}
    (ht₀ : MetricFlow.IsLeftAccumulationTime J t₀) {σ : ℝ} (haσ : a ≤ σ) (hσt₀ : σ < t₀)
    {φ : M → ℝ} (hφ : Continuous φ) (x₀ : M) :
    Tendsto (fun p : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime =>
        ∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ p.point)
      (𝓝 ⟨t₀, x₀⟩) (𝓝 (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ x₀)) := by
  have := borelSpace_borelOf M
  have ht₀b : (t₀ : ℝ) ≤ b := (hJ t₀.2).2
  obtain ⟨s', hs'J, hs'l, hs't⟩ := ht₀ ((t₀ : ℝ) - σ) (sub_pos.mpr hσt₀)
  have hσs' : σ < s' := by linarith
  have hs'b : s' ≤ b := hs't.le.trans ht₀b
  have hφi : Integrable φ (sliceVolume g σ) :=
    hφ.integrable_of_hasCompactSupport (.of_compactSpace _)
  set ψ : M → ℝ := fun z => ∫ y, φ y ∂timeKernel (sliceVolume g) K σ s' z with hψ
  have hψc : Continuous ψ := continuous_integral_kernel_mul_of_integrable hK haσ hσs' hs'b hφi
  let s₁ : J := ⟨s', hs'J⟩
  let ψb : RiemannianSlice (g s') →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨ψ, hψc⟩
  -- the evolution at the variable time of the point
  set G : (𝓕).SpaceTime → ℝ := fun p => ∫ y, φ y ∂timeKernel (sliceVolume g) K σ p.time p.point
    with hG
  have hGc : ContinuousAt G ⟨t₀, x₀⟩ := by
    have hU : IsOpen {p : (𝓕).SpaceTime | s₁ < p.time} :=
      isOpen_Ioi.preimage (continuous_induced_rng.mpr (MetricFlow.continuous_time 𝓕))
    have hon : ContinuousOn G {p : (𝓕).SpaceTime | s₁ < p.time} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hh := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψb).comp
        (MetricFlow.continuous_pastKernelProbability 𝓕 s₁)
      refine hh.congr fun p => ?_
      have hlt : s' < (p.val.time : ℝ) := p.property
      have hpb : (p.val.time : ℝ) ≤ b := (hJ p.val.time.2).2
      change ∫ z, ψ z ∂timeKernel (sliceVolume g) K s' p.val.time p.val.point =
        ∫ y, φ y ∂timeKernel (sliceVolume g) K σ p.val.time p.val.point
      exact (integral_timeKernel_semigroup hK haσ hσs'.le hlt.le hpb
        (integrable_timeKernel_of_continuous hK haσ (hσs'.le.trans hlt.le) hpb hφ _)).symm
    exact hon.continuousAt (hU.mem_nhds (show s₁ < t₀ from hs't))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hunif := eventually_dist_integral_timeKernel_lt hK haσ hσt₀ ht₀b hφ (by positivity :
    0 < ε / 2)
  have htime : Tendsto (fun p : (𝓕).SpaceTime => (p.time : ℝ)) (𝓝 ⟨t₀, x₀⟩)
      (𝓝[Icc σ b] (t₀ : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((MetricFlow.continuous_time 𝓕)).tendsto _, ?_⟩
    have hlow : ∀ᶠ p : (𝓕).SpaceTime in 𝓝 ⟨t₀, x₀⟩, σ < (p.time : ℝ) :=
      ((MetricFlow.continuous_time 𝓕)).continuousAt.eventually (lt_mem_nhds hσt₀)
    filter_upwards [hlow] with p hp
    exact ⟨hp.le, (hJ p.time.2).2⟩
  filter_upwards [htime.eventually hunif, (Metric.tendsto_nhds.mp hGc) (ε / 2)
    (by positivity)] with p hp1 hp2
  have h1 : dist (G p) (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ p.point) < ε / 2 :=
    hp1 p.point
  have h2 : dist (G p) (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ x₀) < ε / 2 := hp2
  calc dist (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ p.point)
        (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ x₀)
      ≤ dist (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ p.point) (G p) +
          dist (G p) (∫ y, φ y ∂timeKernel (sliceVolume g) K σ t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Points of nearby space-time points are nearby.** At a left-accumulation time `t₀` of `J`,
for every neighbourhood `V` of `x₀` in `M`, the points of all space-time points close to
`(t₀, x₀)` in the natural topology lie in `V`. -/
theorem eventually_point_mem_evolving {t₀ : J} (ht₀ : MetricFlow.IsLeftAccumulationTime J t₀)
    (x₀ : M)
    {V : Set M} (hV : V ∈ 𝓝 x₀) :
    ∀ᶠ p in 𝓝 (⟨t₀, x₀⟩ : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime), (p.point : M) ∈ V := by
  have := borelSpace_borelOf M
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  have ht₀b : (t₀ : ℝ) ≤ b := (hJ t₀.2).2
  obtain ⟨s₀, hs₀J, -, hs₀t⟩ := ht₀ 1 one_pos
  have hat₀ : a < t₀ := ((hJ hs₀J).1).trans_lt hs₀t
  -- Urysohn function: `0` at `x₀`, `1` off `O`
  obtain ⟨φ, hφx, hφO, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    hO.isClosed_compl (disjoint_singleton_left.mpr (not_not.mpr hxO))
  have hφx₀ : φ x₀ = 0 := hφx (mem_singleton x₀)
  -- the weak initial limit at the later time `t₀`
  have hlim (y : M) : Tendsto (fun σ => ∫ z, φ z ∂timeKernel (sliceVolume g) K σ t₀ y)
      (𝓝[<] (t₀ : ℝ)) (𝓝 (φ y)) := by
    have h := hK.weakEarlier t₀ ⟨hat₀, ht₀b⟩ y φ φ.continuous
    rw [nhdsWithin_Ico_eq_nhdsLT hat₀] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hat₀] with σ hσ
    exact (integral_timeKernel_eq_integral_mul hK hσ.1.le hσ.2 ht₀b φ y).symm
  have hsep (y : ↥Oᶜ) : ∃ σ : ℝ, a ≤ σ ∧ σ < t₀ ∧
      (2 / 3 : ℝ) < ∫ z, φ z ∂timeKernel (sliceVolume g) K σ t₀ y ∧
      ∫ z, φ z ∂timeKernel (sliceVolume g) K σ t₀ x₀ < 1 / 3 := by
    have h1 := (hlim y).eventually (lt_mem_nhds (show (2 / 3 : ℝ) < φ y by
      rw [hφO y.2]; norm_num))
    have h2 := (hlim x₀).eventually (gt_mem_nhds (show φ x₀ < 1 / 3 by rw [hφx₀]; norm_num))
    have h3 : ∀ᶠ σ in 𝓝[<] (t₀ : ℝ), σ ∈ Ioo a (t₀ : ℝ) := Ioo_mem_nhdsLT hat₀
    obtain ⟨σ, ⟨hσa, hσt⟩, hσ1, hσ2⟩ := (h3.and (h1.and h2)).exists
    exact ⟨σ, hσa.le, hσt, hσ1, hσ2⟩
  choose σ hσa hσt hσ1 hσ2 using hsep
  set f : ↥Oᶜ → M → ℝ := fun y w => ∫ z, φ z ∂timeKernel (sliceVolume g) K (σ y) t₀ w with hf
  have hfc (y : ↥Oᶜ) : Continuous (f y) :=
    continuous_integral_kernel_mul_of_integrable hK (hσa y) (hσt y) ht₀b
      (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨T, hT⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover
    (fun y => {w | (2 / 3 : ℝ) < f y w}) (fun y => isOpen_lt continuous_const (hfc y))
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hσ1 ⟨y, hy⟩⟩)
  have hev : ∀ᶠ p in 𝓝 (⟨t₀, x₀⟩ : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime),
      ∀ i ∈ T, f i p.point < 1 / 3 := by
    rw [eventually_all_finset]
    intro i _
    exact (tendsto_integral_timeKernel_point hK ht₀ (hσa i) (hσt i) φ.continuous x₀).eventually
      (gt_mem_nhds (hσ2 i))
  filter_upwards [hev] with p hp
  refine hOV (by_contra fun hpO => ?_)
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hT hpO)
  exact absurd (hp i hi) (not_lt.mpr (le_of_lt (lt_trans (by norm_num) hpi)))

/-- **Natural-topology continuity of the identification with `M × J`.** For every set of times
`J ⊆ [a, b]`, the map `(t, x) ↦ (x, t)` from space-time with its natural topology to `M × J`
with the product topology is continuous. -/
theorem continuous_evolvingSpaceTimeToProd :
    Continuous
      (evolvingSpaceTimeToProd (hab := hab) (hg := hg) hK (hsrf := hsrf) (hJ := hJ)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : MetricFlow.IsLeftAccumulationTime J p.time
  · refine ContinuousAt.prodMk ?_
      (continuous_induced_rng.mpr (MetricFlow.continuous_time 𝓕)).continuousAt
    obtain ⟨t₀, x₀⟩ := p
    intro V hV
    exact eventually_point_mem_evolving hK hp x₀ hV
  · have hn := (isOpen_singleton_iff_nhds_eq_pure p).mp
      (MetricFlow.isOpen_singleton_of_not_leftAccumulation 𝓕 p hp)
    rw [ContinuousAt, hn]
    exact tendsto_pure_nhds _ _

/-- **Continuity of the inverse identification at left-accumulation times.** If every time of
`J ⊆ [a, b]` is a left-accumulation time of `J`, the map `(x, t) ↦ (t, x)` from `M × J` with the
product topology to space-time with its natural topology is continuous. -/
theorem continuous_evolvingProdToSpaceTime
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    Continuous
      (evolvingProdToSpaceTime (hab := hab) (hg := hg) hK (hsrf := hsrf) (hJ := hJ)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hq
  obtain ⟨r, hr, hUr⟩ := (MetricFlow.isOpen_natural_iff 𝓕 U).mp hU ⟨t, x⟩ hq
  obtain ⟨r', hr', hle, hb⟩ := MetricFlow.exists_parabolicRadius_le 𝓕 ⟨t, x⟩ (hJl t t.2) r hr
  have hsub := hUr r' hr' hle hb
  set s : J := ⟨(t : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ), hb⟩ with hs
  have hr'pos : (0 : ℝ) < ((r' ^ 2 : ℝ≥0) : ℝ) := by
    have : (0 : ℝ) < r' := hr'
    push_cast
    positivity
  have hst : s < t := by
    change (t : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ) < t
    linarith
  have hst' : (s : ℝ) < t := hst
  have hW := eventually_wassersteinOnePrimal_evolvingKernelProbability_lt hK (hab := hab) (hg := hg)
    (hsrf := hsrf) (hJ := hJ) s t hst x (ε := (r' : ℝ)) hr'
  have hup : ∀ᶠ q : M × J in 𝓝 (x, t), (q.2 : ℝ) < t + ((r' ^ 2 : ℝ≥0) : ℝ) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (show (t : ℝ) < t + ((r' ^ 2 : ℝ≥0) : ℝ) by linarith))
  have hlow : ∀ᶠ q : M × J in 𝓝 (x, t), (s : ℝ) < q.2 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hst')
  filter_upwards [hW, hup, hlow] with q hqW hqup hqlow
  apply hsub
  refine ⟨hqlow.le, hqup.le, ?_⟩
  have h := hqW hqlow.le
  rwa [ENNReal.ofReal_coe_nnreal] at h

/-- **Journal Theorem 3.36, last assertion, evolving case.** Let `g_t` be a smooth super Ricci
flow on `[a, b]` whose heat kernel `K` satisfies the evolving heat-kernel contract, and let
`J ⊆ [a, b]` be a set of times each of which is a left-accumulation time of `J` (for an
interval: `J` is left-open). Then the natural topology of the evolving metric flow over `J`
agrees with the product topology on `M × J`: `(t, x) ↦ (x, t)` is a homeomorphism. -/
def evolvingSpaceTimeHomeomorph (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime ≃ₜ M × J where
  toFun := evolvingSpaceTimeToProd hK
  invFun := evolvingProdToSpaceTime hK
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_evolvingSpaceTimeToProd hK
  continuous_invFun := continuous_evolvingProdToSpaceTime hK hJl

/-- The homeomorphism sends `(t, x)` to `(x, t)`. -/
@[simp] theorem evolvingSpaceTimeHomeomorph_apply
    (hJl : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t)
    (p : (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime) :
    evolvingSpaceTimeHomeomorph hK hJl p = (p.point, p.time) :=
  rfl

/-- **Journal Theorem 3.36, last assertion, evolving case, for `I = (a, b]`.** -/
def evolvingSpaceTimeHomeomorphIoc :
    (evolvingFlowOn hab hg hK hsrf (J := Ioc a b) Ioc_subset_Icc_self).SpaceTime ≃ₜ
      M × Ioc a b :=
  evolvingSpaceTimeHomeomorph hK fun _ ht => MetricFlow.isLeftAccumulationTime_Ioc ht

/-- **Journal Theorem 3.36, last assertion, evolving case, for an open set of times.** -/
def evolvingSpaceTimeHomeomorphOfIsOpen (hJo : IsOpen J) :
    (evolvingFlowOn hab hg hK hsrf hJ).SpaceTime ≃ₜ M × J :=
  evolvingSpaceTimeHomeomorph hK fun _ ht => MetricFlow.isLeftAccumulationTime_of_isOpen hJo ht

end Bamler.SmoothFlow

end
