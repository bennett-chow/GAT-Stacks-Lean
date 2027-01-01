/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowInitialGradient
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Analysis.Heat.StaticHeatPDE
import RicciFlow.Analysis.Heat.StaticSemigroupApproximateIdentity
import RicciFlow.MeasureTheory.WassersteinOne.Duality

/-!
# The natural topology of the static metric flow is the product topology

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
last assertion, static case: if `I` is left-open, the natural topology of the metric flow (3.11)
agrees with the product topology on `M × I`. The source cites "standard parabolic estimates".

Here the metric flow is `ricciNonnegStaticMetricFlow g hg J` of a metric `g` with `Ric ≥ 0` on a
compact connected boundaryless manifold. The two parabolic estimates used are proved:
- `eventually_dist_integral_staticHeatKernel_lt`: the static heat semigroup is a uniform
  approximate identity on continuous functions;
- `eventually_lintegral_edist_staticHeatKernel_lt`: uniformly in the base point,
  `d_{W₁}(δ_x, ν_{x, s + τ; s}) = ∫ d(x, ·) dν_{x, s + τ; s} → 0` as `τ → 0`;
- `eventually_wassersteinOnePrimal_kernelProbability_lt`: for a fixed earlier time `s`, the rows
  `ν_{y, t'; s}` depend `W₁`-continuously on `(y, t')` with `t' > s` (heat-kernel continuity and
  Kantorovich–Rubinstein duality).

Main result: `staticSpaceTimeHomeomorph`, a homeomorphism from the space-time of the static
metric flow with its natural topology (journal Definition 3.32) to `M × J` with the product
topology, sending `(t, x)` to `(x, t)`, whenever every time of `J` is a left-accumulation time
(for an interval: `J` is left-open). Continuity of the map to `M × J` holds for every `J`
(`continuous_spaceTimeToProd`).
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

section Analytic

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- The identification of the manifold with its slice is continuous. -/
theorem continuous_ofManifold (g : SmoothRiemannianMetric I M) :
    Continuous (RiemannianSlice.ofManifold g) :=
  continuous_id

/-- **Uniform short-time concentration of the static kernels.** For every `ε > 0`, for all
small `τ ≥ 0`, `∫ d_g(x, ·) dν_{x, s + τ; s} < ε` for all `s` and `x`. This is
`d_{W₁}(δ_x, ν_{x, s + τ; s}) < ε`. -/
theorem eventually_lintegral_edist_staticHeatKernel_lt [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∀ s : ℝ, ∀ x : M,
      ∫⁻ z, edist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g z)
        ∂staticHeatKernel g s (s + τ) x < ENNReal.ofReal ε := by
  have := borelSpace_borelOf M
  obtain ⟨T, -, hTfin, hcover⟩ := finite_cover_balls_of_compact (X := RiemannianSlice g)
    isCompact_univ (by positivity : 0 < ε / 3)
  have hdc (w : RiemannianSlice g) :
      Continuous fun z : M => dist w (RiemannianSlice.ofManifold g z) :=
    continuous_const.dist (continuous_ofManifold g)
  have hev : ∀ w ∈ T, ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∀ s : ℝ, ∀ x : M,
      dist (∫ y, dist w (RiemannianSlice.ofManifold g y) ∂staticHeatKernel g s (s + τ) x)
        (dist w (RiemannianSlice.ofManifold g x)) < ε / 3 :=
    fun w _ => eventually_dist_integral_staticHeatKernel_lt g (hdc w) (by positivity)
  filter_upwards [(eventually_all_finite hTfin).mpr hev] with τ hτ s x
  obtain ⟨w, hwT, hxw⟩ : ∃ w ∈ T, RiemannianSlice.ofManifold g x ∈ Metric.ball w (ε / 3) := by
    simpa only [mem_iUnion, exists_prop] using hcover (mem_univ (RiemannianSlice.ofManifold g x))
  have hxw' : dist (RiemannianSlice.ofManifold g x) w < ε / 3 := hxw
  set κ := staticHeatKernel g s (s + τ) x with hκ
  have hint1 : Integrable (fun z => dist (RiemannianSlice.ofManifold g x)
      (RiemannianSlice.ofManifold g z)) κ :=
    integrable_staticHeatKernel_of_continuous g s (s + τ) (hdc _) x
  have hint2 : Integrable (fun z => dist w (RiemannianSlice.ofManifold g z)) κ :=
    integrable_staticHeatKernel_of_continuous g s (s + τ) (hdc w) x
  have hedist : (fun z => edist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g z))
      = fun z => ENNReal.ofReal (dist (RiemannianSlice.ofManifold g x)
        (RiemannianSlice.ofManifold g z)) :=
    funext fun z => edist_dist _ _
  rw [hedist, ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun z => dist_nonneg)]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
  have hw := hτ w hwT s x
  rw [Real.dist_eq, abs_lt] at hw
  have hwx : dist w (RiemannianSlice.ofManifold g x) < ε / 3 := by
    rw [dist_comm]
    exact hxw'
  calc ∫ z, dist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g z) ∂κ
      ≤ ∫ z, (dist (RiemannianSlice.ofManifold g x) w +
          dist w (RiemannianSlice.ofManifold g z)) ∂κ :=
        integral_mono hint1 ((integrable_const _).add hint2) fun z => dist_triangle _ _ _
    _ = dist (RiemannianSlice.ofManifold g x) w +
          ∫ z, dist w (RiemannianSlice.ofManifold g z) ∂κ := by
        rw [integral_add (integrable_const _) hint2, integral_const]
        simp
    _ < ε := by linarith

/-- **Uniform continuity of the heat kernel in the first two variables.** For `τ₀ > 0` and
`η > 0`, if `(τ, y)` is close to `(τ₀, x₀)` then `|H(τ, y, z) - H(τ₀, x₀, z)| < η` for all `z`. -/
theorem eventually_dist_heatKernel_lt (g : SmoothRiemannianMetric I M) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (x₀ : M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × M in 𝓝 (τ₀, x₀), ∀ z : M,
      dist (heatKernel g p.1 p.2 z) (heatKernel g τ₀ x₀ z) < η := by
  have hc : ContinuousOn (fun w : (ℝ × M) × M => heatKernel g w.1.1 w.1.2 w.2)
      ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
    have h := (continuousOn_heatKernel g).comp
      ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
        (s := (Ioi (0 : ℝ) ×ˢ (univ : Set M)) ×ˢ (univ : Set M)))
      (fun w hw => ⟨hw.1.1, mem_univ _⟩)
    simpa only [Function.comp_def] using h
  have hq : ((τ₀, x₀) : ℝ × M) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set M) := ⟨hτ₀, mem_univ _⟩
  obtain ⟨v, hv, hvu⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun (p : ℝ × M) (z : M) => heatKernel g p.1 p.2 z)
    (by simpa only [Function.uncurry_def] using hc) hq (Metric.dist_mem_uniformity hη)
  rw [(isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq hq] at hv
  filter_upwards [hv] with p hp z
  exact hvu p hp z (mem_univ z)

end Analytic

/-- For `s < t` and continuous `f`, `∫ f dν_{x,t;s} = ∫ H_g(t - s, x, z) (f z - c) dg(z) + c`. -/
theorem integral_staticHeatKernel_eq_add [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hst : s < t) {f : M → ℝ} (hf : Continuous f) (c : ℝ) (x : M) :
    ∫ z, f z ∂staticHeatKernel g s t x =
      ∫ z, heatKernel g (t - s) x z * (f z - c) ∂riemannianVolumeMeasure I M g + c := by
  have := borelSpace_borelOf M
  have hi := integrable_staticHeatKernel_of_continuous g s t hf x
  rw [← integral_staticHeatKernel g hst (fun z => f z - c) x,
    integral_sub hi (integrable_const c), integral_const]
  simp

section Flow

variable [ConnectedSpace M] (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g) {J : Set ℝ}

/-- **`W₁`-continuity of the rows in the terminal point.** For `s < t` in `J` and `ε > 0`, the
rows `ν_{y, t'; s}` with `(y, t')` close to `(x, t)` are `W₁`-close to `ν_{x, t; s}`. -/
theorem eventually_wassersteinOnePrimal_kernelProbability_lt (s t : J) (hst : s < t) (x : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : M × J in 𝓝 (x, t), ∀ h : s ≤ q.2,
      wassersteinOnePrimal ((ricciNonnegStaticMetricFlow g hg J).kernelProbability s t hst.le x)
        ((ricciNonnegStaticMetricFlow g hg J).kernelProbability s q.2 h q.1) <
        ENNReal.ofReal ε := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hst' : (s : ℝ) < t := hst
  set D : ℝ := Metric.diam (univ : Set (RiemannianSlice g)) with hDdef
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hD (a b : RiemannianSlice g) : dist a b ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b)
  set V : ℝ := (riemannianVolumeMeasure I M g).real univ with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (2 * ((D + 1) * (V + 1))) with hηdef
  have hpos : 0 < 2 * ((D + 1) * (V + 1)) := by positivity
  have hη : 0 < η := div_pos hε hpos
  have hlt : η * D * V < ε := by
    have h1 : η * (2 * ((D + 1) * (V + 1))) = ε := div_mul_cancel₀ ε hpos.ne'
    nlinarith [mul_nonneg hD0 hV0, mul_nonneg (mul_nonneg hη.le hD0) hV0]
  have htime : ∀ᶠ q : M × J in 𝓝 (x, t), (s : ℝ) < q.2 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hst')
  have hmap : Tendsto (fun q : M × J => ((q.2 : ℝ) - s, q.1)) (𝓝 (x, t))
      (𝓝 ((t : ℝ) - s, x)) :=
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
      continuous_fst).tendsto (x, t)
  have hker := hmap.eventually (eventually_dist_heatKernel_lt g (sub_pos.mpr hst') x hη)
  filter_upwards [htime, hker] with q hq hqk h
  refine (wassersteinOnePrimal_le_wassersteinOne _ _).trans_lt ?_
  refine lt_of_le_of_lt ((wassersteinOne_le_iff _ _ _).mpr fun f hf => ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt)
  refine ENNReal.ofReal_le_ofReal ?_
  have hfc : Continuous fun z : M => f z := f.continuous
  set c : ℝ := f x with hc
  have e1 := integral_staticHeatKernel_eq_add g hst' hfc c x
  have e2 := integral_staticHeatKernel_eq_add g hq hfc c q.1
  have hH₁ : Continuous fun z => heatKernel g ((t : ℝ) - s) x z :=
    (heatKernel_right_contMDiff g (sub_pos.mpr hst') x).continuous
  have hH₂ : Continuous fun z => heatKernel g ((q.2 : ℝ) - s) q.1 z :=
    (heatKernel_right_contMDiff g (sub_pos.mpr hq) q.1).continuous
  have hi₁ : Integrable (fun z => heatKernel g ((t : ℝ) - s) x z * (f z - c))
      (riemannianVolumeMeasure I M g) :=
    (hH₁.mul (hfc.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun z => heatKernel g ((q.2 : ℝ) - s) q.1 z * (f z - c))
      (riemannianVolumeMeasure I M g) :=
    (hH₂.mul (hfc.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ∫ z, f z ∂staticHeatKernel g s t x - ∫ z, f z ∂staticHeatKernel g s q.2 q.1 ≤ _
  rw [e1, e2, add_sub_add_right_eq_sub, ← integral_sub hi₁ hi₂]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := riemannianVolumeMeasure I M g)
    (C := η * D) (f := fun z => heatKernel g ((t : ℝ) - s) x z * (f z - c) -
      heatKernel g ((q.2 : ℝ) - s) q.1 z * (f z - c)) (ae_of_all _ fun z => by
        rw [← sub_mul, norm_mul]
        have h1 : ‖heatKernel g ((t : ℝ) - s) x z - heatKernel g ((q.2 : ℝ) - s) q.1 z‖ ≤ η := by
          rw [← dist_eq_norm, dist_comm]
          exact (hqk z).le
        have h2 : ‖f z - c‖ ≤ D := by
          rw [← dist_eq_norm, hc]
          have := hf.dist_le_mul z x
          simp only [NNReal.coe_one, one_mul] at this
          exact this.trans (hD _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) hη.le)
  exact hb

/-- The identification of space-time with `M × J`: `(t, x) ↦ (x, t)`. -/
def spaceTimeToProd (p : (ricciNonnegStaticMetricFlow g hg J).SpaceTime) : M × J :=
  (p.point, p.time)

/-- The identification of `M × J` with space-time: `(x, t) ↦ (t, x)`. -/
def prodToSpaceTime (q : M × J) : (ricciNonnegStaticMetricFlow g hg J).SpaceTime :=
  ⟨q.2, q.1⟩

/-- **Natural-topology continuity of the identification with `M × J`.** For every set of times
`J`, the map `(t, x) ↦ (x, t)` from space-time with its natural topology to `M × J` with the
product topology is continuous: product neighbourhoods contain all small parabolic balls. -/
theorem continuous_spaceTimeToProd : Continuous (spaceTimeToProd g hg (J := J)) := by
  have := borelSpace_borelOf M
  rw [continuous_def]
  intro V hV
  rw [MetricFlow.isOpen_natural_iff]
  rintro ⟨t, x⟩ hp
  have hV' : V ∈ 𝓝 ((x : M), t) := hV.mem_nhds hp
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hV'
  have hA' : A ∈ 𝓝 (RiemannianSlice.ofManifold g x) := hA
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hA'
  obtain ⟨δ, hδ, htball⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨δU, hδU, hU⟩ := exists_pos_of_eventually_nhdsGE
    (eventually_lintegral_edist_staticHeatKernel_lt g (by positivity : 0 < ε / 3))
  set ρ : ℝ := min (ε / 3) (min 1 (min (δ / 2) (δU / 4))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ ≤ ε / 3 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρU : ρ ≤ δU / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ.toNNReal, Real.toNNReal_pos.mpr hρ0, ?_⟩
  intro r' hr' hle hb q hq
  obtain ⟨hy, hup, hcost⟩ := hq
  obtain ⟨t', y⟩ := q
  have hr'ρ : (r' : ℝ) ≤ ρ := by
    have := NNReal.coe_le_coe.mpr hle
    rwa [Real.coe_toNNReal _ hρ0.le] at this
  have hr'0 : (0 : ℝ) ≤ r' := r'.coe_nonneg
  have hsq : ((r' ^ 2 : ℝ≥0) : ℝ) = (r' : ℝ) ^ 2 := by push_cast; ring
  have hsqρ : (r' : ℝ) ^ 2 ≤ ρ := by nlinarith
  change ((t : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ)) ≤ t' at hy
  change (t' : ℝ) ≤ t + ((r' ^ 2 : ℝ≥0) : ℝ) at hup
  rw [hsq] at hy hup
  refine hAB ⟨hball ?_, htball ?_⟩
  · -- the spatial estimate through the base time `s = t - r'²`
    set s : J := ⟨(t : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ), hb⟩ with hs
    have hs' : (s : ℝ) = t - (r' : ℝ) ^ 2 := by
      change (t : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ) = _
      rw [hsq]
    have hst : s ≤ t := by
      change (s : ℝ) ≤ t
      rw [hs']
      nlinarith
    have hst' : s ≤ t' := by
      change (s : ℝ) ≤ t'
      rw [hs']
      exact hy
    let F := ricciNonnegStaticMetricFlow g hg J
    let xs : F.Slice s := x
    let ys : F.Slice s := y
    let δx : ProbabilityMeasure (F.Slice s) := (Measure.dirac xs).toProbabilityMeasure
    let δy : ProbabilityMeasure (F.Slice s) := (Measure.dirac ys).toProbabilityMeasure
    have hxy : wassersteinOnePrimal δx δy = edist xs ys := by
      rw [wassersteinOnePrimal_dirac]
      exact lintegral_dirac' _ (measurable_edist_right)
    have hx : wassersteinOnePrimal δx (F.kernelProbability s t hst x) < ENNReal.ofReal (ε / 3) := by
      rw [wassersteinOnePrimal_dirac]
      have h := hU ((t : ℝ) - s) (by rw [hs']; nlinarith) (by rw [hs']; nlinarith) s x
      rw [add_sub_cancel] at h
      exact h
    have hyy : wassersteinOnePrimal (F.kernelProbability s t' hst' y) δy <
        ENNReal.ofReal (ε / 3) := by
      rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
      have h := hU ((t' : ℝ) - s) (by rw [hs']; linarith) (by rw [hs']; nlinarith) s y
      rw [add_sub_cancel] at h
      exact h
    have hmid : wassersteinOnePrimal (F.kernelProbability s t hst x)
        (F.kernelProbability s t' hst' y) < (r' : ℝ≥0∞) := hcost
    have htri : edist xs ys <
        ENNReal.ofReal (ε / 3) + (r' : ℝ≥0∞) + ENNReal.ofReal (ε / 3) := by
      rw [← hxy]
      calc wassersteinOnePrimal δx δy
          ≤ wassersteinOnePrimal δx (F.kernelProbability s t hst x) +
              wassersteinOnePrimal (F.kernelProbability s t hst x) δy :=
            wassersteinOnePrimal_triangle _ _ _
        _ ≤ wassersteinOnePrimal δx (F.kernelProbability s t hst x) +
              (wassersteinOnePrimal (F.kernelProbability s t hst x)
                (F.kernelProbability s t' hst' y) +
              wassersteinOnePrimal (F.kernelProbability s t' hst' y) δy) :=
            add_le_add le_rfl (wassersteinOnePrimal_triangle _ _ _)
        _ < ENNReal.ofReal (ε / 3) + ((r' : ℝ≥0∞) + ENNReal.ofReal (ε / 3)) :=
            ENNReal.add_lt_add hx (ENNReal.add_lt_add hmid hyy)
        _ = _ := by rw [add_assoc]
    have hsum : ENNReal.ofReal (ε / 3) + (r' : ℝ≥0∞) + ENNReal.ofReal (ε / 3) ≤
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hr'0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlt := htri.trans_le hsum
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
    exact (dist_comm ys xs).trans_lt hlt
  · change dist t' t < δ
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Continuity of the inverse identification at left-accumulation times.** If every time of
`J` is a left-accumulation time of `J`, the map `(x, t) ↦ (t, x)` from `M × J` with the product
topology to space-time with its natural topology is continuous. -/
theorem continuous_prodToSpaceTime (hJ : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    Continuous (prodToSpaceTime g hg (J := J)) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hq
  obtain ⟨r, hr, hUr⟩ :=
    (MetricFlow.isOpen_natural_iff (ricciNonnegStaticMetricFlow g hg J) U).mp hU ⟨t, x⟩ hq
  obtain ⟨r', hr', hle, hb⟩ := MetricFlow.exists_parabolicRadius_le
    (ricciNonnegStaticMetricFlow g hg J) ⟨t, x⟩ (hJ t t.2) r hr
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
  have hW := eventually_wassersteinOnePrimal_kernelProbability_lt g hg s t hst x
    (ε := (r' : ℝ)) hr'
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

/-- **Journal Theorem 3.36, last assertion, static case.** If every time of `J` is a
left-accumulation time of `J` (for an interval: `J` is left-open), the natural topology of the
static metric flow agrees with the product topology on `M × J`: `(t, x) ↦ (x, t)` is a
homeomorphism. -/
def staticSpaceTimeHomeomorph (hJ : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t) :
    (ricciNonnegStaticMetricFlow g hg J).SpaceTime ≃ₜ M × J where
  toFun := spaceTimeToProd g hg
  invFun := prodToSpaceTime g hg
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_spaceTimeToProd g hg
  continuous_invFun := continuous_prodToSpaceTime g hg hJ

/-- The homeomorphism sends `(t, x)` to `(x, t)`. -/
@[simp] theorem staticSpaceTimeHomeomorph_apply
    (hJ : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t)
    (p : (ricciNonnegStaticMetricFlow g hg J).SpaceTime) :
    staticSpaceTimeHomeomorph g hg hJ p = (p.point, p.time) :=
  rfl

/-- **Open sets of the natural topology** are exactly the sets whose image in `M × J` is open in
the product topology, when every time of `J` is a left-accumulation time. -/
theorem isOpen_natural_iff_isOpen_image
    (hJ : ∀ t ∈ J, MetricFlow.IsLeftAccumulationTime J t)
    (U : Set (ricciNonnegStaticMetricFlow g hg J).SpaceTime) :
    IsOpen U ↔ IsOpen (spaceTimeToProd g hg '' U) :=
  (staticSpaceTimeHomeomorph g hg hJ).isOpen_image.symm

/-- **Journal Theorem 3.36, last assertion, for `I = (a, b]`.** -/
def staticSpaceTimeHomeomorphIoc (a b : ℝ) :
    (ricciNonnegStaticMetricFlow g hg (Ioc a b)).SpaceTime ≃ₜ M × Ioc a b :=
  staticSpaceTimeHomeomorph g hg fun _ ht => MetricFlow.isLeftAccumulationTime_Ioc ht

/-- **Journal Theorem 3.36, last assertion, for an open set of times.** -/
def staticSpaceTimeHomeomorphOfIsOpen (hJ : IsOpen J) :
    (ricciNonnegStaticMetricFlow g hg J).SpaceTime ≃ₜ M × J :=
  staticSpaceTimeHomeomorph g hg fun _ ht => MetricFlow.isLeftAccumulationTime_of_isOpen hJ ht

end Flow

end Bamler.SmoothFlow

end
