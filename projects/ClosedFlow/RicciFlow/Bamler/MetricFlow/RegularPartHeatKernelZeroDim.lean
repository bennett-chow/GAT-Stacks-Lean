/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity
import RicciFlow.Geometry.Manifold.IsolatedPoints

/-!
# The heat kernel at zero-dimensional regular points

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal
Definition 9.11 allows charts with `dim M' = 0` (a discrete set of points). The chart estimates
of the conjugate heat equation used in `RegularPartHeatKernelContinuity` need positive dimension;
this file treats dimension `0` directly.

In dimension `0` the tangent spaces are trivial, so the Laplacian and the trace
`tr_g(∂_t g)` vanish (`sliceLaplacian_eq_zero_of_dim_eq_zero`,
`traceTimeDerivMetric_eq_zero_of_dim_eq_zero`), and the conjugate heat equation says that the
chart representation of `K(x;·)` is **constant in time** on each chart point
(`chartValue_regularPartHeatKernel_eq_of_dim_eq_zero`). Points of a zero-dimensional chart are
isolated, so `K(x; φ(q, s)) vol({q}) = ν_{x;s}(φ_s({q}))` is continuous in `x`; together this gives
**joint continuity of `K` at zero-dimensional regular points**
(`continuousAt_regularPartHeatKernel_of_dim_eq_zero`) and the `C^∞_loc` continuity of
`x ↦ K(x;·)` on zero-dimensional charts, where all time derivatives of positive order vanish
(`tendstoUniformlyOn_iteratedDerivWithin_of_dim_eq_zero`).
-/

open Set Filter MeasureTheory ProbabilityTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

variable (φ : F.RegularChart)

/-- In dimension `0` the Laplacian vanishes: it is the trace of an endomorphism of the zero
tangent space. -/
theorem sliceLaplacian_eq_zero_of_dim_eq_zero (h0 : φ.dim = 0) (t : ℝ) (f : φ.Carrier → ℝ)
    (q : φ.Carrier) : sliceLaplacian φ.metric t f q = 0 := by
  have hsub := subsingleton_euclideanSpace_of_eq_zero h0
  have key : ∀ A : TangentSpace (𝓡 φ.dim) q →ₗ[ℝ] TangentSpace (𝓡 φ.dim) q,
      LinearMap.trace ℝ _ A = 0 := fun A => by
    rw [show A = 0 from LinearMap.ext fun v =>
      @Subsingleton.elim (EuclideanSpace ℝ (Fin φ.dim)) hsub _ _, map_zero]
  simp only [sliceLaplacian, laplacian_eq, divergence_eq]
  exact key _

/-- In dimension `0` the trace `tr_g(∂_t g)` vanishes: it is the trace of a `0 × 0` matrix. -/
theorem traceTimeDerivMetric_eq_zero_of_dim_eq_zero (h0 : φ.dim = 0) (t : ℝ) (q : φ.Carrier) :
    traceTimeDerivMetric (𝓡 φ.dim) φ.metric t q = 0 := by
  have : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) := by
    rw [finrank_euclideanSpace_fin, h0]
    exact Fin.isEmpty'
  simp only [traceTimeDerivMetric, Matrix.trace, Fintype.sum_empty]

end RegularChart

/-- **In dimension `0`, `K(x;·)` is constant in time on each chart point.** For a
zero-dimensional regular chart `φ`, admissible times `c ≤ d < 𝔱(x)` and `τ ∈ [c, d]`,
`K(x; φ(q, τ)) = K(x; φ(q, c))`: the conjugate heat equation reduces to `∂_τ v = 0`. -/
theorem chartValue_regularPartHeatKernel_eq_of_dim_eq_zero (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (h0 : φ.dim = 0) (x : F.SpaceTime)
    {c d : ℝ} (hc : c ∈ φ.openTimes) (hd : d ∈ φ.openTimes) (hdx : d < x.time) (hcd : c ≤ d)
    {τ : ℝ} (hτ : τ ∈ Icc c d) (q : φ.Carrier) :
    φ.chartValue (F.regularPartHeatKernel x) τ q =
      φ.chartValue (F.regularPartHeatKernel x) c q := by
  -- an admissible time before `c`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openTimes_inter_Iio hI hIl φ x.time x.time.2) c ⟨hc, hcd.trans_lt hdx⟩
  have hc' : c - ε / 2 ∈ {s | s ∈ φ.openTimes ∧ s < x.time} := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show c - ε / 2 - c = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith)
  have hv := isConjugateHeatOn_regularPartHeatKernel hI hIl φ x hc'.1 hd hdx (by linarith)
  set v := φ.chartValue (F.regularPartHeatKernel x) with hvdef
  have hcont : ContinuousOn (fun r => v r q) (Icc c d) :=
    (hv.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨show c - ε / 2 ≤ r by linarith [hr.1], hr.2⟩, mem_univ q⟩))
  have hderiv : ∀ r ∈ Ico c d, HasDerivWithinAt (fun r => v r q) 0 (Ici r) r := by
    intro r hr
    have h := hv.equation r ⟨by linarith [hr.1], hr.2⟩ q
    rw [φ.sliceLaplacian_eq_zero_of_dim_eq_zero h0,
      φ.traceTimeDerivMetric_eq_zero_of_dim_eq_zero h0] at h
    simp only [neg_zero, mul_zero, zero_mul, sub_zero] at h
    exact h.hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hcont hderiv τ hτ

/-- **Continuity of `x ↦ K(x; y₀)` at a zero-dimensional regular point** `y₀ = φ(q₀, s₀)`, `x₀`
after `s₀`: `K(x; y₀) vol({q₀}) = ν_{x;s₀}(φ_{s₀}({q₀}))`. -/
theorem continuousAt_regularPartHeatKernel_left_of_dim_eq_zero (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (h0 : φ.dim = 0) {s₀ : ℝ}
    (hs₀ : s₀ ∈ φ.openTimes) (q₀ : φ.Carrier) {x₀ : F.SpaceTime} (hx₀ : s₀ < x₀.time) :
    ContinuousAt (fun x => F.regularPartHeatKernel x (φ.toSpaceTime (q₀, ⟨s₀, hs₀.1⟩))) x₀ := by
  set μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s₀) with hμdef
  have := borelSpace_borelOf φ.Carrier
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (φ.metric s₀)
  have : IsLocallyFiniteMeasure μ :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (φ.metric s₀)
  have hopen : IsOpen ({q₀} : Set φ.Carrier) := isOpen_singleton_of_eq_zero h0 q₀
  have hpos : 0 < μ {q₀} := hopen.measure_pos μ (singleton_nonempty q₀)
  have hfin : μ {q₀} < ⊤ := isCompact_singleton.measure_lt_top
  set V := (μ {q₀}).toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hm := continuousAt_lintegral_chartValue_regularPartHeatKernel hI hIl φ hs₀
    (measurableSet_singleton q₀) hx₀
  have heq : ∀ᶠ x in 𝓝 x₀, (∫⁻ q in {q₀},
      ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) s₀ q) ∂μ).toReal / V =
      F.regularPartHeatKernel x (φ.toSpaceTime (q₀, ⟨s₀, hs₀.1⟩)) := by
    filter_upwards [(F.continuous_time.tendsto x₀).eventually (Ioi_mem_nhds hx₀)] with x hx
    rw [lintegral_singleton, ENNReal.toReal_mul, ← hV, mul_div_assoc, div_self hVpos.ne',
      mul_one, φ.chartValue_of_mem _ hs₀.1,
      ENNReal.toReal_ofReal (regularPartHeatKernel_nonneg hI hIl
        (φ.isRegularPoint (q₀, ⟨s₀, hs₀.1⟩) hs₀.2) hx)]
  exact (hm.div_const V).congr heq

/-- **Joint continuity of the heat kernel at zero-dimensional regular points** (journal
Theorem 9.12(f)): at `(x₀, y₀)` with `y₀ ∈ R` of local dimension `0` and `𝔱(y₀) < 𝔱(x₀)`. -/
theorem continuousAt_regularPartHeatKernel_of_dim_eq_zero (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {x₀ y₀ : F.SpaceTime} (hy₀ : F.HasLocalDimension y₀ 0)
    (hyx : (y₀.time : ℝ) < x₀.time) :
    ContinuousAt (fun z : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel z.1 z.2)
      (x₀, y₀) := by
  obtain ⟨φ, h0, hφ, ⟨q₀, s₀⟩, rfl⟩ := hy₀
  have hs₀O : (s₀ : ℝ) ∈ φ.openTimes := ⟨s₀.2, hφ⟩
  have hs₀x : (s₀ : ℝ) < x₀.time := hyx
  -- an admissible window `[c, d]` around `s₀` before `𝔱(x₀)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openTimes_inter_Iio hI hIl φ x₀.time x₀.time.2) s₀ ⟨hs₀O, hs₀x⟩
  have hmem : ∀ z : ℝ, |z - s₀| < ε → z ∈ φ.openTimes ∧ z < x₀.time := fun z hz =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
  set c := (s₀ : ℝ) - ε / 2 with hcdef
  set d := (s₀ : ℝ) + ε / 2 with hddef
  have hc := hmem c (by
    rw [hcdef, show (s₀ : ℝ) - ε / 2 - s₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have hd := hmem d (by
    rw [hddef, show (s₀ : ℝ) + ε / 2 - s₀ = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith)
  have hcd : c ≤ d := by linarith
  have hs₀cd : (s₀ : ℝ) ∈ Icc c d := ⟨by linarith, by linarith⟩
  -- near `y₀`, points are `φ(q₀, τ)` with `τ ∈ (c, d)`
  have : Nonempty (φ.Carrier × φ.times) := ⟨(q₀, s₀)⟩
  have hφe := φ.isOpenEmbedding_toSpaceTime
  set e := hφe.toOpenPartialHomeomorph φ.toSpaceTime with hedef
  have hy₀e : φ.toSpaceTime (q₀, s₀) ∈ e.target := by
    rw [hedef, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨_, rfl⟩
  have he0 : e.symm (φ.toSpaceTime (q₀, s₀)) = (q₀, s₀) :=
    hφe.toOpenPartialHomeomorph_left_inv _
  have hsymm : ContinuousAt e.symm (φ.toSpaceTime (q₀, s₀)) := e.continuousAt_symm hy₀e
  have hU : ({q₀} : Set φ.Carrier) ×ˢ (((↑) : φ.times → ℝ) ⁻¹' Ioo c d) ∈ 𝓝 (q₀, s₀) :=
    prod_mem_nhds ((isOpen_singleton_of_eq_zero h0 q₀).mem_nhds rfl)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)))
  have hU' : ({q₀} : Set φ.Carrier) ×ˢ (((↑) : φ.times → ℝ) ⁻¹' Ioo c d) ∈
      𝓝 (e.symm (φ.toSpaceTime (q₀, s₀))) := by
    rw [he0]
    exact hU
  have hev : ∀ᶠ y in 𝓝 (φ.toSpaceTime (q₀, s₀)),
      y ∈ e.target ∧ (e.symm y).1 = q₀ ∧ ((e.symm y).2 : ℝ) ∈ Ioo c d := by
    filter_upwards [e.open_target.mem_nhds hy₀e, hsymm.preimage_mem_nhds hU'] with y hy hyU
    exact ⟨hy, hyU.1, hyU.2⟩
  -- `K(x; y) = K(x; y₀)` near `(x₀, y₀)`
  have hval : ∀ᶠ z : F.SpaceTime × F.SpaceTime in 𝓝 (x₀, φ.toSpaceTime (q₀, s₀)),
      F.regularPartHeatKernel z.1 (φ.toSpaceTime (q₀, s₀)) =
        F.regularPartHeatKernel z.1 z.2 := by
    have hx : ∀ᶠ z : F.SpaceTime × F.SpaceTime in 𝓝 (x₀, φ.toSpaceTime (q₀, s₀)),
        d < (z.1.time : ℝ) :=
      ((F.continuous_time.comp continuous_fst).tendsto (x₀, φ.toSpaceTime (q₀, s₀))).eventually
        (Ioi_mem_nhds hd.2)
    filter_upwards [hx, (continuous_snd.tendsto _).eventually hev] with z hzx hz
    obtain ⟨hzt, hz1, hz2⟩ := hz
    have hzr : z.2 ∈ range φ.toSpaceTime := by
      rw [hedef, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hzt
      exact hzt
    have hzz : φ.toSpaceTime (e.symm z.2) = z.2 := hφe.toOpenPartialHomeomorph_right_inv _ hzr
    have hτ : ((e.symm z.2).2 : ℝ) ∈ Icc c d := Ioo_subset_Icc_self hz2
    have key := chartValue_regularPartHeatKernel_eq_of_dim_eq_zero hI hIl φ h0 z.1 hc.1 hd.1
      hzx hcd hτ q₀
    have key₀ := chartValue_regularPartHeatKernel_eq_of_dim_eq_zero hI hIl φ h0 z.1 hc.1 hd.1
      hzx hcd hs₀cd q₀
    have hpair : e.symm z.2 = (q₀, (e.symm z.2).2) := Prod.ext hz1 rfl
    calc F.regularPartHeatKernel z.1 (φ.toSpaceTime (q₀, s₀))
        = φ.chartValue (F.regularPartHeatKernel z.1) s₀ q₀ := (φ.chartValue_of_mem _ s₀.2 q₀).symm
      _ = φ.chartValue (F.regularPartHeatKernel z.1) c q₀ := key₀
      _ = φ.chartValue (F.regularPartHeatKernel z.1) ((e.symm z.2).2) q₀ := key.symm
      _ = F.regularPartHeatKernel z.1 (φ.toSpaceTime (q₀, (e.symm z.2).2)) :=
          φ.chartValue_of_mem _ (e.symm z.2).2.2 q₀
      _ = F.regularPartHeatKernel z.1 z.2 := by rw [← hpair, hzz]
  have hleft := continuousAt_regularPartHeatKernel_left_of_dim_eq_zero hI hIl φ h0 hs₀O q₀ hs₀x
  exact (hleft.comp (f := Prod.fst) (x := (x₀, φ.toSpaceTime (q₀, s₀))) continuousAt_fst).congr
    hval

/-- **`C^∞_loc` continuity on zero-dimensional charts.** For a zero-dimensional regular chart,
an admissible window `[c, d]` (`c < d`) before `𝔱(x₀)`, a chart point `q` and every order `k`, the
time derivatives `∂_τ^k K(x; φ(q, ·))` within `[c, d]` converge uniformly on `[c, d]` as
`x → x₀`; for `k ≥ 1` they vanish. -/
theorem tendstoUniformlyOn_iteratedDerivWithin_of_dim_eq_zero (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (h0 : φ.dim = 0) {c d : ℝ}
    (hc : c ∈ φ.openTimes) (hd : d ∈ φ.openTimes) (hcd : c ≤ d) (q : φ.Carrier)
    {x₀ : F.SpaceTime} (hx₀ : d < x₀.time) (k : ℕ) :
    TendstoUniformlyOn
      (fun x τ => iteratedDerivWithin k (fun σ => φ.chartValue (F.regularPartHeatKernel x) σ q)
        (Icc c d) τ)
      (fun τ => iteratedDerivWithin k (fun σ => φ.chartValue (F.regularPartHeatKernel x₀) σ q)
        (Icc c d) τ) (𝓝 x₀) (Icc c d) := by
  -- on `[c, d]` the time slices are constant, equal to their value at `c`
  have hconst : ∀ x : F.SpaceTime, d < x.time → EqOn
      (iteratedDerivWithin k (fun σ => φ.chartValue (F.regularPartHeatKernel x) σ q) (Icc c d))
      (iteratedDerivWithin k (fun _ => φ.chartValue (F.regularPartHeatKernel x) c q) (Icc c d))
      (Icc c d) := fun x hx =>
    iteratedDerivWithin_congr fun σ hσ =>
      chartValue_regularPartHeatKernel_eq_of_dim_eq_zero hI hIl φ h0 x hc hd hx hcd hσ q
  have hpt : Tendsto (fun x => φ.chartValue (F.regularPartHeatKernel x) c q) (𝓝 x₀)
      (𝓝 (φ.chartValue (F.regularPartHeatKernel x₀) c q)) := by
    simp only [φ.chartValue_of_mem _ hc.1]
    exact continuousAt_regularPartHeatKernel_left_of_dim_eq_zero hI hIl φ h0 hc q
      (hcd.trans_lt hx₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ x in 𝓝 x₀, d < (x.time : ℝ) :=
    (F.continuous_time.tendsto x₀).eventually (Ioi_mem_nhds hx₀)
  filter_upwards [hev, Metric.tendsto_nhds.1 hpt ε hε] with x hx hxε τ hτ
  rw [hconst x hx hτ, hconst x₀ hx₀ hτ, iteratedDerivWithin_const, iteratedDerivWithin_const]
  split_ifs
  · rw [dist_comm]
    exact hxε
  · simpa only [dist_self] using hε

end Bamler.MetricFlow

end
