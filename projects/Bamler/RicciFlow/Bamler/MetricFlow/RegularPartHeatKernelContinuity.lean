/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelBounds
import RicciFlow.Bamler.MetricFlow.KernelTopology
import RicciFlow.Analysis.Calculus.MixedJetFilterConvergence

/-!
# Continuity of the heat kernel on the regular part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 9.12(f): "for any sequence `x_i → x_∞` and `t < 𝔱(x_∞)` we have
`K(x_i;·) dg_t → K(x_∞;·) dg_t` in the `W_1`-sense. Since by standard local derivative estimates,
the functions `K(x_i;·)` are locally uniformly bounded in any `C^m`-norm on `R`, this implies that
`K(x_i;·) → K(x_∞;·)` in `C^∞_loc` and that `K` is continuous."

## Route

The paper's compactness argument is replaced by a direct one, valid for filters (the natural
topology need not be first countable):
1. `continuousAt_lintegral_chartValue_regularPartHeatKernel`: for a Borel set `A ⊆ M'` and an
   admissible time `τ`, `x ↦ ν_{x;τ}(φ_τ(A)) = ∫_A K(x; φ(·, τ)) dg'_τ` is continuous on
   `{𝔱(x) > τ}`: through an intermediate time `s'`, it is the integral of the continuous bounded
   function `z ↦ ν_{z;τ}(φ_τ(A))` (Gaussian regularization, `continuous_kernel_real`) against
   `ν_{x;s'}`, which depends continuously on `x` (`continuous_pastKernelProbability`).
2. `exists_uniform_lipschitz_reflectedKernelChart`: the uniform jet bounds give one Lipschitz
   constant on a chart cylinder for all `x` after the window.
3. `tendsto_reflectedKernelChart`: averaging over small coordinate balls, 1 and 2 give pointwise
   convergence `K(x;·) → K(x₀;·)` on the cylinder as `x → x₀`.
4. `tendstoUniformlyOn_mixedJet_reflectedKernelChart`: **`C^∞_loc` continuity of `x ↦ K(x;·)`**:
   every mixed jet `D_y^m ∂_t^k` converges uniformly on chart cylinders
   (`tendstoUniformlyOn_mixedJet_of_tendsto`).
5. `continuousAt_regularPartHeatKernel`: **joint continuity of `K`** at every `(x, y)` with
   `y ∈ R` of positive local dimension and `𝔱(y) < 𝔱(x)`.

All results are for a metric flow over a left-open interval (`hI`, `hIl`) and charts of positive
dimension; zero-dimensional regular points are not treated here (module
`RegularPartHeatKernelDef`).
-/

open Set Filter MeasureTheory ProbabilityTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **Continuity of `x ↦ ν_{x;τ}(φ_τ(A))`.** For a regular chart `φ`, an admissible time `τ`, a
Borel set `A ⊆ M'` and `x₀` with `τ < 𝔱(x₀)`, the map `x ↦ ∫_A K(x; φ(·, τ)) dg'_τ` (which is
`ν_{x;τ}(φ_τ(A))` for `𝔱(x) > τ`) is continuous at `x₀` in the natural topology. -/
theorem continuousAt_lintegral_chartValue_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) {τ : ℝ} (hτ : τ ∈ φ.openTimes)
    {A : Set φ.Carrier} (hA : MeasurableSet A) {x₀ : F.SpaceTime} (hx₀ : τ < x₀.time) :
    ContinuousAt (fun x : F.SpaceTime => (∫⁻ q in A,
      ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) τ q)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).toReal) x₀ := by
  have hτI : τ ∈ I := φ.times_subset hτ.1
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl hτI
  set s' : ℝ := (τ + x₀.time) / 2 with hs'
  have hs'I : s' ∈ I := hI.out hτI x₀.time.2 ⟨by linarith, by linarith⟩
  set S' : I := ⟨s', hs'I⟩ with hS'
  set T : I := ⟨τ, hτI⟩ with hT
  have hTS : T < S' := show τ < s' by linarith
  set E : Set (F.Slice T) := φ.slice ⟨τ, hτ.1⟩ '' A with hEdef
  have hE : MeasurableSet E :=
    (φ.measurableEmbedding_slice_of_leftAccumulation ⟨τ, hτ.1⟩ hacc).measurableSet_image' hA
  set gfun : F.Slice S' → ℝ := fun z => (F.kernel T S' hTS.le z).real E with hgfun
  have hgc : Continuous gfun := F.continuous_kernel_real T S' hTS hE
  have hgb : ∀ z, ‖gfun z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  set gb := BoundedContinuousFunction.ofNormedAddCommGroup gfun hgc 1 hgb with hgbdef
  have hH := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gb).comp
    (F.continuous_pastKernelProbability S')
  have hU : IsOpen {x : F.SpaceTime | S' < x.time} := isOpen_Ioi.preimage F.continuous_time
  have hx₀U : x₀ ∈ {x : F.SpaceTime | S' < x.time} := show s' < (x₀.time : ℝ) by linarith
  have heq : ∀ x : F.SpaceTime, ∀ hx : S' < x.time,
      (∫⁻ q in A, ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) τ q)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).toReal =
      ∫ z, gb z ∂(F.kernelProbability S' x.time hx.le x.point : Measure (F.Slice S')) := by
    intro x hx
    have hτx : τ < x.time := hTS.trans hx
    have hval : ∀ q, φ.chartValue (F.regularPartHeatKernel x) τ q =
        F.regularPartHeatKernel x (φ.toSpaceTime (q, ⟨τ, hτ.1⟩)) :=
      fun q => φ.chartValue_of_mem _ hτ.1 q
    simp only [hval]
    rw [← withDensity_apply _ hA,
      ← comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hτ hτx,
      (φ.measurableEmbedding_slice_of_leftAccumulation ⟨τ, hτ.1⟩ hacc).comap_apply]
    have h1 : F.kernel T x.time hτx.le x.point E =
        ∫⁻ z, F.kernel T S' hTS.le z E ∂(F.kernel S' x.time hx.le x.point) := by
      rw [← Kernel.comp_apply' _ _ _ hE, F.kernel_comp]
    change (F.kernel T x.time hτx.le x.point E).toReal = _
    rw [h1, ← integral_toReal ((Kernel.measurable_coe _ hE).aemeasurable)
      (ae_of_all _ fun z => measure_lt_top _ _)]
    rfl
  have hcont : ContinuousOn (fun x : F.SpaceTime => (∫⁻ q in A,
      ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) τ q)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).toReal)
      {x : F.SpaceTime | S' < x.time} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : {x : F.SpaceTime | S' < x.time}.domRestrict (fun x : F.SpaceTime => (∫⁻ q in A,
        ENNReal.ofReal (φ.chartValue (F.regularPartHeatKernel x) τ q)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).toReal) =
        fun x : {x : F.SpaceTime // S' < x.time} => ∫ z, gb z
          ∂(F.kernelProbability S' x.val.time x.property.le x.val.point :
            Measure (F.Slice S')) := by
      funext x
      exact heq x.val x.property
    rw [hfun]
    exact hH
  exact hcont.continuousAt (hU.mem_nhds hx₀U)

/-- The data of a chart cylinder for the continuity results: a regular chart `φ` of positive
dimension, a closed coordinate ball `B̄(x₀', R)`, `0 < R ≤ 1`, in the Euclidean chart target at
`p₀`, and admissible times `τ₀ < τ₁ < τ₂` (`τ₀, τ₂ ∈ openTimes φ`). -/
structure ChartCylinder (F : MetricFlow.{u} I) where
  /-- The regular chart. -/
  chart : F.RegularChart
  /-- The chart has positive dimension. -/
  dim_pos : 0 < chart.dim
  /-- The center of the Euclidean chart of `M'`. -/
  center : chart.Carrier
  /-- The center of the coordinate ball. -/
  ballCenter : chart.Coord
  /-- The outer radius. -/
  radius : ℝ
  /-- The outer radius is positive. -/
  radius_pos : 0 < radius
  /-- The outer radius is at most `1`. -/
  radius_le_one : radius ≤ 1
  /-- The closed outer coordinate ball lies in the Euclidean chart target. -/
  closedBall_subset : closedBall ballCenter radius ⊆
    (toEuclidean (E := EuclideanSpace ℝ (Fin chart.dim))).symm ⁻¹'
      (extChartAt (𝓡 chart.dim) center).target
  /-- The initial time of the window. -/
  τ₀ : ℝ
  /-- The time up to which the estimates hold. -/
  τ₁ : ℝ
  /-- The terminal time of the window. -/
  τ₂ : ℝ
  /-- The initial time is admissible. -/
  mem₀ : τ₀ ∈ chart.openTimes
  /-- The terminal time is admissible. -/
  mem₂ : τ₂ ∈ chart.openTimes
  /-- `τ₀ < τ₁`. -/
  lt₀₁ : τ₀ < τ₁
  /-- `τ₁ < τ₂`. -/
  lt₁₂ : τ₁ < τ₂

namespace ChartCylinder

variable (C : F.ChartCylinder)

/-- The reflected chart representation of `K(x;·)` on the cylinder. -/
abbrev rep (x : F.SpaceTime) : ℝ → C.chart.Coord → ℝ :=
  C.chart.reflectedKernelChart C.center x

/-- The open Euclidean chart target in `Coord` coordinates. -/
abbrev target : Set C.chart.Coord :=
  (toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).symm ⁻¹'
    (extChartAt (𝓡 C.chart.dim) C.center).target

/-- The Euclidean chart target is open. -/
theorem isOpen_target : IsOpen C.target :=
  (isOpen_extChartAt_target C.center).preimage
    (toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).symm.continuous

/-- Smoothness of the reflected chart representation on the inner cylinder, for `𝔱(x) > τ₂`. -/
theorem contDiffOn_rep (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {x : F.SpaceTime} (hx : C.τ₂ < x.time) :
    ContDiffOn ℝ ∞ (Function.uncurry (C.rep x)) (Icc (-C.τ₁) (-C.τ₀) ×ˢ C.target) := by
  by_cases hb : ∃ b ∈ C.chart.times, C.τ₂ < b
  · obtain ⟨b, -, h2b⟩ := hb
    obtain ⟨a, -, ha0⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl C.chart C.mem₀
    have h := (reflectedKernelChart_estimateData hI hIl C.chart C.center C.ballCenter
      C.closedBall_subset ha0 h2b C.mem₀ C.mem₂ (C.lt₀₁.trans C.lt₁₂) x hx).1
    exact h.mono (prod_mono (Icc_subset_Icc (by linarith [C.lt₁₂]) le_rfl) subset_rfl)
  · exact absurd hx (not_lt_time_of_forall_le hI C.chart C.mem₂ hb x)

/-- **Uniform mixed-jet bounds on the cylinder** for all `x` with `𝔱(x) > τ₂`, at any radius
`r < R`. -/
theorem exists_mixedJet_bound (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) (k m : ℕ) :
    ∃ B : ℝ≥0, ∀ x : F.SpaceTime, C.τ₂ < x.time → ∀ t ∈ Icc (-C.τ₁) (-C.τ₀),
      ∀ y ∈ closedBall C.ballCenter r, ‖mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep x) t y‖ ≤ B :=
  exists_uniform_jet_bound_regularPartHeatKernel hI hIl C.chart C.dim_pos C.center C.ballCenter
    C.radius_pos C.radius_le_one hr C.closedBall_subset C.mem₀ C.mem₂ C.lt₀₁ C.lt₁₂ k m

/-- **One Lipschitz constant on the cylinder** for the reflected chart representations of all
`K(x;·)` with `𝔱(x) > τ₂`, at any radius `r < R`. -/
theorem exists_lipschitz (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) :
    ∃ L : ℝ≥0, ∀ x : F.SpaceTime, C.τ₂ < x.time →
      LipschitzOnWith L (Function.uncurry (C.rep x))
        (Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r) := by
  obtain ⟨T, hT⟩ := C.exists_mixedJet_bound hI hIl hr 1 0
  obtain ⟨X, hX⟩ := C.exists_mixedJet_bound hI hIl hr 0 1
  refine ⟨1 * (T + X), fun x hx => ?_⟩
  have hball : closedBall C.ballCenter r ⊆ C.target :=
    (closedBall_subset_closedBall hr.le).trans C.closedBall_subset
  have hL := lipschitzOnWith_mixedJet (by linarith [C.lt₀₁]) C.isOpen_target
    (convex_closedBall C.ballCenter r) hball (C.contDiffOn_rep hI hIl hx) 0 0
    (hT x hx) (hX x hx)
  have hfun : Function.uncurry (C.rep x) =
      (continuousMultilinearCurryFin0 ℝ C.chart.Coord ℝ) ∘
        fun p : ℝ × C.chart.Coord => mixedJet (-C.τ₁) (-C.τ₀) 0 0 (C.rep x) p.1 p.2 := by
    funext p
    simp only [Function.comp_apply, mixedJet_zero_zero, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hfun]
  exact (continuousMultilinearCurryFin0 ℝ C.chart.Coord ℝ).lipschitzWith.comp_lipschitzOnWith hL

/-- Points `x` near `x₀` lie after `τ₂` when `x₀` does. -/
theorem eventually_lt_time {x₀ : F.SpaceTime} (hx₀ : C.τ₂ < x₀.time) :
    ∀ᶠ x in 𝓝 x₀, C.τ₂ < (x.time : ℝ) :=
  (F.continuous_time.tendsto x₀).eventually (Ioi_mem_nhds hx₀)

/-- **Pointwise convergence on the cylinder** (step 3). For `x₀` after `τ₂`, every point `(t, y)`
of the cylinder with `y` in the open ball of radius `r < R` has `K(x;·) → K(x₀;·)` at `(t, y)` as
`x → x₀`. Proof: average over the coordinate ball `B(y, δ)`; the averages
`ν_{x;-t}(φ(B(y, δ)))` converge (step 1) and differ from the values by at most `L δ` (step 2). -/
theorem tendsto_rep (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) {x₀ : F.SpaceTime} (hx₀ : C.τ₂ < x₀.time) {t : ℝ}
    (ht : t ∈ Icc (-C.τ₁) (-C.τ₀)) {y : C.chart.Coord} (hy : y ∈ ball C.ballCenter r) :
    Tendsto (fun x => C.rep x t y) (𝓝 x₀) (𝓝 (C.rep x₀ t y)) := by
  obtain ⟨L, hL⟩ := C.exists_lipschitz hI hIl hr
  have := borelSpace_borelOf C.chart.Carrier
  set τ := -t with hτdef
  have hτO : τ ∈ C.chart.openTimes := C.chart.ordConnected_openTimes.out C.mem₀ C.mem₂
    ⟨by linarith [ht.2], by linarith [ht.1, C.lt₁₂]⟩
  have hτ2 : τ < C.τ₂ := by linarith [ht.1, C.lt₁₂]
  set c := extChartAt (𝓡 C.chart.dim) C.center with hcdef
  set Te := toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim)) with hTedef
  have hd : dist y C.ballCenter < r := hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min ((r - dist y C.ballCenter) / 2) (ε / (4 * (L + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ (r - dist y C.ballCenter) / 2 := min_le_left _ _
  have hδr : closedBall y δ ⊆ closedBall C.ballCenter r := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z y C.ballCenter]
  have hδR : closedBall y δ ⊆ C.target :=
    hδr.trans ((closedBall_subset_closedBall hr.le).trans C.closedBall_subset)
  set A : Set C.chart.Carrier := c.source ∩ (fun q => Te (c q)) ⁻¹' ball y δ with hAdef
  have hAo : IsOpen A :=
    (Te.continuous.comp_continuousOn (continuousOn_extChartAt C.center)).isOpen_inter_preimage
      (isOpen_extChartAt_source C.center) isOpen_ball
  have hyT : Te.symm y ∈ c.target := hδR (mem_closedBall_self hδ.le)
  have hq₁A : c.symm (Te.symm y) ∈ A := by
    refine ⟨c.map_target hyT, ?_⟩
    change Te (c (c.symm (Te.symm y))) ∈ ball y δ
    rw [c.right_inv hyT, ContinuousLinearEquiv.apply_symm_apply]
    exact mem_ball_self hδ
  have hrep : ∀ x q, q ∈ c.source →
      C.rep x t (Te (c q)) = C.chart.chartValue (F.regularPartHeatKernel x) τ q := by
    intro x q hq
    rw [ChartCylinder.rep, C.chart.reflectedKernelChart_apply,
      ContinuousLinearEquiv.symm_apply_apply, c.left_inv hq]
  have hclose : ∀ x : F.SpaceTime, C.τ₂ < x.time → ∀ q ∈ A,
      ‖C.chart.chartValue (F.regularPartHeatKernel x) τ q - C.rep x t y‖ ≤ L * δ := by
    intro x hx q hq
    rw [← hrep x q hq.1, ← dist_eq_norm]
    have hqb : Te (c q) ∈ ball y δ := hq.2
    have h := (hL x hx).dist_le_mul (t, Te (c q)) ⟨ht, hδr (ball_subset_closedBall hqb)⟩ (t, y)
      ⟨ht, hδr (mem_closedBall_self hδ.le)⟩
    simp only [Prod.dist_eq, dist_self, Function.uncurry_apply_pair] at h
    rw [max_eq_right dist_nonneg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_of_lt hqb) L.coe_nonneg)
  -- the volume of `A`
  set μ := riemannianVolumeMeasure (𝓡 C.chart.dim) C.chart.Carrier (C.chart.metric τ) with hμdef
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (C.chart.metric τ)
  have : IsLocallyFiniteMeasure μ :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (C.chart.metric τ)
  have hμpos : 0 < μ A := hAo.measure_pos μ ⟨_, hq₁A⟩
  have hKc : IsCompact (c.symm '' (Te.symm '' closedBall y δ)) :=
    ((isCompact_closedBall y δ).image Te.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm C.center).mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact hδR hz))
  have hAK : A ⊆ c.symm '' (Te.symm '' closedBall y δ) := by
    intro q hq
    refine ⟨c q, ⟨Te (c q), ball_subset_closedBall hq.2, ?_⟩, c.left_inv hq.1⟩
    exact ContinuousLinearEquiv.symm_apply_apply Te (c q)
  have hμfin : μ A < ⊤ := (measure_mono hAK).trans_lt hKc.measure_lt_top
  set V := μ.real A with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hμpos.ne' hμfin.ne
  -- the averaged quantity
  set m : F.SpaceTime → ℝ := fun x => (∫⁻ q in A,
    ENNReal.ofReal (C.chart.chartValue (F.regularPartHeatKernel x) τ q) ∂μ).toReal with hmdef
  have hm : ContinuousAt m x₀ := continuousAt_lintegral_chartValue_regularPartHeatKernel hI hIl
    C.chart hτO hAo.measurableSet (hτ2.trans hx₀)
  have hmx : ∀ x : F.SpaceTime, C.τ₂ < x.time → |m x - C.rep x t y * V| ≤ L * δ * V := by
    intro x hx
    have hτx : τ < x.time := hτ2.trans hx
    set f := C.chart.chartValue (F.regularPartHeatKernel x) τ with hfdef
    have hf0 : ∀ q, 0 ≤ f q := fun q => by
      rw [hfdef, C.chart.chartValue_of_mem _ hτO.1]
      exact regularPartHeatKernel_nonneg hI hIl (C.chart.isRegularPoint _ hτO.2) hτx
    have hfk : f = C.chart.kernelDensity x τ :=
      funext fun q => chartValue_regularPartHeatKernel hI hIl C.chart x hτO hτx q
    have hfc : Continuous f := hfk ▸ C.chart.continuous_kernelDensity x
      (C.chart.mem_kernelTimes_of_mem_nhdsWithin hI hτO.2 (C.chart.times_subset hτO.1) x.time.2 hτx)
    have hint : IntegrableOn f A μ :=
      Measure.integrableOn_of_bounded hμfin.ne hfc.aestronglyMeasurable
        (M := ‖C.rep x t y‖ + L * δ) ((ae_restrict_iff' hAo.measurableSet).2
          (ae_of_all _ fun q hq => by
            have h1 := hclose x hx q hq
            calc ‖f q‖ = ‖(f q - C.rep x t y) + C.rep x t y‖ := by rw [sub_add_cancel]
              _ ≤ ‖f q - C.rep x t y‖ + ‖C.rep x t y‖ := norm_add_le _ _
              _ ≤ ‖C.rep x t y‖ + L * δ := by linarith))
    have hmeq : m x = ∫ q in A, f q ∂μ :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfc.aestronglyMeasurable).symm
    have hconst : C.rep x t y * V = ∫ q in A, C.rep x t y ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hmeq, hconst, ← integral_sub hint (integrableOn_const hμfin.ne), ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const hμfin (fun q hq => hclose x hx q hq)
  have hev2 : ∀ᶠ x in 𝓝 x₀, dist (m x) (m x₀) < ε * V / 2 :=
    Metric.tendsto_nhds.1 hm _ (by positivity)
  filter_upwards [C.eventually_lt_time hx₀, hev2] with x hx hmx'
  have h1 := hmx x hx
  have h2 := hmx x₀ hx₀
  rw [Real.dist_eq] at hmx' ⊢
  have hLδ : (L : ℝ) * δ ≤ ε / 4 := by
    have h3 : δ ≤ ε / (4 * (L + 1)) := min_le_right _ _
    have h4 : (L : ℝ) * δ ≤ (L + 1) * δ := by nlinarith [hδ.le]
    have h5 : ((L : ℝ) + 1) * δ ≤ (L + 1) * (ε / (4 * (L + 1))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : ((L : ℝ) + 1) * (ε / (4 * (L + 1))) = ε / 4 := by field_simp
    linarith
  have key : |C.rep x t y - C.rep x₀ t y| * V < ε * V := by
    rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV]
    have : (C.rep x t y - C.rep x₀ t y) * V =
        -(m x - C.rep x t y * V) + (m x - m x₀) + (m x₀ - C.rep x₀ t y * V) := by ring
    rw [this]
    calc |-(m x - C.rep x t y * V) + (m x - m x₀) + (m x₀ - C.rep x₀ t y * V)|
        ≤ |m x - C.rep x t y * V| + |m x - m x₀| + |m x₀ - C.rep x₀ t y * V| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
      _ < L * δ * V + ε * V / 2 + L * δ * V := by linarith
      _ ≤ ε * V := by nlinarith
  exact lt_of_mul_lt_mul_right key hV.le

/-- **`C^∞_loc` continuity of `x ↦ K(x;·)`** (step 4, journal Theorem 9.12(f)). For `x₀` after
`τ₂` and any radius `r < R`, every mixed jet `D_y^m ∂_t^k` of the reflected chart representation
of `K(x;·)` converges uniformly on the cylinder `[-τ₁, -τ₀] × B̄(x₀', r)` to that of `K(x₀;·)` as
`x → x₀` in the natural topology. -/
theorem tendstoUniformlyOn_mixedJet (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {r : ℝ} (hr : r < C.radius) {x₀ : F.SpaceTime} (hx₀ : C.τ₂ < x₀.time) (k m : ℕ) :
    TendstoUniformlyOn
      (fun x (p : ℝ × C.chart.Coord) => mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep x) p.1 p.2)
      (fun p => mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep x₀) p.1 p.2) (𝓝 x₀)
      (Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r) := by
  set r₁ := (r + C.radius) / 2 with hr₁
  set r₂ := (r₁ + C.radius) / 2 with hr₂
  have hrr₁ : r < r₁ := by rw [hr₁]; linarith
  have hr₁R : r₁ < C.radius := by rw [hr₁]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₂]; linarith
  have hr₂R : r₂ < C.radius := by rw [hr₂]; linarith
  refine tendstoUniformlyOn_mixedJet_of_tendsto (by linarith [C.lt₀₁]) C.isOpen_target hrr₁
    ((closedBall_subset_closedBall hr₁R.le).trans C.closedBall_subset)
    ((C.eventually_lt_time hx₀).mono fun x hx => C.contDiffOn_rep hI hIl hx)
    (C.contDiffOn_rep hI hIl hx₀) (fun k m => ?_) (fun t ht y hy => ?_) k m
  · obtain ⟨B, hB⟩ := C.exists_mixedJet_bound hI hIl hr₁R k m
    exact ⟨B, (C.eventually_lt_time hx₀).mono fun x hx => hB x hx, hB x₀ hx₀⟩
  · exact C.tendsto_rep hI hIl hr₂R hx₀ ht (closedBall_subset_ball hr₁₂ hy)

end ChartCylinder

/-- **Joint continuity of the heat kernel** (step 5, journal Theorem 9.12(f): "`K` is
continuous") at every `(x₀, y₀)` with `y₀ ∈ R` of positive local dimension (`y₀` has a regular
chart of dimension `n > 0`; all regular charts at `y₀` have the same dimension,
`RegularChart.dim_eq_of_toSpaceTime_eq`) and `𝔱(y₀) < 𝔱(x₀)`, for the natural topology on
`𝒳 × 𝒳`. -/
theorem continuousAt_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {x₀ y₀ : F.SpaceTime} {n : ℕ} (hn : 0 < n)
    (hy₀ : F.HasLocalDimension y₀ n) (hyx : (y₀.time : ℝ) < x₀.time) :
    ContinuousAt (fun z : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel z.1 z.2)
      (x₀, y₀) := by
  obtain ⟨φ, hφdim, hφ, ⟨q₀, s₀⟩, rfl⟩ := hy₀
  have hs₀O : (s₀ : ℝ) ∈ φ.openTimes := ⟨s₀.2, hφ⟩
  have hs₀x : (s₀ : ℝ) < x₀.time := hyx
  -- a time window around `s₀` before `𝔱(x₀)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openTimes_inter_Iio hI hIl φ x₀.time x₀.time.2) s₀ ⟨hs₀O, hs₀x⟩
  have hmem : ∀ z : ℝ, |z - s₀| < ε → z ∈ φ.openTimes ∧ z < x₀.time := fun z hz =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
  have h₀ := hmem ((s₀ : ℝ) - ε / 2) (by
    rw [show (s₀ : ℝ) - ε / 2 - s₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have h₂ := hmem ((s₀ : ℝ) + ε / 2) (by
    rw [show (s₀ : ℝ) + ε / 2 - s₀ = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith)
  -- a coordinate ball around the chart point
  set c := extChartAt (𝓡 φ.dim) q₀ with hcdef
  set Te := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim)) with hTedef
  have hW : IsOpen (Te.symm ⁻¹' c.target) :=
    (isOpen_extChartAt_target q₀).preimage Te.symm.continuous
  have hc0 : Te (c q₀) ∈ Te.symm ⁻¹' c.target := by
    change Te.symm (Te (c q₀)) ∈ c.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target q₀
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hW _ hc0
  set R := min (ρ / 2) 1 with hRdef
  have hR : 0 < R := lt_min (by linarith) one_pos
  have hRball : closedBall (Te (c q₀)) R ⊆ Te.symm ⁻¹' c.target :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))).trans hρball
  let C : F.ChartCylinder :=
    { chart := φ, dim_pos := hφdim ▸ hn, center := q₀, ballCenter := Te (c q₀), radius := R,
      radius_pos := hR, radius_le_one := min_le_right _ _, closedBall_subset := hRball,
      τ₀ := (s₀ : ℝ) - ε / 2, τ₁ := (s₀ : ℝ) + ε / 4, τ₂ := (s₀ : ℝ) + ε / 2,
      mem₀ := h₀.1, mem₂ := h₂.1, lt₀₁ := by linarith, lt₁₂ := by linarith }
  set r := R / 2 with hrdef
  have hr : r < C.radius := half_lt_self hR
  have hr0 : 0 < r := half_pos hR
  obtain ⟨L, hL⟩ := C.exists_lipschitz hI hIl hr
  -- the chart coordinates `Θ(y) = (-𝔱(y), c(φ⁻¹(y)))` near `y₀`
  have : Nonempty (φ.Carrier × φ.times) := ⟨(q₀, s₀)⟩
  have hφe := φ.isOpenEmbedding_toSpaceTime
  set e := hφe.toOpenPartialHomeomorph φ.toSpaceTime with hedef
  have hy₀e : φ.toSpaceTime (q₀, s₀) ∈ e.target := by
    rw [hedef, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨_, rfl⟩
  have he0 : e.symm (φ.toSpaceTime (q₀, s₀)) = (q₀, s₀) :=
    hφe.toOpenPartialHomeomorph_left_inv _
  set Θ : F.SpaceTime → ℝ × φ.Coord := fun y => (-((e.symm y).2 : ℝ), Te (c (e.symm y).1))
    with hΘdef
  have hsymm : ContinuousAt e.symm (φ.toSpaceTime (q₀, s₀)) := e.continuousAt_symm hy₀e
  have hΘ : ContinuousAt Θ (φ.toSpaceTime (q₀, s₀)) := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact (continuous_neg.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.comp
        hsymm
    · have h1 : ContinuousAt (fun p : φ.Carrier × φ.times => Te (c p.1))
          (e.symm (φ.toSpaceTime (q₀, s₀))) := by
        rw [he0]
        have hc : ContinuousAt (fun q => Te (c q)) q₀ :=
          Te.continuous.continuousAt.comp (continuousAt_extChartAt q₀)
        exact hc.comp (f := Prod.fst) (x := (q₀, s₀)) continuousAt_fst
      exact h1.comp hsymm
  have hΘ0 : Θ (φ.toSpaceTime (q₀, s₀)) = (-(s₀ : ℝ), Te (c q₀)) := by
    simp only [hΘdef, he0]
  -- `K(x; y)` is the reflected chart representation at `Θ(y)` near `y₀`
  have hev : ∀ᶠ y in 𝓝 (φ.toSpaceTime (q₀, s₀)),
      ∀ x, F.regularPartHeatKernel x y = C.rep x (Θ y).1 (Θ y).2 := by
    have h1 : e.target ∈ 𝓝 (φ.toSpaceTime (q₀, s₀)) := e.open_target.mem_nhds hy₀e
    have h2 : ∀ᶠ y in 𝓝 (φ.toSpaceTime (q₀, s₀)), (e.symm y).1 ∈ c.source := by
      have hq : (e.symm (φ.toSpaceTime (q₀, s₀))).1 ∈ c.source := by
        rw [he0]
        exact mem_extChartAt_source q₀
      exact (continuous_fst.continuousAt.comp hsymm).preimage_mem_nhds
        ((isOpen_extChartAt_source q₀).mem_nhds hq)
    filter_upwards [h1, h2] with y hy hys x
    have hyr : y ∈ range φ.toSpaceTime := by
      rw [hedef, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
      exact hy
    have hyy : φ.toSpaceTime (e.symm y) = y := hφe.toOpenPartialHomeomorph_right_inv _ hyr
    change F.regularPartHeatKernel x y = C.chart.reflectedKernelChart C.center x
      (-((e.symm y).2 : ℝ)) (Te (c (e.symm y).1))
    rw [C.chart.reflectedKernelChart_apply]
    change F.regularPartHeatKernel x y = φ.chartValue (F.regularPartHeatKernel x)
      (-(-((e.symm y).2 : ℝ))) (c.symm (Te.symm (Te (c (e.symm y).1))))
    rw [neg_neg, ContinuousLinearEquiv.symm_apply_apply, c.left_inv hys,
      φ.chartValue_of_mem _ (e.symm y).2.2]
    exact congrArg (F.regularPartHeatKernel x) hyy.symm
  -- equicontinuity and pointwise convergence at `Θ(y₀)`
  have hG : ContinuousAt (fun p : F.SpaceTime × (ℝ × φ.Coord) => C.rep p.1 p.2.1 p.2.2)
      (x₀, Θ (φ.toSpaceTime (q₀, s₀))) := by
    rw [hΘ0]
    refine continuousAt_uncurry_of_lipschitzOnWith
      (G := fun x (p : ℝ × φ.Coord) => C.rep x p.1 p.2)
      (S := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r) ?_
      ((C.eventually_lt_time h₂.2).mono fun x hx => hL x hx) ?_
    · refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (closedBall_mem_nhds _ hr0)
      · change -((s₀ : ℝ) + ε / 4) < -(s₀ : ℝ)
        linarith
      · change -(s₀ : ℝ) < -((s₀ : ℝ) - ε / 2)
        linarith
    · exact C.tendsto_rep hI hIl hr h₂.2
        ⟨by change -((s₀ : ℝ) + ε / 4) ≤ -(s₀ : ℝ); linarith,
          by change -(s₀ : ℝ) ≤ -((s₀ : ℝ) - ε / 2); linarith⟩
        (mem_ball_self hr0)
  have hf : ContinuousAt (fun z : F.SpaceTime × F.SpaceTime => (z.1, Θ z.2))
      (x₀, φ.toSpaceTime (q₀, s₀)) :=
    continuousAt_fst.prodMk
      (hΘ.comp (f := Prod.snd) (x := (x₀, φ.toSpaceTime (q₀, s₀))) continuousAt_snd)
  have hcomp : ContinuousAt
      (fun z : F.SpaceTime × F.SpaceTime => C.rep z.1 (Θ z.2).1 (Θ z.2).2)
      (x₀, φ.toSpaceTime (q₀, s₀)) :=
    ContinuousAt.comp_of_eq (g := fun p : F.SpaceTime × (ℝ × φ.Coord) => C.rep p.1 p.2.1 p.2.2)
      (f := fun z : F.SpaceTime × F.SpaceTime => (z.1, Θ z.2)) hG hf rfl
  refine hcomp.congr ?_
  filter_upwards [(continuous_snd.tendsto (x₀, φ.toSpaceTime (q₀, s₀))).eventually hev] with z hz
  exact (hz z.1).symm

end Bamler.MetricFlow

end
