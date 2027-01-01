/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelDef
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The heat kernel on the regular part as a heat flow in its first variable

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(`Thm_regular_part_XX_f`), last sentence: "for any `y ∈ R_s` the function `K(·; y)` is a heat
flow on `X_{>s}` and satisfies `□ K(·; y) = 0` on `R_{>s}`". Throughout, `𝒳` is a metric flow
over a left-open interval `I` (`hI`, `hIl`) and `K = regularPartHeatKernel` (module
`RegularPartHeatKernel`).

## Route

The paper integrates the Chapman–Kolmogorov identity over small balls `B(y, r)` and lets `r → 0`
for almost every `y`, then uses smoothness in `y`. Here the limit is taken at the point `y`
itself. For `y = φ(q, s)` (a regular chart `φ`, `s ∈ openTimes φ`) and open sets `A_n ∋ q`
shrinking to `q`, the averages `ν_{z;s}(φ_s(A_n)) / |A_n| = ⨍_{A_n} K(z; φ_s ·) dg'_s` are
measurable in `z` (kernel measurability), converge to `K(z; y)` (continuity of `K(z; ·)`) and are
bounded uniformly in `z` with `𝔱(z) ≥ r > s`
(`RegularChart.exists_nhds_bound_regularPartHeatKernel`, from IC-30's uniform chart bound in
positive dimension and from `ν_{z;s} ≤ 1` in dimension `0`).
Chapman–Kolmogorov and dominated convergence then give the reproduction law
`K(x; y) = ∫ K(z; y) dν_{x;r}(z)` for `s < r ≤ 𝔱(x)`, and measurability of `K(·; y)` on `𝒳_r`
(`RegularChart.measurable_integral_regularPartHeatKernel_left`). No Lebesgue differentiation
and no Fubini theorem are used.

## Main results

- `exists_bound_regularPartHeatKernel_left`: **`K(·; y) ≤ C(y, τ)` on `𝒳_{≥τ}`** for `τ > 𝔱(y)`
  (journal proof, l.5121–5122).
- `integral_regularPartHeatKernel_left`, `measurable_regularPartHeatKernel_left`: the reproduction
  law of `K(·; y)` and its measurability on time slices after `𝔱(y)`.
- `regularPartHeatKernelHeatFlow`, `exists_heatFlow_regularPartHeatKernel_left`: **`K(·; y)` is a
  heat flow on `𝒳_{>𝔱(y)}`** (journal Definition 3.8: rowwise integrability and reproduction).
- `isHeatOn_regularPartHeatKernel_left`: **`□ K(·; y) = 0` on `R_{>𝔱(y)}`**, chart-wise: in every
  regular chart `ψ`, `(t, p) ↦ K(ψ(p, t); y)` solves the heat equation of `g'` classically on every
  admissible `[c, d]` with `𝔱(y) < c` (Definition 9.11 (4), `RegularChart.isHeatOn_of_heatFlow`).
- `contMDiffOn_regularPartHeatKernel_left`: `K(·; y)` is smooth on `R_{>𝔱(y)}` chart-wise, at the
  times before some time of `I` (a last time of `I`, if any, is excluded: condition (4) gives only
  continuity with smooth slices at the closed right end of an interval).
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **Averages over shrinking sets.** If `f ≥ 0` is continuous and the measurable sets `A_n`, of
positive finite measure, shrink to `q` (every neighbourhood of `q` eventually contains them),
then the averages `(∫⁻_{A_n} f dμ) / μ(A_n)` converge to `f(q)`. -/
theorem tendsto_setLIntegral_ofReal_div_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {q : X} {A : ℕ → Set X}
    (hAm : ∀ n, MeasurableSet (A n)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ⊤)
    (hA : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, A n ⊆ U) :
    Tendsto (fun n => (∫⁻ x in A n, ENNReal.ofReal (f x) ∂μ).toReal / μ.real (A n)) atTop
      (𝓝 (f q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hU : {x | dist (f x) (f q) < ε / 2} ∈ 𝓝 q :=
    hf.continuousAt (Metric.ball_mem_nhds (f q) (half_pos hε))
  filter_upwards [hA _ hU] with n hn
  set V := μ.real (A n) with hVdef
  have hV : 0 < V := ENNReal.toReal_pos (hApos n).ne' (hAfin n).ne
  have hb : ∀ x ∈ A n, ‖f x - f q‖ ≤ ε / 2 := fun x hx => by
    have h : dist (f x) (f q) < ε / 2 := hn hx
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    exact h.le
  have hint : IntegrableOn f (A n) μ :=
    Measure.integrableOn_of_bounded (hAfin n).ne hf.aestronglyMeasurable (M := |f q| + ε / 2)
      ((ae_restrict_iff' (hAm n)).2 (ae_of_all _ fun x hx => by
        have h1 := hb x hx
        calc ‖f x‖ = ‖(f x - f q) + f q‖ := by rw [sub_add_cancel]
          _ ≤ ‖f x - f q‖ + ‖f q‖ := norm_add_le _ _
          _ ≤ |f q| + ε / 2 := by rw [Real.norm_eq_abs (f q)]; linarith))
  have hmeq : (∫⁻ x in A n, ENNReal.ofReal (f x) ∂μ).toReal = ∫ x in A n, f x ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable).symm
  have hsub : ∫ x in A n, f x ∂μ - f q * V = ∫ x in A n, (f x - f q) ∂μ := by
    rw [integral_sub hint (integrableOn_const (hAfin n).ne), setIntegral_const, smul_eq_mul,
      mul_comm]
  have key : |∫ x in A n, f x ∂μ - f q * V| ≤ ε / 2 * V := by
    rw [hsub, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (hAfin n) hb
  have hdiv : (∫ x in A n, f x ∂μ) / V - f q = (∫ x in A n, f x ∂μ - f q * V) / V := by
    field_simp
  rw [Real.dist_eq, hmeq, hdiv, abs_div, abs_of_pos hV, div_lt_iff₀ hV]
  nlinarith

namespace RegularChart

/-- **A local uniform bound for `K(·; y)` after `𝔱(y)`** (journal proof of Theorem 9.12(f),
l.5121–5122: `K(·; y) ≤ C(y, t*)` on `X_{≥t*}`). For a regular chart `φ`, a chart point `q`, an
admissible time `s` and `τ > s`, there are `B ≥ 0` and a neighbourhood `U` of `q` with
`K(x; φ(q', s)) ≤ B` for all `q' ∈ U` and all `x` with `𝔱(x) ≥ τ`. Positive dimension: IC-30's
uniform chart bound on a cylinder around `q` ending before `τ`. Dimension `0`:
`K(x; φ(q, s)) |{q}| = ν_{x;s}(φ_s({q})) ≤ 1`. -/
theorem exists_nhds_bound_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (q : φ.Carrier) {s τ : ℝ}
    (hs : s ∈ φ.openTimes) (hsτ : s < τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ U ∈ 𝓝 q, ∀ x : F.SpaceTime, τ ≤ x.time → ∀ q' ∈ U,
      F.regularPartHeatKernel x (φ.toSpaceTime (q', ⟨s, hs.1⟩)) ≤ B := by
  by_cases hX : ∃ x₀ : F.SpaceTime, τ ≤ x₀.time
  swap
  · exact ⟨0, le_rfl, univ, univ_mem, fun x hx => absurd ⟨x, hx⟩ hX⟩
  obtain ⟨x₀, hx₀⟩ := hX
  rcases Nat.eq_zero_or_pos φ.dim with h0 | hn
  · -- dimension `0`: the chart point is isolated
    set μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) with hμdef
    have := borelSpace_borelOf φ.Carrier
    have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (φ.metric s)
    have : IsLocallyFiniteMeasure μ :=
      riemannianVolumeMeasure_isLocallyFiniteMeasure (φ.metric s)
    have hopen : IsOpen ({q} : Set φ.Carrier) := isOpen_singleton_of_eq_zero h0 q
    have hpos : 0 < μ {q} := hopen.measure_pos μ (singleton_nonempty q)
    have hfin : μ {q} < ⊤ := isCompact_singleton.measure_lt_top
    set V := (μ {q}).toReal with hVdef
    have hV : 0 < V := ENNReal.toReal_pos hpos.ne' hfin.ne
    refine ⟨1 / V, by positivity, {q}, hopen.mem_nhds rfl, fun x hx q' hq' => ?_⟩
    rw [mem_singleton_iff.1 hq']
    have hsx : s < x.time := hsτ.trans_le hx
    have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)
    have hdens := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx
    have hK0 := regularPartHeatKernel_nonneg hI hIl (φ.isRegularPoint (q, ⟨s, hs.1⟩) hs.2) hsx
    set f : φ.Carrier → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩))) with hfdef
    have h1 : f q * μ {q} ≤ 1 :=
      calc f q * μ {q} = ∫⁻ p in {q}, f p ∂μ := (lintegral_singleton f q).symm
        _ = μ.withDensity f {q} := (withDensity_apply f (measurableSet_singleton q)).symm
        _ = Measure.comap (φ.slice ⟨s, hs.1⟩) (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time
              hsx.le x.point) {q} :=
          (congrArg (fun m : Measure φ.Carrier => m {q}) hdens).symm
        _ = _ := (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩ hacc).comap_apply _ _
        _ ≤ 1 := prob_le_one
    have h2 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
      (a := f q * μ {q})
    rw [ENNReal.toReal_mul, hfdef, ENNReal.toReal_ofReal hK0, ← hVdef] at h2
    rw [le_div_iff₀ hV]
    exact h2
  · -- positive dimension: IC-30's uniform bound on a cylinder around `q`
    have hsT : s < x₀.time := hsτ.trans_le hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isOpen_openTimes_inter_Iio hI hIl φ x₀.time x₀.time.2) s ⟨hs, hsT⟩
    have hmem : ∀ z : ℝ, |z - s| < ε → z ∈ φ.openTimes := fun z hz =>
      (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)).1
    set δ := min (ε / 2) ((τ - s) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδτ : δ ≤ (τ - s) / 2 := min_le_right _ _
    have h₀ : s - δ ∈ φ.openTimes := hmem _ (by
      rw [show s - δ - s = -δ by ring, abs_neg, abs_of_pos hδ0]; linarith)
    have h₂ : s + δ ∈ φ.openTimes := hmem _ (by
      rw [show s + δ - s = δ by ring, abs_of_pos hδ0]; linarith)
    set c := extChartAt (𝓡 φ.dim) q with hcdef
    set Te := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim)) with hTedef
    have hW : IsOpen (Te.symm ⁻¹' c.target) :=
      (isOpen_extChartAt_target q).preimage Te.symm.continuous
    have hc0 : Te (c q) ∈ Te.symm ⁻¹' c.target := by
      change Te.symm (Te (c q)) ∈ c.target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact mem_extChartAt_target q
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hW _ hc0
    set R := min (ρ / 2) 1 with hRdef
    have hR : 0 < R := lt_min (by linarith) one_pos
    have hRball : closedBall (Te (c q)) R ⊆ Te.symm ⁻¹' c.target :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))).trans hρball
    obtain ⟨B, hB⟩ := exists_uniform_bound_regularPartHeatKernel hI hIl φ hn q (Te (c q)) hR
      (min_le_right _ _) (half_lt_self hR) hRball h₀ h₂ (show s - δ < s + δ / 2 by linarith)
      (show s + δ / 2 < s + δ by linarith)
    refine ⟨B, B.coe_nonneg, c.source ∩ (fun q' => Te (c q')) ⁻¹' ball (Te (c q)) (R / 2),
      inter_mem ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
        ((Te.continuous.continuousAt.comp (continuousAt_extChartAt q)).preimage_mem_nhds
          (ball_mem_nhds _ (half_pos hR))), fun x hx q' hq' => ?_⟩
    have h := hB x (by linarith) (-s) ⟨by linarith, by linarith⟩ (Te (c q'))
      (ball_subset_closedBall hq'.2)
    rw [φ.reflectedKernelChart_apply, neg_neg, ContinuousLinearEquiv.symm_apply_apply,
      c.left_inv hq'.1, φ.chartValue_of_mem _ hs.1] at h
    exact (le_abs_self _).trans h

/-- **The reproduction law of `K(·; y)` in a chart** (journal proof of Theorem 9.12(f),
l.5111–5119). Let `y = φ(q, s)` with `s` admissible for the regular chart `φ`, and `r ∈ I` with
`s < r`. Then `z ↦ K(z; y)` is measurable on `𝒳_r`, and `K(x; y) = ∫ K(z; y) dν_{x;r}(z)` for every
`x` with `r ≤ 𝔱(x)`. -/
theorem measurable_integral_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (q : φ.Carrier) {s : ℝ}
    (hs : s ∈ φ.openTimes) (r : I) (hsr : s < r) :
    Measurable (fun z : F.Slice r =>
        F.regularPartHeatKernel ⟨r, z⟩ (φ.toSpaceTime (q, ⟨s, hs.1⟩))) ∧
      ∀ (x : F.SpaceTime) (hrx : r ≤ x.time),
        ∫ z, F.regularPartHeatKernel ⟨r, z⟩ (φ.toSpaceTime (q, ⟨s, hs.1⟩))
            ∂(F.kernel r x.time hrx x.point) =
          F.regularPartHeatKernel x (φ.toSpaceTime (q, ⟨s, hs.1⟩)) := by
  set y := φ.toSpaceTime (q, ⟨s, hs.1⟩) with hydef
  set μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) with hμdef
  have := borelSpace_borelOf φ.Carrier
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (φ.metric s)
  have : IsLocallyFiniteMeasure μ :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (φ.metric s)
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  have : TopologicalSpace.MetrizableSpace φ.Carrier :=
    Manifold.metrizableSpace (𝓡 φ.dim) φ.Carrier
  have hsI : s ∈ I := φ.times_subset hs.1
  set S : I := ⟨s, hsI⟩ with hSdef
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩ hacc
  -- open sets `A n ∋ q` of positive finite measure shrinking to `q`
  obtain ⟨K₀, hK₀c, hK₀⟩ := exists_compact_mem_nhds q
  obtain ⟨V, hV⟩ := (𝓝 q).exists_antitone_basis
  set A : ℕ → Set φ.Carrier := fun n => interior (V n ∩ K₀) with hAdef
  have hAo : ∀ n, IsOpen (A n) := fun n => isOpen_interior
  have hqA : ∀ n, q ∈ A n := fun n => mem_interior_iff_mem_nhds.2 (inter_mem (hV.mem n) hK₀)
  have hApos : ∀ n, 0 < μ (A n) := fun n => (hAo n).measure_pos μ ⟨q, hqA n⟩
  have hAfin : ∀ n, μ (A n) < ⊤ := fun n =>
    (measure_mono (interior_subset.trans inter_subset_right)).trans_lt hK₀c.measure_lt_top
  have hAsh : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, A n ⊆ U := fun U hU => by
    filter_upwards [Filter.tendsto_smallSets_iff.1 hV.tendsto_smallSets U hU] with n hn
    exact interior_subset.trans (inter_subset_left.trans hn)
  have hVpos : ∀ n, 0 < μ.real (A n) := fun n => ENNReal.toReal_pos (hApos n).ne' (hAfin n).ne
  set E : ℕ → Set (F.Slice S) := fun n => φ.slice ⟨s, hs.1⟩ '' A n with hEdef
  have hE : ∀ n, MeasurableSet (E n) := fun n => hemb.measurableSet_image' (hAo n).measurableSet
  -- `ν_{x;s}(φ_s(A n)) = ∫_{A n} K(x; φ_s ·) dg'_s`
  have hav : ∀ (x : F.SpaceTime) (hsx : s < x.time) (n : ℕ),
      F.kernel S x.time hsx.le x.point (E n) =
        ∫⁻ p in A n, ENNReal.ofReal (F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)))
          ∂μ := by
    intro x hsx n
    rw [← withDensity_apply _ (hAo n).measurableSet,
      ← comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx, hemb.comap_apply]
  -- the averages converge to the value at `y`
  have hconv : ∀ (x : F.SpaceTime) (hsx : s < x.time),
      Tendsto (fun n => (F.kernel S x.time hsx.le x.point (E n)).toReal / μ.real (A n)) atTop
        (𝓝 (F.regularPartHeatKernel x y)) := by
    intro x hsx
    simp only [hav x hsx]
    have hf : Continuous fun p => F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
      have hsK := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 hsI x.time.2 hsx
      exact (φ.continuous_kernelDensity x hsK).congr fun p =>
        (regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p).symm
    exact tendsto_setLIntegral_ofReal_div_of_continuous hf
      (fun p => regularPartHeatKernel_nonneg hI hIl (φ.isRegularPoint (p, ⟨s, hs.1⟩) hs.2) hsx)
      (fun n => (hAo n).measurableSet) hApos hAfin hAsh
  -- the averaged functions on `𝒳_r`
  set g : ℕ → F.Slice r → ℝ := fun n z => (F.kernel S r hsr.le z (E n)).toReal / μ.real (A n)
    with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ((ProbabilityTheory.Kernel.measurable_coe _ (hE n)).ennreal_toReal).div_const _
  have hglim : ∀ z : F.Slice r, Tendsto (fun n => g n z) atTop
      (𝓝 (F.regularPartHeatKernel ⟨r, z⟩ y)) := fun z => hconv ⟨r, z⟩ hsr
  obtain ⟨B, hB0, U, hU, hB⟩ := φ.exists_nhds_bound_regularPartHeatKernel hI hIl q hs hsr
  have hgb : ∀ᶠ n in atTop, ∀ z, ‖g n z‖ ≤ B := by
    filter_upwards [hAsh U hU] with n hn z
    have h1 : ∫⁻ p in A n, ENNReal.ofReal
          (F.regularPartHeatKernel ⟨r, z⟩ (φ.toSpaceTime (p, ⟨s, hs.1⟩))) ∂μ ≤
        ENNReal.ofReal B * μ (A n) := by
      calc _ ≤ ∫⁻ _ in A n, ENNReal.ofReal B ∂μ :=
            setLIntegral_mono' (hAo n).measurableSet fun p hp =>
              ENNReal.ofReal_le_ofReal (hB ⟨r, z⟩ le_rfl p (hn hp))
        _ = _ := setLIntegral_const _ _
    have hg0 : 0 ≤ g n z := div_nonneg ENNReal.toReal_nonneg measureReal_nonneg
    rw [Real.norm_of_nonneg hg0]
    change (F.kernel S r hsr.le z (E n)).toReal / μ.real (A n) ≤ B
    rw [show F.kernel S r hsr.le z (E n) = _ from hav ⟨r, z⟩ hsr n, div_le_iff₀ (hVpos n)]
    calc _ ≤ (ENNReal.ofReal B * μ (A n)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAfin n).ne) h1
      _ = B * μ.real (A n) := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]; rfl
  -- dominated convergence and Chapman–Kolmogorov
  have hint : ∀ (x : F.SpaceTime) (hrx : r ≤ x.time) (n : ℕ),
      ∫ z, g n z ∂(F.kernel r x.time hrx x.point) =
        (F.kernel S x.time (hsr.le.trans hrx) x.point (E n)).toReal / μ.real (A n) := by
    intro x hrx n
    rw [integral_div]
    congr 1
    have h1 : F.kernel S x.time (hsr.le.trans hrx) x.point (E n) =
        ∫⁻ z, F.kernel S r hsr.le z (E n) ∂(F.kernel r x.time hrx x.point) := by
      rw [← ProbabilityTheory.Kernel.comp_apply' (F.kernel S r hsr.le)
        (F.kernel r x.time hrx) x.point (hE n), F.kernel_comp]
    rw [h1, integral_toReal ((ProbabilityTheory.Kernel.measurable_coe _ (hE n)).aemeasurable)
      (ae_of_all _ fun z => measure_lt_top _ _)]
  refine ⟨measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 hglim), fun x hrx => ?_⟩
  have h1 : Tendsto (fun n => ∫ z, g n z ∂(F.kernel r x.time hrx x.point)) atTop
      (𝓝 (∫ z, F.regularPartHeatKernel ⟨r, z⟩ y ∂(F.kernel r x.time hrx x.point))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => (hgm n).aestronglyMeasurable)
      (hgb.mono fun n hn => ae_of_all _ hn) (integrable_const B) (ae_of_all _ hglim)
  have h2 : Tendsto (fun n => ∫ z, g n z ∂(F.kernel r x.time hrx x.point)) atTop
      (𝓝 (F.regularPartHeatKernel x y)) := by
    simp only [hint x hrx]
    exact hconv x (hsr.trans_le hrx)
  exact tendsto_nhds_unique h1 h2

end RegularChart

/-- **Journal proof of Theorem 9.12(f), l.5121–5122: `K(·; y) ≤ C(y, τ)` on `𝒳_{≥τ}`.** For
`y ∈ R` and `τ > 𝔱(y)` there is one bound `B` with `|K(x; y)| ≤ B` for all `x` with
`𝔱(x) ≥ τ`. -/
theorem exists_bound_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart) {τ : ℝ}
    (hyτ : (y.time : ℝ) < τ) :
    ∃ B : ℝ, ∀ x : F.SpaceTime, τ ≤ x.time → |F.regularPartHeatKernel x y| ≤ B := by
  obtain ⟨φ, hφ, ⟨q, s⟩, rfl⟩ := hy
  obtain ⟨B, -, U, hU, hB⟩ :=
    φ.exists_nhds_bound_regularPartHeatKernel hI hIl q (s := s) ⟨s.2, hφ⟩ hyτ
  refine ⟨B, fun x hx => ?_⟩
  rw [abs_of_nonneg (regularPartHeatKernel_nonneg hI hIl (φ.isRegularPoint (q, s) hφ)
    (hyτ.trans_le hx))]
  exact hB x hx q (mem_of_mem_nhds hU)

/-- **`K(·; y)` is measurable on every time slice after `𝔱(y)`.** -/
theorem measurable_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart) (r : I)
    (hyr : (y.time : ℝ) < r) :
    Measurable fun z : F.Slice r => F.regularPartHeatKernel ⟨r, z⟩ y := by
  obtain ⟨φ, hφ, ⟨q, s⟩, rfl⟩ := hy
  exact (φ.measurable_integral_regularPartHeatKernel_left hI hIl q (s := s) ⟨s.2, hφ⟩ r hyr).1

/-- **The reproduction law of `K(·; y)`** (journal proof of Theorem 9.12(f), l.5111–5119): for
`y ∈ R`, `r ∈ I` with `𝔱(y) < r` and `x` with `r ≤ 𝔱(x)`, `K(x; y) = ∫ K(z; y) dν_{x;r}(z)`. -/
theorem integral_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart) (r : I)
    (hyr : (y.time : ℝ) < r) (x : F.SpaceTime) (hrx : r ≤ x.time) :
    ∫ z, F.regularPartHeatKernel ⟨r, z⟩ y ∂(F.kernel r x.time hrx x.point) =
      F.regularPartHeatKernel x y := by
  obtain ⟨φ, hφ, ⟨q, s⟩, rfl⟩ := hy
  exact (φ.measurable_integral_regularPartHeatKernel_left hI hIl q (s := s) ⟨s.2, hφ⟩ r hyr).2
    x hrx

/-- **`K(·; y)` as a heat flow** (journal Theorem 9.12(f), last sentence): for `y ∈ R` and any set
of times `J ⊆ I` after `𝔱(y)`, the heat flow over `J` (journal Definition 3.8) with values
`K(·; y)`. For `J = I ∩ (𝔱(y), ∞)` this is a heat flow on `𝒳_{>𝔱(y)}`. -/
def regularPartHeatKernelHeatFlow (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {y : F.SpaceTime} (hy : y ∈ F.regularPart) {J : Set ℝ} (hJ : J ⊆ I)
    (hJy : ∀ t ∈ J, (y.time : ℝ) < t) : (F.restrict hJ).HeatFlow where
  value t z := F.regularPartHeatKernel ⟨⟨t, hJ t.2⟩, z⟩ y
  integrable s t hst z := by
    obtain ⟨B, hB⟩ := exists_bound_regularPartHeatKernel_left hI hIl hy (hJy s s.2)
    exact Integrable.of_bound
      (measurable_regularPartHeatKernel_left hI hIl hy ⟨s, hJ s.2⟩ (hJy s s.2)).aestronglyMeasurable
      B (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact hB _ le_rfl)
  reproduction s t hst z :=
    (integral_regularPartHeatKernel_left hI hIl hy ⟨s, hJ s.2⟩ (hJy s s.2)
      ⟨⟨t, hJ t.2⟩, z⟩ hst).symm

/-- The values of the heat flow `regularPartHeatKernelHeatFlow` are those of `K(·; y)`. -/
@[simp] theorem regularPartHeatKernelHeatFlow_value (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart) {J : Set ℝ}
    (hJ : J ⊆ I) (hJy : ∀ t ∈ J, (y.time : ℝ) < t) (t : J) (z : (F.restrict hJ).Slice t) :
    (regularPartHeatKernelHeatFlow hI hIl hy hJ hJy).value t z =
      F.regularPartHeatKernel ⟨⟨t, hJ t.2⟩, z⟩ y :=
  rfl

/-- **Journal Theorem 9.12(f): `K(·; y)` is a heat flow on `𝒳_{>𝔱(y)}`**, for every `y ∈ R`: some
heat flow over `I ∩ (𝔱(y), ∞)` has the values of `K(·; y)`. -/
theorem exists_heatFlow_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart) :
    ∃ u : (F.restrict (inter_subset_left : I ∩ Ioi (y.time : ℝ) ⊆ I)).HeatFlow,
      ∀ t z, u.value t z = F.regularPartHeatKernel ⟨⟨t, t.2.1⟩, z⟩ y :=
  ⟨regularPartHeatKernelHeatFlow hI hIl hy inter_subset_left fun _ ht => ht.2, fun _ _ => rfl⟩

/-- **Journal Theorem 9.12(f): `□ K(·; y) = 0` on `R_{>𝔱(y)}`**, chart-wise. For `y ∈ R`, every
regular chart `ψ` and admissible times `c ≤ d` of `ψ` with `𝔱(y) < c`, the chart representation
`(t, p) ↦ K(ψ(p, t); y)` solves the heat equation `∂_t v = Δ_{g'_t} v` classically on `[c, d]`. -/
theorem isHeatOn_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (ψ : F.RegularChart) {c d : ℝ} (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes)
    (hyc : (y.time : ℝ) < c) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric)
      (ψ.chartValue fun x => F.regularPartHeatKernel x y) := by
  set τ := ((y.time : ℝ) + c) / 2 with hτdef
  have hyτ : (y.time : ℝ) < τ := by rw [hτdef]; linarith
  have hτc : τ < c := by rw [hτdef]; linarith
  have hJ : I ∩ Ioi τ ⊆ I := inter_subset_left
  have hJy : ∀ t ∈ I ∩ Ioi τ, (y.time : ℝ) < t := fun t ht => hyτ.trans ht.2
  obtain ⟨B, hB⟩ := exists_bound_regularPartHeatKernel_left hI hIl hy hyτ
  obtain ⟨a, ha, hac⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl ψ hc
  set s₀ := max a ((τ + c) / 2) with hs₀def
  have hs₀ψ : s₀ ∈ ψ.times :=
    ψ.ordConnected_times.out ha hc.1 ⟨le_max_left _ _, max_le hac.le (by linarith)⟩
  have hs₀J : s₀ ∈ I ∩ Ioi τ :=
    ⟨ψ.times_subset hs₀ψ, lt_of_lt_of_le (show τ < (τ + c) / 2 by linarith) (le_max_right a _)⟩
  have hs₀c : s₀ < c := max_lt hac (show (τ + c) / 2 < c by linarith)
  exact ψ.isHeatOn_of_heatFlow hJ (hI.inter ordConnected_Ioi)
    (regularPartHeatKernelHeatFlow hI hIl hy hJ hJy) ⟨B, fun t z => hB _ t.2.2.le⟩ _
    (fun t _ ht' p => ψ.chartValue_of_mem _ ht' p) hs₀J hs₀ψ hs₀c
    ⟨ψ.times_subset hd.1, hτc.trans_le hcd⟩ hd.1 hcd

/-- **`K(·; y)` is smooth on `R_{>𝔱(y)}`**, chart-wise: for `y ∈ R`, every regular chart `ψ` and
every `T ∈ I`, the chart representation `(t, p) ↦ K(ψ(p, t); y)` is `C^∞` on
`{t ∈ openTimes ψ | 𝔱(y) < t < T} × M'`. -/
theorem contMDiffOn_regularPartHeatKernel_left (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (ψ : F.RegularChart) {T : ℝ} (hT : T ∈ I) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ψ.Carrier => ψ.chartValue (fun x => F.regularPartHeatKernel x y) q.1 q.2)
      ({t | t ∈ ψ.openTimes ∧ (y.time : ℝ) < t ∧ t < T} ×ˢ univ) := by
  rintro ⟨t, p⟩ ⟨⟨ht, hyt, htT⟩, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openTimes_inter_Iio hI hIl ψ T hT) t
    ⟨ht, htT⟩
  have hmem : ∀ z : ℝ, |z - t| < ε → z ∈ ψ.openTimes := fun z hz =>
    (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)).1
  have hlo : t - ε / 2 ∈ ψ.openTimes := hmem _ (by
    rw [show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hd : t + ε / 2 ∈ ψ.openTimes := hmem _ (by
    rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
  set c := max (t - ε / 2) (((y.time : ℝ) + t) / 2) with hcdef
  have hct : c < t := max_lt (show t - ε / 2 < t by linarith)
    (show ((y.time : ℝ) + t) / 2 < t by linarith)
  have hc : c ∈ ψ.openTimes :=
    ψ.ordConnected_openTimes.out hlo ht ⟨le_max_left _ _, hct.le⟩
  have hyc : (y.time : ℝ) < c :=
    lt_of_lt_of_le (show (y.time : ℝ) < ((y.time : ℝ) + t) / 2 by linarith) (le_max_right _ _)
  have hsm := (isHeatOn_regularPartHeatKernel_left hI hIl hy ψ hc hd hyc
    (by linarith)).jointSmooth
  exact (hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨hct, by linarith⟩, trivial⟩)).contMDiffWithinAt

end Bamler.MetricFlow

end
