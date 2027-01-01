/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CrossModelBallCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport

/-! # Preservation of the noncollapsing constant under pointed smooth convergence

For a controlled limit ball of radius `r`, test every radius `0 < b < r` on the
approximating flows. The strict gap between curvature thresholds controls the
smaller backward cylinder, or the smaller terminal ball for a single-time test. Sending the metric
comparison tolerance to zero, then `b` to `r`, preserves the original constant.
-/

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Curvature

private theorem sqrt_norm_le_difference_add
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) (T R : Tensor0SSpace 4 I x) :
    Real.sqrt (normSq0S g x 4 T) ≤
      Real.sqrt (normSq0S g x 4 (T - R)) + Real.sqrt (normSq0S g x 4 R) := by
  have ht := sqrt_normSq0S_add_le g x 4 (T - R) R
  rw [sub_add_cancel] at ht
  exact ht

private theorem combine_norm_comparisons
    {target reference difference original distortion error : ℝ}
    (hmetric : target ≤ Real.sqrt (distortion ^ 4) * reference)
    (htriangle : reference ≤ difference + original) (herror : difference ≤ error) :
    target ≤ distortion ^ 2 * (original + error) := by
  rw [show distortion ^ 4 = (distortion ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at hmetric
  exact hmetric.trans
    (mul_le_mul_of_nonneg_left (by linarith only [htriangle, herror]) (sq_nonneg _))

/-- Pointwise control of the full curvature norm with comparison factor tending to one. -/
theorem sqrt_normSq_metricRm04At_le_of_relative_two_jets
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (g h : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a h g g x ≤ δ) :
    Real.sqrt (normSq0S h x 4 (metricRm04At h x)) ≤
      ((1 - δ)⁻¹) ^ 2 * (Real.sqrt (normSq0S g x 4 (metricRm04At g x)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * δ *
          (Real.sqrt (normSq0S g x 4 (metricRm04At g x)) + 360)) := by
  have hδ₀ : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hjet 0 (by decide))
  have hequiv : MetricUniformEquivalentOn {x} g h (1 - δ)⁻¹ := by
    apply metricUniformEquivalentOn_of_quadFormDiff hδ₀ (by linarith only [hδ])
    intro y hy v
    obtain rfl := Set.mem_singleton_iff.mp hy
    have hv := metricDifference_abs_le h g g y v v
    have hnonneg := metric_inner_self_nonneg g y v
    rw [mul_assoc, Real.mul_self_sqrt hnonneg] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (hjet 0 (by decide)) hnonneg)
  let T := metricRm04At h x
  let R := metricRm04At g x
  have hnorm := sqrt_normSq0S_le_of_metric_equiv g h x 4 hequiv.1
    (hequiv.2 x (Set.mem_singleton x)) T
  have htri := sqrt_norm_le_difference_add g x T R
  have hdiff : Real.sqrt (normSq0S g x 4 (T - R)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ * (Real.sqrt (normSq0S g x 4 R) + 360) :=
    metricRm04_difference_norm_le_of_metricDerivNorm_le g h x hδ hjet
  exact combine_norm_comparisons (distortion := (1 - δ)⁻¹)
    (reference := Real.sqrt (normSq0S g x 4 T))
    (difference := Real.sqrt (normSq0S g x 4 (T - R)))
    (original := Real.sqrt (normSq0S g x 4 R))
    (error := (Module.finrank ℝ E : ℝ) ^ 2 * δ * (Real.sqrt (normSq0S g x 4 R) + 360))
    hnorm htri hdiff

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

section Comparison

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold I3 ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance approximatingC1 : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance limitingC1 : IsManifold I3 1 N := IsManifold.of_le (n := ∞) (by decide)

private theorem MetricComparisonOn.curvature_norm_image_le
    {h : ℝ → SmoothRiemannianMetric I3 N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : PartialDiffeomorph I3 I3 N M ∞} {K : Set N} {J : Set ℝ} {δ : ℝ}
    (C : MetricComparisonOn h g F K J 2 δ)
    (U : TopologicalSpace.Opens N) (hsrc : (U : Set N) ⊆ F.source) (hUK : (U : Set N) ⊆ K)
    {s : ℝ} (hs : s ∈ J) (y : U) (hδ : δ ≤ 1 / 2) {k : ℝ}
    (hk : Real.sqrt (normSq0S (h s) (y : N) 4 (metricRm04At (h s) y)) ≤ k) :
    Real.sqrt (normSq0S (g s) (F y) 4 (metricRm04At (g s) (F y))) ≤
      ((1 - δ)⁻¹) ^ 2 * (k + 9 * δ * (k + 360)) := by
  let G := openPullbackMetric F U hsrc (g s)
  let H := (h s).restrictOpen U
  have hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a G H H y ≤ δ := by
    intro a ha
    rw [C.openPullback_metricDerivNorm U hsrc hUK s a y]
    exact C.close a 0 (by simpa using ha) s hs y (hUK y.2)
  have hδ₀ := (Real.sqrt_nonneg _).trans (hjet 0 (by decide))
  have hmain := sqrt_normSq_metricRm04At_le_of_relative_two_jets H G y hδ hjet
  change _ ≤ ((1 - δ)⁻¹) ^ 2 * (_ + (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * δ * (_ + 360))
    at hmain
  dsimp only [G, H] at hmain
  rw [rmNormSq_openPullbackMetric F U hsrc (g s) y, rmNormSq_restrictOpen (h s) U y,
    show (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 = 9 by norm_num [ThreeSpace]] at hmain
  apply hmain.trans
  gcongr

end Comparison

private theorem small_comparison_tolerances {b c r : ℝ} (hb : 0 < b) (hbc : b < c) (hcr : c < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 / 2 ∧
      1 ≤ (c / b) ^ 2 * (1 - δ) ∧
      ((1 - δ)⁻¹) ^ 2 * (1 / r ^ 2 + 9 * δ * (1 / r ^ 2 + 360)) ≤ 1 / b ^ 2 := by
  have hratio : 1 < c / b := (one_lt_div hb).2 hbc
  have hcap : 1 < (c / b) ^ 2 := by nlinarith
  have hcurv : 1 / r ^ 2 < 1 / b ^ 2 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_lt_sq' (by linarith : -r < b) (hbc.trans hcr)]
  have hcapcont : ContinuousAt (fun δ : ℝ => (c / b) ^ 2 * (1 - δ)) 0 := by fun_prop
  have hcurvcont : ContinuousAt (fun δ : ℝ =>
      ((1 - δ)⁻¹) ^ 2 * (1 / r ^ 2 + 9 * δ * (1 / r ^ 2 + 360))) 0 := by
    fun_prop (disch := norm_num)
  have hcap' : ∀ᶠ δ : ℝ in 𝓝 0, 1 < (c / b) ^ 2 * (1 - δ) :=
    hcapcont.eventually (lt_mem_nhds (by simpa only [sub_zero, mul_one] using hcap))
  have hcurv' : ∀ᶠ δ : ℝ in 𝓝 0,
      ((1 - δ)⁻¹) ^ 2 * (1 / r ^ 2 + 9 * δ * (1 / r ^ 2 + 360)) < 1 / b ^ 2 :=
    hcurvcont.eventually (gt_mem_nhds (by simpa only [sub_zero, inv_one, one_pow, mul_one,
      mul_zero, zero_mul, add_zero, one_mul] using hcurv))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds hcap', mem_nhdsWithin_of_mem_nhds hcurv'] with δ h₀ hhalf h₁ h₂
  exact ⟨h₀, le_of_lt hhalf, le_of_lt h₁, le_of_lt h₂⟩

private theorem limit_volume_factor {v w : ℝ≥0∞}
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, w ≤ ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3)) * v) :
    w ≤ v := by
  have hc : ContinuousAt (fun δ : ℝ => Real.sqrt ((1 + δ) ^ 3)) 0 := by fun_prop
  have hh : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3))) (𝓝[>] 0) (𝓝 1) := by
    have hreal : Tendsto (fun δ : ℝ => Real.sqrt ((1 + δ) ^ 3)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero, one_pow, Real.sqrt_one] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  have hlim := ENNReal.Tendsto.mul_const (b := v) hh (Or.inl one_ne_zero)
  simpa using ge_of_tendsto hlim h

private theorem limit_smaller_radii {κ r : ℝ} (hr : 0 < r) {v : ℝ≥0∞}
    (hb : ∀ b : ℝ, 0 < b → b < r → ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤ v) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤ v := by
  have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (κ * t ^ 3)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 3))
  by_cases hk : 0 ≤ κ
  · have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (κ * t ^ 3)) (𝓝[<] r)
        (𝓝 (ENNReal.ofReal (κ * r ^ 3))) := hcont.continuousAt.continuousWithinAt
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_pow hr.le] at hlim
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)]
      with u hu hu₀
    simpa only [ENNReal.ofReal_mul hk, ENNReal.ofReal_pow hu₀.le] using hb u hu₀ hu
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hk)]

section Limit

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} I3} {f : ℕ → ℕ}
  {F : PointedRiemannianConvergenceMaps (X.atTime 0) P f}
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := P.M) D}

private theorem ConvergesOn.smaller_ball_comparison
    (hconv : ConvergesOn F S) {time : D.FlowTime}
    (hcomplete : RiemannianMetricComplete (S.base.metric time))
    (B : FlowMetricBall S time) {t₀ b c δ : ℝ}
    (ht₀ : t₀ ≤ time) (hwindow : Icc t₀ (time : ℝ) ⊆ D.carrier)
    (hcurv : ∀ s ∈ Icc t₀ (time : ℝ), ∀ y ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S s y ≤ 1)
    (hb : 0 < b) (hbc : b < c) (hcr : c < B.radius)
    (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (hcapture : 1 ≤ (c / b) ^ 2 * (1 - δ))
    (hthreshold : ((1 - δ)⁻¹) ^ 2 *
      (1 / B.radius ^ 2 + 9 * δ * (1 / B.radius ^ 2 + 360)) ≤ 1 / b ^ 2) :
    ∀ᶠ i in atTop, ∃ τ : (X.interval (f i)).FlowTime, (τ : ℝ) = time ∧
      ∃ Bi : FlowMetricBall (X.term (f i)).S τ, Bi.radius = b ∧
        Icc t₀ (time : ℝ) ⊆ (X.interval (f i)).carrier ∧
        (∀ s ∈ Icc t₀ (time : ℝ), ∀ z ∈ Bi.set,
          b ^ 4 * FlowMetricBall.rmNormSq (X.term (f i)).S s z ≤ 1) ∧
        Bi.volume ≤ ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3)) * B.volume := by
  set t : ℝ := (time : ℝ)
  set r := B.radius
  set p := B.center
  have hr : 0 < r := B.radius_pos
  have hc : 0 < c := hb.trans hbc
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hcompact : ∀ d : ℝ, IsCompact (riemannianClosedBallOf (S.base.metric t) p d) :=
    fun d => RiemannianMetricComplete.closedEBall_isCompact hcomplete p d
  filter_upwards [hconv _ (hcompact r) t₀ t ht₀ hwindow 2 δ hδ] with i hi
  obtain ⟨hdom, hsrc, ⟨C⟩⟩ := hi
  have ht : t ∈ Icc t₀ t := right_mem_Icc.mpr ht₀
  -- One comparison map covers the closed r-ball on the whole time interval.
  let G := F.partialDiffeomorph i
  let τ : (X.interval (f i)).FlowTime := ⟨t, hdom ht⟩
  let Bi : FlowMetricBall (X.term (f i)).S τ := ⟨G p, b, hb⟩
  let U : TopologicalSpace.Opens P.M := ⟨riemannianBallOf (S.base.metric t) p r,
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (S.base.metric t) p) continuous_const⟩
  have hsmall : riemannianClosedBallOf (S.base.metric t) p c ⊆ (U : Set P.M) := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hcr)
  have hUK : (U : Set P.M) ⊆ riemannianClosedBallOf (S.base.metric t) p r :=
    fun y hy => show riemannianEDistOf (S.base.metric t) p y ≤ ENNReal.ofReal r from
      le_of_lt (show riemannianEDistOf (S.base.metric t) p y < ENNReal.ofReal r from hy)
  have hUsrc := hUK.trans hsrc
  have hcap : Bi.set ⊆
      (G : P.M → (X.term (f i)).M) '' riemannianClosedBallOf (S.base.metric t) p c := by
    have hcap := ball_subset_image_of_metric_lower_crossModel (S.base.metric t)
      ((X.term (f i)).S.base.metric t) G p hc (div_pos hc hb) (hcompact c)
      (hsmall.trans hUsrc) (fun y hy v => by
        have hlow := (C.inner_image_bounds ht (hUK (hsmall hy)) v).1
        calc
          _ ≤ ((c / b) ^ 2 * (1 - δ)) * (S.base.metric t).inner y v v :=
            le_mul_of_one_le_left (metric_inner_self_nonneg _ _ _) hcapture
          _ = (c / b) ^ 2 * ((1 - δ) * (S.base.metric t).inner y v v) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hlow (sq_nonneg _))
    have hrad : c / (c / b) = b := by field_simp
    rwa [hrad] at hcap
  refine ⟨τ, rfl, Bi, rfl, hdom, ?_, ?_⟩
  · -- The preimage obtained at time t stays fixed throughout the test interval.
    intro s hs z hz
    obtain ⟨y, hy, rfl⟩ := hcap hz
    let y' : U := ⟨y, hsmall hy⟩
    have hbound := hcurv s hs y (hsmall hy)
    let q := normSq0S (S.base.metric s) y 4 (metricRm04At (S.base.metric s) y)
    change r ^ 4 * q ≤ 1 at hbound
    have hsrcnorm : Real.sqrt q ≤ 1 / r ^ 2 := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      rw [show (1 / r ^ 2) ^ 2 = 1 / r ^ 4 by ring, le_div_iff₀ (by positivity)]
      linarith
    have htr := (C.curvature_norm_image_le U hUsrc hUK hs y' hhalf hsrcnorm).trans hthreshold
    let Q := normSq0S ((X.term (f i)).S.base.metric s) (G y) 4
      (metricRm04At ((X.term (f i)).S.base.metric s) (G y))
    change Real.sqrt Q ≤ 1 / b ^ 2 at htr
    change b ^ 4 * Q ≤ 1
    have hq := ((Real.sqrt_le_iff).1 htr).2
    rw [show (1 / b ^ 2) ^ 2 = 1 / b ^ 4 by ring, le_div_iff₀ (by positivity)] at hq
    simpa only [mul_comm] using hq
  · have hvol := MetricComparisonOn.volume_image_le G C ht hδ.le (by linarith)
      U.isOpen hUK hUsrc (hcompact c) hsmall
    rw [hdim] at hvol
    exact (MeasureTheory.measure_mono hcap).trans
      (hvol.trans (mul_le_mul' le_rfl (MeasureTheory.measure_mono hsmall)))

private theorem noncollapsed_of_smaller_volume_bounds {time : D.FlowTime}
    (B : FlowMetricBall S time) {κ : ℝ}
    (hsmall : ∀ b : ℝ, 0 < b → b < B.radius → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < κ ∧ ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3)) * B.volume) :
    B.IsKappaNoncollapsed κ := by
  have hr := B.radius_pos
  have hinner (b : ℝ) (hb : 0 < b) (hbr : b < B.radius) :
      0 < κ ∧ ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤ B.volume := by
    have hδ := hsmall b hb hbr
    obtain ⟨_, hκ, _⟩ := hδ.exists
    exact ⟨hκ, limit_volume_factor (hδ.mono fun _ h => h.2)⟩
  refine ⟨(hinner (B.radius / 2) (by positivity) (by linarith)).1, ?_⟩
  rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]]
  exact limit_smaller_radii hr fun b hb hbr => (hinner b hb hbr).2

private theorem smaller_volume_bound_of_control {time : D.FlowTime} (B : FlowMetricBall S time)
    {κ b δ : ℝ} {i : ℕ} {τ : (X.interval (f i)).FlowTime}
    {Bi : FlowMetricBall (X.term (f i)).S τ} (hradius : Bi.radius = b)
    (hκ : Bi.IsKappaNoncollapsed κ)
    (hvol : Bi.volume ≤ ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3)) * B.volume) :
    0 < κ ∧ ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
      ENNReal.ofReal (Real.sqrt ((1 + δ) ^ 3)) * B.volume := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  exact ⟨hκ.1, (by simpa only [hdim, hradius] using hκ.2 :
    ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤ Bi.volume).trans hvol⟩

/-- A parabolically controlled ball in a complete limit slice retains the same
noncollapsing constant when all smaller test radii are eventually available. -/
theorem ConvergesOn.isKappaNoncollapsed_of_smaller_scales
    (hconv : ConvergesOn F S) {time : D.FlowTime}
    (hcomplete : RiemannianMetricComplete (S.base.metric time))
    (B : FlowMetricBall S time) (hB : B.IsParabolicallyRmControlled) {κ : ℝ}
    (hseq : ∀ b : ℝ, 0 < b → b < B.radius →
      ∀ᶠ i in atTop, ParabolicallyKappaNoncollapsedBelowScale (X.term (f i)).S κ b) :
    B.IsKappaNoncollapsed κ := by
  apply noncollapsed_of_smaller_volume_bounds B
  intro b hb hbr
  obtain ⟨c, hbc, hcr⟩ := exists_between hbr
  have hsub : Icc ((time : ℝ) - b ^ 2) (time : ℝ) ⊆ Icc ((time : ℝ) - B.radius ^ 2) time := by
    intro s hs
    exact ⟨by linarith [hs.1, pow_le_pow_left₀ hb.le hbr.le 2], hs.2⟩
  filter_upwards [small_comparison_tolerances hb hbc hcr] with δ hδ
  obtain ⟨hpos, hhalf, hcapture, hthreshold⟩ := hδ
  have hcompare := hconv.smaller_ball_comparison hcomplete B (sub_le_self _ (sq_nonneg b))
    (hsub.trans hB.1) (fun s hs => hB.2 s (hsub hs)) hb hbc hcr hpos hhalf hcapture hthreshold
  obtain ⟨i, ⟨τ, ht, Bi, hrad, hwindow, hbound, hvolume⟩, hκ⟩ :=
    (hcompare.and (hseq b hb hbr)).exists
  have hBi : Bi.IsParabolicallyRmControlled := by
    simpa only [FlowMetricBall.IsParabolicallyRmControlled, ht, hrad] using And.intro hwindow hbound
  exact smaller_volume_bound_of_control B hrad (hκ.2 τ Bi hrad.le hBi) hvolume

/-- Noncollapsing up to radii tending to infinity gives the original κ on every
positive finite scale of the pointed smooth limit. -/
theorem ConvergesOn.parabolicallyKappaNoncollapsedBelowScale_of_tendsto_radii
    (hconv : ConvergesOn F S)
    (hcomplete : ∀ t ∈ D.carrier, RiemannianMetricComplete (S.base.metric t))
    (hf : StrictMono f) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop) {κ : ℝ}
    (hseq : ∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S κ (radii i))
    {ρ : ℝ} (hρ : 0 < ρ) : ParabolicallyKappaNoncollapsedBelowScale S κ ρ := by
  refine ⟨hρ, fun time B _ hB => ?_⟩
  apply hconv.isKappaNoncollapsed_of_smaller_scales (hcomplete time time.property) B hB
  intro b hb _
  filter_upwards [(hradii.comp hf.tendsto_atTop).eventually_ge_atTop b] with i hi
  exact ⟨hb, fun t' B' hr' hB' => (hseq (f i)).2 t' B' (hr'.trans hi) hB'⟩

/-- The single-time test needs spatial noncollapsing on the approximating flows.
The approximating volume estimate is used only on the slice at the tested time. -/
theorem ConvergesOn.isSpatiallyKappaNoncollapsed_of_smaller_scales
    (hconv : ConvergesOn F S) {time : D.FlowTime}
    (hcomplete : RiemannianMetricComplete (S.base.metric time))
    (B : FlowMetricBall S time) {κ : ℝ}
    (hseq : ∀ b : ℝ, 0 < b → b < B.radius → ∀ᶠ i in atTop,
      ∀ τ : (X.interval (f i)).FlowTime, (τ : ℝ) = time →
        ∀ Bi : FlowMetricBall (X.term (f i)).S τ, Bi.radius ≤ b →
          Bi.IsSpatiallyKappaNoncollapsed κ) :
    B.IsSpatiallyKappaNoncollapsed κ := by
  intro hB
  apply noncollapsed_of_smaller_volume_bounds B
  intro b hb hbr
  obtain ⟨c, hbc, hcr⟩ := exists_between hbr
  have hwindow : Icc (time : ℝ) time ⊆ D.carrier := by
    simpa only [Icc_self, singleton_subset_iff] using time.property
  have hcurv : ∀ s ∈ Icc (time : ℝ) time, ∀ y ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S s y ≤ 1 := by
    intro s hs
    simpa only [FlowMetricBall.IsSpatiallyRmControlled, le_antisymm hs.2 hs.1] using hB
  filter_upwards [small_comparison_tolerances hb hbc hcr] with δ hδ
  obtain ⟨hpos, hhalf, hcapture, hthreshold⟩ := hδ
  have hcompare := hconv.smaller_ball_comparison hcomplete B le_rfl hwindow hcurv
    hb hbc hcr hpos hhalf hcapture hthreshold
  obtain ⟨i, ⟨τ, ht, Bi, hrad, _, hbound, hvolume⟩, hκ⟩ :=
    (hcompare.and (hseq b hb hbr)).exists
  have hBi : Bi.IsSpatiallyRmControlled := by
    simpa only [FlowMetricBall.IsSpatiallyRmControlled, ht, hrad] using
      hbound time (right_mem_Icc.mpr le_rfl)
  exact smaller_volume_bound_of_control B hrad (hκ τ ht Bi hrad.le hBi) hvolume

/-- If the approximating flows satisfy the single-time estimate up to expanding
radii, the limit satisfies that estimate with the same κ on every finite scale. -/
theorem ConvergesOn.spatiallyKappaNoncollapsedBelowScale_of_tendsto_radii
    (hconv : ConvergesOn F S)
    (hcomplete : ∀ t ∈ D.carrier, RiemannianMetricComplete (S.base.metric t))
    (hf : StrictMono f) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop) {κ : ℝ}
    (hseq : ∀ i, SpatiallyKappaNoncollapsedBelowScale (X.term i).S κ (radii i))
    {ρ : ℝ} (hρ : 0 < ρ) : SpatiallyKappaNoncollapsedBelowScale S κ ρ := by
  refine ⟨hρ, fun time B _ => ?_⟩
  apply hconv.isSpatiallyKappaNoncollapsed_of_smaller_scales (hcomplete time time.property) B
  intro b hb _
  filter_upwards [(hradii.comp hf.tendsto_atTop).eventually_ge_atTop b] with i hi
  exact fun τ _ Bi hBi => (hseq (f i)).2 τ Bi (hBi.trans hi)

end Limit

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
