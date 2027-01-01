/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Tensor.BilinearForm.Coordinates
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Positive metric limits from integrable relative speed

Evaluate the metric velocity on fixed tangent vectors. Integrating its diagonal
estimate first compares every time with the initial metric. Integrating again,
now on arbitrary pairs in the initial units, controls the change after any time
by the remaining integral of the speed.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Set Filter MeasureTheory DifferentialGeometry
open scoped _root_.Topology Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bound for the actual time derivative of the metric on two fixed vectors.
The norms on the right are those of the evolving metric. -/
def HasRelativeMetricSpeedBound (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x), ∃ d : ℝ,
    HasDerivWithinAt (fun r => (g r).inner x v w) d (Ici 0) t ∧
      |d| ≤ a t * Real.sqrt ((g t).inner x v v) * Real.sqrt ((g t).inner x w w)

private theorem norm_sub_le_speed_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ ‖d‖ ≤ a u) :
    ‖f t - f s‖ ≤ ∫ u in s..t, a u := by
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u hu
    exact hd.continuousWithinAt.mono (fun v hv => hs.trans hv.1)
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u ⟨hu.1.le, hu.2.le⟩
    exact hd.differentiableWithinAt.mono (fun v hv => hs.trans hv.1.le)
  · exact Filter.Eventually.of_forall (fun u hu => by
      obtain ⟨d, hd, h⟩ := hder u ⟨hu.1.le, hu.2.le⟩
      rw [(hd.hasDerivAt (Ici_mem_nhds (hs.trans_lt hu.1))).deriv]
      exact h)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (ha.mono_set (fun u hu => hs.trans_lt hu.1))

private theorem abs_sub_le_speed_integral {f a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ |d| ≤ a u) :
    |f t - f s| ≤ ∫ u in s..t, a u :=
  norm_sub_le_speed_integral ha hs hst hder

/-- The zero-order speed integral bounds every squared length from below and above,
uniformly in time, point and vector. -/
theorem HasRelativeMetricSpeedBound.metric_equivalence
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace I x) :
    Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ (g t).inner x v v ∧
      (g t).inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  let f (r : ℝ) := (g r).inner x v v
  have hp (r) : 0 < f r := (g r).pos x v hv
  have hlog := abs_sub_le_speed_integral (f := fun r => Real.log (f r)) hi le_rfl ht (by
    intro r hr
    obtain ⟨d, hd, hb⟩ := h r hr.1 x v v
    refine ⟨d / f r, hd.log (hp r).ne', ?_⟩
    rw [abs_div, abs_of_pos (hp r), div_le_iff₀ (hp r)]
    simpa only [mul_assoc, Real.mul_self_sqrt (hp r).le, f] using hb)
  have htail := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  have hnonneg : 0 ≤ ∫ u in Ioi t, a u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => ha u (ht.trans hu.le))
  have hcmp : |Real.log (f t) - Real.log (f 0)| ≤ ∫ u in Ioi 0, a u :=
    hlog.trans (by linarith)
  rw [abs_le] at hcmp
  constructor
  · calc
      Real.exp (-(∫ u in Ioi 0, a u)) * (f 0) =
          Real.exp (-(∫ u in Ioi 0, a u) + Real.log (f 0)) := by
            rw [Real.exp_add, Real.exp_log (hp 0)]
      _ ≤ Real.exp (Real.log (f t)) := Real.exp_le_exp.mpr (by linarith [hcmp.1])
      _ = f t := Real.exp_log (hp t)
  · calc
      f t = Real.exp (Real.log (f t)) := (Real.exp_log (hp t)).symm
      _ ≤ Real.exp ((∫ u in Ioi 0, a u) + Real.log (f 0)) :=
        Real.exp_le_exp.mpr (by linarith [hcmp.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log (hp 0)]
-- End of HasRelativeMetricSpeedBound.metric_equivalence

private theorem sqrt_le_of_le_mul {A B C : ℝ} (hA : 0 ≤ A) (h : B ≤ A * C) :
    Real.sqrt B ≤ Real.sqrt A * Real.sqrt C := by
  rw [← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt h

/-- After comparison with the initial metric, the tail of the same scalar
speed envelope controls the change on every fixed pair of vectors. -/
theorem HasRelativeMetricSpeedBound.evaluation_tail
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : M) (v w : TangentSpace I x) :
    |(g t).inner x v w - (g s).inner x v w| ≤
      Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi s, a u) *
        Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w) := by
  let K := Real.exp (∫ u in Ioi 0, a u)
  let V := Real.sqrt ((g 0).inner x v v)
  let W := Real.sqrt ((g 0).inner x w w)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hspeed (u : ℝ) (hu : 0 ≤ u) :
      ∃ d, HasDerivWithinAt (fun r => (g r).inner x v w) d (Ici 0) u ∧
          |d| ≤ (K * V * W) * a u := by
    obtain ⟨d, hd, hb⟩ := h u hu x v w
    refine ⟨d, hd, hb.trans ?_⟩
    have hv := sqrt_le_of_le_mul hK (h.metric_equivalence hi ha hu x v).2
    have hw := sqrt_le_of_le_mul hK (h.metric_equivalence hi ha hu x w).2
    calc
      _ ≤ a u * (Real.sqrt K * V) * (Real.sqrt K * W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (ha u hu)) hw
          (Real.sqrt_nonneg _) (mul_nonneg (ha u hu) (mul_nonneg (Real.sqrt_nonneg _) hV))
      _ = a u * (Real.sqrt K * Real.sqrt K) * V * W := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]; ring
  have hd := abs_sub_le_speed_integral (f := fun r => (g r).inner x v w)
    (hi.const_mul (K * V * W)) hs hst (fun u hu => hspeed u (hs.trans hu.1))
  rw [intervalIntegral.integral_const_mul] at hd
  have he := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
    (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
  have hn : 0 ≤ ∫ u in Ioi t, a u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => ha u ((hs.trans hst).trans hu.le))
  calc
    _ ≤ (K * V * W) * (∫ u in Ioi s, a u) :=
      hd.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hK hV) hW))
    _ = _ := by dsimp [K, V, W]; ring
-- End of HasRelativeMetricSpeedBound.evaluation_tail

private theorem opNorm_le_of_relative_evaluation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B A : V →L[ℝ] V →L[ℝ] ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ v w : V, |B v w| ≤ k * Real.sqrt (A v v) * Real.sqrt (A w w)) :
    ‖B‖ ≤ k * ‖A‖ := by
  have hs (v : V) : Real.sqrt (A v v) ≤ Real.sqrt ‖A‖ * ‖v‖ := by
    have he := (le_abs_self (A v v)).trans (A.le_opNorm₂ v v)
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (norm_nonneg A)]
    exact Real.sqrt_le_sqrt (by nlinarith only [he])
  apply B.opNorm_le_bound₂ (mul_nonneg hk (norm_nonneg A))
  intro v w
  calc
    ‖B v w‖ ≤ k * Real.sqrt (A v v) * Real.sqrt (A w w) := h v w
    _ ≤ k * (Real.sqrt ‖A‖ * ‖v‖) * (Real.sqrt ‖A‖ * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hs v) hk) (hs w) (Real.sqrt_nonneg _)
        (mul_nonneg hk (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)))
    _ = k * (Real.sqrt ‖A‖ * Real.sqrt ‖A‖) * ‖v‖ * ‖w‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt (norm_nonneg A)]

private theorem exists_limit_from_tail {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (F : ℝ → V) (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ s ≥ 0, ∀ t ≥ s, ‖F t - F s‖ ≤ e s) : ∃ L, Tendsto F atTop (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine _root_.Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    (he.eventually_lt_const hε))
  refine ⟨F '' Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rcases le_total s t with hst | hts
  · rw [dist_comm, dist_eq_norm]
    exact (h s (hN s hs).1 t hst).trans_lt (hN s hs).2
  · rw [dist_eq_norm]
    exact (h t (hN t ht).1 s hts).trans_lt (hN t ht).2

private local instance fiberAddGroup (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance fiberNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance modelDualNormedAdd : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance modelBilinNormedAdd : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelBilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance fiberDualNormedAdd (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance fiberDualNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance fiberBilinNormedAdd (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
private local instance fiberBilinNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))

variable [FiniteDimensional ℝ E]

private local instance modelBilinComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] ℝ) :=
  FiniteDimensional.complete ℝ _
private local instance fiberBilinComplete (x : M) :
    CompleteSpace (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (CompleteSpace (E →L[ℝ] E →L[ℝ] ℝ))

private theorem limit_inner {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) (x : M) :
    ∃ L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      Tendsto (fun t => (g t).inner x) atTop (𝓝 L) := by
  let K := Real.exp (∫ u in Ioi 0, a u)
  have htail : Tendsto (fun s : ℝ => ∫ u in Ioi s, a u) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  apply exists_limit_from_tail (fun t => (g t).inner x)
    (fun s => (K * (∫ u in Ioi s, a u)) * ‖(g 0).inner x‖)
  · simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := K)).mul htail).mul_const ‖(g 0).inner x‖
  · intro s hs t hst
    apply opNorm_le_of_relative_evaluation _ ((g 0).inner x)
      (mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi
        (fun u hu => ha u (hs.trans hu.le))))
    intro v w
    exact h.evaluation_tail hi ha hs hst x v w

omit [FiniteDimensional ℝ E] in
private theorem limit_section_continuous
    (g : ℝ → SmoothRiemannianMetric I M)
    (L : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (θ : ℝ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hn : ∀ t ≥ 0, 0 ≤ θ t)
    (herr : ∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
      |L x v w - (g t).inner x v w| ≤ θ t * Real.sqrt ((g 0).inner x v v) *
        Real.sqrt ((g 0).inner x w w)) :
    Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (L x)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_section]
  let φ := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
  let τ := trivializationAt E (TangentSpace I) p
  let F (t : ℝ) (y : M) := (φ ⟨y, (g t).inner y⟩).2
  let G (y : M) := (φ ⟨y, L y⟩).2
  have hφ : p ∈ φ.baseSet := mem_baseSet_trivializationAt _ _ _
  have hτ : p ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc (t : ℝ) : ContinuousOn (F t) φ.baseSet := by
    apply ContinuousOn.snd
    apply φ.continuousOn.comp (g t).contMDiff.continuous.continuousOn
    exact fun y hy => φ.mem_source.mpr hy
  let C := ‖F 0 p‖ + 1
  have hC : ‖F 0 p‖ < C := by dsimp only [C]; linarith
  let U := φ.baseSet ∩ τ.baseSet ∩ {y | ‖F 0 y‖ < C}
  have hU : U ∈ 𝓝 p := inter_mem (inter_mem (φ.open_baseSet.mem_nhds hφ)
    (τ.open_baseSet.mem_nhds hτ)) (((hc 0).continuousAt (φ.open_baseSet.mem_nhds hφ)).norm
      |>.eventually_lt continuousAt_const hC)
  have hconv : TendstoUniformlyOn F G atTop U := by
    apply _root_.Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hsmall : Tendsto (fun t => θ t * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using hθ.mul_const C
    filter_upwards [eventually_ge_atTop (0 : ℝ), hsmall.eventually_lt_const hε] with t ht hsmall'
    intro y hy
    have hbound : ‖G y - F t y‖ ≤ θ t * ‖F 0 y‖ := by
      apply opNorm_le_of_relative_evaluation _ (F 0 y) (hn t ht)
      intro v w
      change |G y v w - F t y v w| ≤ _
      simpa only [F, G, φ, BilinearForm.trivializationAt_apply p hy.1.2] using
        herr t ht y (τ.symmL ℝ y v) (τ.symmL ℝ y w)
    rw [dist_eq_norm]
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_left hy.2.le (hn t ht)).trans_lt hsmall')
  exact (hconv.continuousOn (Filter.Eventually.frequently <| Filter.Eventually.of_forall
    (fun t => (hc t).mono (fun _ hy => hy.1.1)))).continuousAt hU

/-- Construct the limiting metric on the same tangent bundle. Its squared lengths
obey the same two-sided comparison with the initial metric. On initial unit
vectors the convergence is uniform over every point of the manifold. -/
theorem HasRelativeMetricSpeedBound.exists_continuous_metric_limit
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) :
    ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ L.inner x v v ∧
          L.inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v) ∧
      (∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
        |(g t).inner x v w - L.inner x v w| ≤
          Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi t, a u) *
            Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w)) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v w : TangentSpace I x),
        (g 0).inner x v v ≤ 1 → (g 0).inner x w w ≤ 1 →
          |(g t).inner x v w - L.inner x v w| < ε) := by
  choose L hlim using limit_inner h hi ha
  have hev (x : M) (v w : TangentSpace I x) :
      Tendsto (fun t => (g t).inner x v w) atTop (𝓝 (L x v w)) :=
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      ((ContinuousLinearMap.apply ℝ (TangentSpace I x →L[ℝ] ℝ) v).continuous.tendsto _)).comp
      (hlim x)
  let θ (t : ℝ) := Real.exp (∫ u in Ioi 0, a u) * (∫ u in Ioi t, a u)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have htail : Tendsto (fun t : ℝ => ∫ u in Ioi t, a u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    simpa only [θ, mul_zero] using
      (tendsto_const_nhds (x := Real.exp (∫ u in Ioi 0, a u))).mul htail
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ θ t :=
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi
      (fun u hu => ha u (ht.trans hu.le)))
  have heqv (x : M) (v : TangentSpace I x) :
      Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ L x v v ∧
      L x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v := by
    constructor
    · exact ge_of_tendsto (hev x v v) ((eventually_ge_atTop (0 : ℝ)).mono
        (fun _ ht => (h.metric_equivalence hi ha ht x v).1))
    · exact le_of_tendsto (hev x v v) ((eventually_ge_atTop (0 : ℝ)).mono
        (fun _ ht => (h.metric_equivalence hi ha ht x v).2))
  have herr (s : ℝ) (hs : 0 ≤ s) (x : M) (v w : TangentSpace I x) :
      |L x v w - (g s).inner x v w| ≤ θ s * Real.sqrt ((g 0).inner x v v) *
        Real.sqrt ((g 0).inner x w w) := by
    apply le_of_tendsto (((hev x v w).sub_const ((g s).inner x v w)).abs)
    exact (eventually_ge_atTop s).mono (fun _ hst => h.evaluation_tail hi ha hs hst x v w)
  have hp (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < L x v v :=
    (mul_pos (Real.exp_pos _) ((g 0).pos x v hv)).trans_le (heqv x v).1
  let gLimit : Bundle.ContinuousRiemannianMetric E (TangentSpace I) :=
    { inner := L
      symm := fun x v w => tendsto_nhds_unique (hev x v w)
        ((hev x w v).congr (fun t => (g t).symm x w v))
      pos := hp
      isVonNBounded := fun x => DifferentialGeometry.Geometry.posDef_isVonNBounded
        (E := E) (L x) (hp x)
      continuous := limit_section_continuous g L θ hθ hn herr }
  refine ⟨gLimit, heqv, fun t ht x v w => ?_, fun ε hε => ?_⟩
  · rw [abs_sub_comm]
    exact herr t ht x v w
  · filter_upwards [hθ.eventually_lt_const hε, eventually_ge_atTop (0 : ℝ)] with t he ht
    intro x v w hv hw
    rw [abs_sub_comm]
    calc
      _ ≤ θ t * Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w) := herr t ht x v w
      _ ≤ θ t * 1 * 1 := by
        apply mul_le_mul _ (Real.sqrt_le_one.mpr hw) (Real.sqrt_nonneg _) (by simpa using hn t ht)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hv) (hn t ht)
      _ < ε := by simpa using he
-- End of HasRelativeMetricSpeedBound.exists_continuous_metric_limit

/-- An exponentially decaying relative speed gives a continuous limiting metric
on the fixed manifold, with an exponential bound for its distance on every pair. -/
theorem HasRelativeMetricSpeedBound.exists_limit_of_exponential
    {g : ℝ → SmoothRiemannianMetric I M} {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k)
    (h : HasRelativeMetricSpeedBound g (fun t => C * Real.exp (-k * t))) :
    ∃ L : Bundle.ContinuousRiemannianMetric E (TangentSpace I),
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(C / k)) * (g 0).inner x v v ≤ L.inner x v v ∧
          L.inner x v v ≤ Real.exp (C / k) * (g 0).inner x v v) ∧
      (∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x),
        |(g t).inner x v w - L.inner x v w| ≤
          Real.exp (C / k) * (C / k * Real.exp (-k * t)) *
            Real.sqrt ((g 0).inner x v v) * Real.sqrt ((g 0).inner x w w)) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0).const_mul C
  obtain ⟨L, he, ht, _⟩ := h.exists_continuous_metric_limit hi
    (fun t _ => mul_nonneg hC (Real.exp_pos _).le)
  have hint (t : ℝ) : (∫ u in Ioi t, C * Real.exp (-k * u)) = C / k * Real.exp (-k * t) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk)]
    ring
  have h0 : (∫ u in Ioi 0, C * Real.exp (-k * u)) = C / k := by simpa using hint 0
  exact ⟨L, by simpa only [h0] using he, by simpa only [h0, hint] using ht⟩
-- End of HasRelativeMetricSpeedBound.exists_limit_of_exponential

section Chart

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integrating a uniform bound on the genuine time derivative constructs the
uniform limit of a coordinate quantity and bounds its error by the tail integral. -/
theorem exists_uniform_limit_of_integrable_speed {U : Set X} (F : ℝ → X → V) (b : ℝ → ℝ)
    (hi : IntegrableOn b (Ioi 0)) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hd : ∀ t ≥ 0, ∀ x ∈ U, ∃ d,
      HasDerivWithinAt (fun r => F r x) d (Ici 0) t ∧ ‖d‖ ≤ b t) :
    ∃ L : X → V, TendstoUniformlyOn F L atTop U ∧
      ∀ t ≥ 0, ∀ x ∈ U, ‖F t x - L x‖ ≤ ∫ r in Ioi t, b r := by
  have htail : Tendsto (fun s : ℝ => ∫ r in Ioi s, b r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hinc (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (hst : s ≤ t) (x : X) (hx : x ∈ U) :
      ‖F t x - F s x‖ ≤ ∫ r in Ioi s, b r := by
    apply (norm_sub_le_speed_integral hi hs hst (fun r hr => hd r (hs.trans hr.1) x hx)).trans
    have hsum := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
      (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
    have hnonneg : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
      (fun r hr => hb r ((hs.trans hst).trans hr.le))
    linarith
  have hlim (x : X) : ∃ l, x ∈ U → Tendsto (fun t => F t x) atTop (𝓝 l) := by
    by_cases hx : x ∈ U
    · obtain ⟨l, hl⟩ := exists_limit_from_tail (fun t => F t x) _ htail
        (fun s hs t hst => hinc s hs t hst x hx)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose L hL using hlim
  have herr (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ U) :
      ‖F t x - L x‖ ≤ ∫ r in Ioi t, b r := by
    rw [norm_sub_rev]
    apply le_of_tendsto (((hL x hx).sub_const (F t x)).norm)
    exact (eventually_ge_atTop t).mono (fun s hs => hinc t ht s hs x hx)
  refine ⟨L, _root_.Metric.tendstoUniformlyOn_iff.mpr ?_, herr⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), htail.eventually_lt_const hε] with t ht he
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (herr t ht x hx).trans_lt he
-- End of exists_uniform_limit_of_integrable_speed

omit [FiniteDimensional ℝ E] in
/-- On an open chart, suppose that every spatial derivative of the coefficient
family has an integrable envelope for its time derivative. There is one smooth
limiting coefficient. Every spatial derivative is its actual derivative, and
its uniform error is bounded by that order's own remaining speed integral. -/
theorem exists_smooth_limit_of_chart_speeds {U : Set E} (hU : IsOpen U) (F : ℝ → E → V)
    (hF : ∀ t ≥ 0, ContDiffOn ℝ ∞ (F t) U) (b : ℕ → ℝ → ℝ)
    (hi : ∀ m, IntegrableOn (b m) (Ioi 0)) (hb : ∀ m t, 0 ≤ t → 0 ≤ b m t)
    (hd : ∀ m t, 0 ≤ t → ∀ x ∈ U, ∃ d,
      HasDerivWithinAt (fun r => iteratedFDeriv ℝ m (F r) x) d (Ici 0) t ∧ ‖d‖ ≤ b m t) :
    ∃ f : E → V, ContDiffOn ℝ ∞ f U ∧
      ∀ m, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F t)) (iteratedFDeriv ℝ m f)
        atTop U ∧ ∀ t ≥ 0, ∀ x ∈ U,
          ‖iteratedFDeriv ℝ m (F t) x - iteratedFDeriv ℝ m f x‖ ≤ ∫ r in Ioi t, b m r := by
  choose L hconv htail using fun m =>
    exists_uniform_limit_of_integrable_speed (U := U) (fun t => iteratedFDeriv ℝ m (F t))
      (b m) (hi m) (hb m) (hd m)
  let c (m : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V
  have hD (m : ℕ) (x : E) (hx : x ∈ U) : HasFDerivAt (L m) (c m (L (m + 1) x)) x := by
    have hsp (t : ℝ) (ht : 0 ≤ t) (y : E) (hy : y ∈ U) : HasFDerivAt (iteratedFDeriv ℝ m (F t))
        (c m (iteratedFDeriv ℝ (m + 1) (F t) y)) y :=
      (((hF t ht).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
    have hc := (c m).isometry.uniformContinuous.comp_tendstoUniformlyOn (hconv (m + 1))
    apply hasFDerivAt_of_tendstoUniformlyOnFilter
      (hc.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (hU.mem_nhds hx)))
      (eventually_of_mem (prod_mem_prod (Ici_mem_atTop (0 : ℝ)) (hU.mem_nhds hx))
        (fun ⟨t, y⟩ hy => hsp t hy.1 y hy.2)) (eventually_of_mem (hU.mem_nhds hx)
        (fun y hy => (hconv m).tendsto_at hy))
  let f := (continuousMultilinearCurryFin0 ℝ E V) ∘ L 0
  have heq (m : ℕ) : EqOn (L m) (iteratedFDeriv ℝ m f) U := by
    induction m with
    | zero =>
      intro x _
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E V).symm_apply_apply _).symm
    | succ m ih =>
      intro x hx
      have hloc : iteratedFDeriv ℝ m f =ᶠ[𝓝 x] L m := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (ih hy).symm
      have hder := (hD m x hx).congr_of_eventuallyEq hloc
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hder.fderiv]
      exact ((c m).symm_apply_apply _).symm
  have hdiff (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m f U) U := by
    apply DifferentiableOn.congr (fun x hx => (hD m x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [iteratedFDerivWithin_of_isOpen m hU hx]
    exact (heq m hx).symm
  refine ⟨f, (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    ⟨fun m _ => (hdiff m).continuousOn, fun m _ => hdiff m⟩, fun m => ?_⟩
  refine ⟨(hconv m).congr_right (heq m), fun t ht x hx => ?_⟩
  rw [← heq m hx]
  exact htail m t ht x hx
-- End of exists_smooth_limit_of_chart_speeds


end Chart

/-- The bilinear form in the fixed tangent trivialization over a coordinate chart. -/
def metricChartCoefficients (p : M)
    (G : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let x := (extChartAt I p).symm z
  ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p) ⟨x, G x⟩).2

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_metricChartCoefficients (g : SmoothRiemannianMetric I M) (p : M)
    {U : Set E} (hU : U ⊆ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (metricChartCoefficients p g.inner) U := by
  let φ := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
  have hs := (φ.contMDiffOn_section_baseSet_iff (IB := I) (n := ∞) (s := g.inner)).mp
    g.contMDiff.contMDiffOn
  apply ContMDiffOn.contDiffOn
  apply hs.comp ((contMDiffOn_extChartAt_symm p).mono hU)
  intro z hz
  have ht : (extChartAt I p).symm z ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hU hz)
  change (extChartAt I p).symm z ∈ φ.baseSet
  dsimp only [φ]
  rw [hom_trivializationAt (RingHom.id ℝ) p, Bundle.Trivialization.baseSet_continuousLinearMap]
  refine ⟨ht, ?_⟩
  rw [hom_trivializationAt (RingHom.id ℝ) p, Bundle.Trivialization.baseSet_continuousLinearMap]
  exact ⟨ht, Set.mem_univ _⟩

/-- Integrable relative metric speed and integrable speeds for every spatial
derivative in fixed charts yield one smooth positive metric on the same manifold.
The input charts are open neighborhoods in the model space, as on a manifold
without boundary. The coefficient of the limiting metric itself realizes every
chart limit, including the quantitative remainder at each order. -/
theorem HasRelativeMetricSpeedBound.exists_smooth_metric_limit
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) (U : M → Set E) (hU : ∀ p, IsOpen (U p))
    (hcenter : ∀ p, extChartAt I p p ∈ U p)
    (hdom : ∀ p, U p ⊆ (extChartAt I p).target) (b : M → ℕ → ℝ → ℝ)
    (hbi : ∀ p m, IntegrableOn (b p m) (Ioi 0)) (hbn : ∀ p m t, 0 ≤ t → 0 ≤ b p m t)
    (hbd : ∀ p m t, 0 ≤ t → ∀ z ∈ U p, ∃ d,
      HasDerivWithinAt (fun r => iteratedFDeriv ℝ m (metricChartCoefficients p (g r).inner) z)
        d (Ici 0) t ∧ ‖d‖ ≤ b p m t) :
    ∃ G : SmoothRiemannianMetric I M,
      (∀ (x : M) (v : TangentSpace I x),
        Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ G.inner x v v ∧
          G.inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v) ∧
      ∀ p m, TendstoUniformlyOn
        (fun t => iteratedFDeriv ℝ m (metricChartCoefficients p (g t).inner))
        (iteratedFDeriv ℝ m (metricChartCoefficients p G.inner)) atTop (U p) ∧
        ∀ t ≥ 0, ∀ z ∈ U p, ‖iteratedFDeriv ℝ m (metricChartCoefficients p (g t).inner) z -
          iteratedFDeriv ℝ m (metricChartCoefficients p G.inner) z‖ ≤ ∫ r in Ioi t, b p m r := by
  obtain ⟨L, he, herr, _⟩ := h.exists_continuous_metric_limit hi ha
  choose F hs hconv using fun p => exists_smooth_limit_of_chart_speeds (hU p)
    (fun t => metricChartCoefficients p (g t).inner)
    (fun t _ => contDiffOn_metricChartCoefficients (g t) p (hdom p))
    (b p) (hbi p) (hbn p) (hbd p)
  have hscalar (x : M) (v w : TangentSpace I x) :
      Tendsto (fun t => (g t).inner x v w) atTop (𝓝 (L.inner x v w)) := by
    let K := Real.exp (∫ u in Ioi 0, a u)
    have htail : Tendsto (fun s : ℝ => ∫ u in Ioi s, a u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have ht := (((tendsto_const_nhds (x := K)).mul htail).mul_const
      (Real.sqrt ((g 0).inner x v v))).mul_const (Real.sqrt ((g 0).inner x w w))
    rw [_root_.Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually_lt_const (by simpa using hε)]
      with t h0 ht'
    rw [Real.dist_eq]
    exact (herr t h0 x v w).trans_lt ht'
  have hsame (p : M) : EqOn (F p) (metricChartCoefficients p L.inner) (U p) := by
    intro z hz
    let x := (extChartAt I p).symm z
    let τ := trivializationAt E (TangentSpace I) p
    have hx : x ∈ τ.baseSet := by
      simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I p).map_target (hdom p hz)
    have hc := ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)).continuous.tendsto
      _).comp (((hconv p 0).1).tendsto_at hz)
    have hc' : Tendsto (fun t => metricChartCoefficients p (g t).inner z) atTop (𝓝 (F p z)) := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply, Function.comp_def] using hc
    ext v w
    have heval := (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _)).comp hc'
    apply tendsto_nhds_unique heval
    change Tendsto (fun t => metricChartCoefficients p (g t).inner z v w) atTop
      (𝓝 (metricChartCoefficients p L.inner z v w))
    simpa only [metricChartCoefficients, x, τ, BilinearForm.trivializationAt_apply p hx] using
      hscalar x (τ.symmL ℝ x v) (τ.symmL ℝ x w)
  have hreg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (L.inner x)) := by
    intro p
    rw [contMDiffAt_section]
    have hcomp := ((hs p).contDiffAt ((hU p).mem_nhds (hcenter p))).contMDiffAt.comp p
      (contMDiffAt_extChartAt (I := I) (x := p))
    apply (Filter.EventuallyEq.contMDiffAt_iff (f := (F p) ∘ extChartAt I p) ?_).mpr hcomp
    filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p),
      ((contMDiffAt_extChartAt (I := I) (x := p) (n := ∞)).continuousAt
        ((hU p).mem_nhds (hcenter p)))] with y hy hz
    rw [Function.comp_apply, hsame p hz]
    have hy' : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
    exact congrArg (fun q : M => ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p) ⟨q, L.inner q⟩).2)
      ((extChartAt I p).left_inv hy').symm
  let G : SmoothRiemannianMetric I M := { L with contMDiff := hreg }
  refine ⟨G, he, fun p m => ?_⟩
  have hjet : EqOn (iteratedFDeriv ℝ m (F p))
      (iteratedFDeriv ℝ m (metricChartCoefficients p G.inner)) (U p) := by
    intro z hz
    have hnear : F p =ᶠ[𝓝 z] metricChartCoefficients p G.inner :=
      eventually_of_mem ((hU p).mem_nhds hz) (fun _ hz' => hsame p hz')
    exact (hnear.iteratedFDeriv ℝ m).self_of_nhds
  exact ⟨((hconv p m).1).congr_right hjet, fun t ht z hz => by
    rw [← hjet hz]
    exact (hconv p m).2 t ht z hz⟩
-- End of HasRelativeMetricSpeedBound.exists_smooth_metric_limit

end RicciFlow.Geometry.Metric
