/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic
/-! # Tails of the independent metric variance
The tail `metricVarianceTail μ R` is the contribution to the independent metric variance
`∫∫ d² dμ dμ` of the pairs at distance greater than `R`. For every radius `R` the variance of a
probability measure is bounded by the variance of a second one, `4R` times their transport cost
and the tail beyond `R`:

`Var(μ) ≤ Var(ν) + 4 R · W₁(μ, ν) + ∫∫_{d > R} d² dμ dμ`,

and likewise with the changing-space distance `GW₁`. Hence `GW₁` convergence with uniformly
small tails implies convergence of variances. Uniform `k`-th moment bounds, `k > 2`, make the
tails uniformly small, and a Gaussian weight controls the fourth power of the distance.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory

/-- The contribution to the independent metric variance of pairs at distance greater than
`R`. -/
noncomputable def metricVarianceTail {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (R : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (if (R : ℝ≥0∞) < edist x y then edist x y ^ 2 else 0) ∂μ ∂μ

/-- The truncated squared distance is measurable on a product. -/
private theorem measurable_tail_integrand {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (R : ℝ≥0) :
    Measurable (fun p : X × X =>
      if (R : ℝ≥0∞) < edist p.1 p.2 then edist p.1 p.2 ^ 2 else 0) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_edist)
    (measurable_edist.pow_const 2) measurable_const

/-- An iterated integral against a pushforward is an integral on the product of the source
measure with itself. -/
private theorem lintegral_lintegral_map_eq_lintegral_prod {A X : Type*} [MeasurableSpace A]
    [MeasurableSpace X] (q : Measure A) [SFinite q] {g : A → X} (hg : Measurable g)
    {f : X × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂(q.map g) ∂(q.map g) = ∫⁻ z, f (g z.1, g z.2) ∂(q.prod q) := by
  rw [lintegral_prod (fun z : A × A => f (g z.1, g z.2))
      (hf.comp (hg.prodMap hg)).aemeasurable,
    lintegral_map hf.lintegral_prod_right' hg]
  congr 1
  funext a
  exact lintegral_map (hf.comp measurable_prodMk_left) hg

/-- With a coupling at hand, the squared-distance difference splits into a bounded part,
controlled by the coupling cost, and the tail beyond `R`. -/
private theorem sq_le_sq_add_mul_add_tail (u v a : ℝ≥0∞) (R : ℝ≥0) (h : u ≤ v + a) :
    u ^ 2 ≤ v ^ 2 + 2 * R * a + (if (R : ℝ≥0∞) < u then u ^ 2 else 0) := by
  by_cases hu : (R : ℝ≥0∞) < u
  · rw [ite_eq_left hu]
    exact le_add_self
  rw [ite_eq_right hu, add_zero]
  rw [not_lt] at hu
  by_cases hv : (R : ℝ≥0∞) < v
  · exact (pow_le_pow_left₀ zero_le (hu.trans hv.le) 2).trans (le_add_right le_rfl)
  rw [not_lt] at hv
  calc
    u ^ 2 = u * u := sq u
    _ ≤ u * (v + a) := by gcongr
    _ = u * v + u * a := mul_add u v a
    _ ≤ (v + a) * v + R * a := by gcongr
    _ = v ^ 2 + a * v + R * a := by ring
    _ ≤ v ^ 2 + a * R + R * a := by gcongr
    _ = v ^ 2 + 2 * R * a := by ring


/-- A coupling bounds the variance of its first marginal by the variance of its second,
`4R` times the coupling cost, and the tail of the first marginal beyond `R`. -/
theorem metricVariance_self_le_add_coupling_cost {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (μ ν : ProbabilityMeasure Z) {q : Measure (Z × Z)}
    (hq : q.IsCoupling (μ : Measure Z) (ν : Measure Z)) (R : ℝ≥0) :
    metricVariance (μ : Measure Z) μ ≤ metricVariance (ν : Measure Z) ν +
      4 * R * ∫⁻ p, edist p.1 p.2 ∂q + metricVarianceTail (μ : Measure Z) R := by
  let := hq.isProbabilityMeasure
  let c : Z × Z → ℝ≥0∞ := fun p => edist p.1 p.2
  have hc : Measurable c := measurable_edist
  have hsq : Measurable (fun p : Z × Z => edist p.1 p.2 ^ 2) := measurable_edist.pow_const 2
  have hμ : metricVariance (μ : Measure Z) μ =
      ∫⁻ z, edist z.1.1 z.2.1 ^ 2 ∂(q.prod q) := by
    rw [← hq.fst_eq]
    exact lintegral_lintegral_map_eq_lintegral_prod q measurable_fst hsq
  have hν : metricVariance (ν : Measure Z) ν =
      ∫⁻ z, edist z.1.2 z.2.2 ^ 2 ∂(q.prod q) := by
    rw [← hq.snd_eq]
    exact lintegral_lintegral_map_eq_lintegral_prod q measurable_snd hsq
  have htail : metricVarianceTail (μ : Measure Z) R =
      ∫⁻ z, (if (R : ℝ≥0∞) < edist z.1.1 z.2.1 then edist z.1.1 z.2.1 ^ 2 else 0)
        ∂(q.prod q) := by
    rw [← hq.fst_eq]
    exact lintegral_lintegral_map_eq_lintegral_prod q measurable_fst
      (measurable_tail_integrand R)
  have hfst : ∫⁻ z, c z.1 ∂(q.prod q) = ∫⁻ p, c p ∂q := by
    rw [lintegral_prod (fun z : (Z × Z) × (Z × Z) => c z.1)
      (hc.comp measurable_fst).aemeasurable]
    simp
  have hsnd : ∫⁻ z, c z.2 ∂(q.prod q) = ∫⁻ p, c p ∂q := by
    rw [lintegral_prod (fun z : (Z × Z) × (Z × Z) => c z.2)
      (hc.comp measurable_snd).aemeasurable]
    simp
  have hA : Measurable (fun z : (Z × Z) × (Z × Z) => edist z.1.2 z.2.2 ^ 2) :=
    hsq.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  have hT : Measurable (fun z : (Z × Z) × (Z × Z) =>
      if (R : ℝ≥0∞) < edist z.1.1 z.2.1 then edist z.1.1 z.2.1 ^ 2 else 0) :=
    (measurable_tail_integrand R).comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hc1 : Measurable (fun z : (Z × Z) × (Z × Z) => c z.1) := hc.comp measurable_fst
  have hc2 : Measurable (fun z : (Z × Z) × (Z × Z) => c z.2) := hc.comp measurable_snd
  rw [hμ, hν, htail]
  calc
    _ ≤ ∫⁻ z, (edist z.1.2 z.2.2 ^ 2 + 2 * R * (c z.1 + c z.2) +
        (if (R : ℝ≥0∞) < edist z.1.1 z.2.1 then edist z.1.1 z.2.1 ^ 2 else 0))
        ∂(q.prod q) := by
      apply lintegral_mono
      intro z
      apply sq_le_sq_add_mul_add_tail
      calc
        edist z.1.1 z.2.1 ≤ edist z.1.1 z.1.2 + edist z.1.2 z.2.2 + edist z.2.2 z.2.1 :=
          edist_triangle4 _ _ _ _
        _ = edist z.1.2 z.2.2 + (c z.1 + c z.2) := by
          simp only [c, edist_comm z.2.2 z.2.1]
          ring
    _ = _ := by
      rw [lintegral_add_right _ hT, lintegral_add_left hA,
        lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hc1, hfst, hsnd]
      ring

/-- At radius zero the tail is the whole variance. -/
theorem metricVariance_le_metricVarianceTail_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    metricVariance μ μ ≤ metricVarianceTail μ 0 := by
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : ((0 : ℝ≥0) : ℝ≥0∞) < edist x y
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have h0 : edist x y = 0 := by
      simpa only [ENNReal.coe_zero, not_lt, nonpos_iff_eq_zero] using h
    simp [h0]

/-- Primal transport bounds variances up to the tail beyond any radius. -/
theorem metricVariance_self_le_add_wassersteinOnePrimal {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (μ ν : ProbabilityMeasure Z) (R : ℝ≥0) :
    metricVariance (μ : Measure Z) μ ≤ metricVariance (ν : Measure Z) ν +
      4 * R * wassersteinOnePrimal μ ν + metricVarianceTail (μ : Measure Z) R := by
  rcases eq_or_ne R 0 with rfl | hR
  · exact (metricVariance_le_metricVarianceTail_zero _).trans le_add_self
  have h0 : (4 * R : ℝ≥0∞) ≠ 0 := by simp [hR]
  have htop : (4 * R : ℝ≥0∞) ≠ ∞ := by finiteness
  simp only [wassersteinOnePrimal, ENNReal.mul_iInf_of_ne h0 htop, ENNReal.add_iInf,
    ENNReal.iInf_add]
  exact le_iInf fun q => le_iInf fun hq => metricVariance_self_le_add_coupling_cost μ ν hq R

/-- An isometric pushforward preserves the variance tail. -/
theorem metricVarianceTail_map_isometry {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) [SFinite μ] {f : X → Y} (hf : Isometry f) (R : ℝ≥0) :
    metricVarianceTail (μ.map f) R = metricVarianceTail μ R := by
  unfold metricVarianceTail
  rw [lintegral_map _ hf.continuous.measurable]
  · congr 1
    funext x
    rw [lintegral_map _ hf.continuous.measurable]
    · simp only [hf.edist_eq]
    · exact (measurable_tail_integrand R).comp measurable_prodMk_left
  · exact (measurable_tail_integrand R).lintegral_prod_right'

/-- Variance analogue of journal Lemma 4.3: changing-space transport bounds variances up
to the tail beyond any radius `R`. -/
theorem metricVariance_self_le_add_gromovWassersteinOne
    {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (R : ℝ≥0) :
    metricVariance (μ : Measure X) μ ≤ metricVariance (ν : Measure Y) ν +
      4 * R * gromovWassersteinOne μ ν + metricVarianceTail (μ : Measure X) R := by
  rcases eq_or_ne R 0 with rfl | hR
  · exact (metricVariance_le_metricVarianceTail_zero _).trans le_add_self
  have h0 : (4 * R : ℝ≥0∞) ≠ 0 := by simp [hR]
  have htop : (4 * R : ℝ≥0∞) ≠ ∞ := by finiteness
  simp only [gromovWassersteinOne, ENNReal.mul_iInf_of_ne h0 htop, ENNReal.add_iInf,
    ENNReal.iInf_add]
  apply le_iInf
  intro e
  have h := metricVariance_self_le_add_wassersteinOnePrimal (μ.map e.left) (ν.map e.right) R
  change metricVariance ((μ : Measure X).map e.left) ((μ : Measure X).map e.left) ≤
    metricVariance ((ν : Measure Y).map e.right) ((ν : Measure Y).map e.right) +
      4 * R * e.cost μ ν + metricVarianceTail ((μ : Measure X).map e.left) R at h
  rwa [metricVariance_map_isometry _ _ e.isometry_left,
    metricVariance_map_isometry _ _ e.isometry_right,
    metricVarianceTail_map_isometry _ e.isometry_left] at h

/-- Changing-space transport convergence with uniformly integrable squared distances
implies convergence of variances. -/
theorem tendsto_metricVariance_of_tendsto_gromovWassersteinOne
    {ι : Type*} {l : Filter ι} {X : ι → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ i, ProbabilityMeasure (X i)) (ν : ProbabilityMeasure Y)
    (hν : metricVariance (ν : Measure Y) ν ≠ ∞)
    (hGW : Tendsto (fun i => gromovWassersteinOne (μ i) ν) l (𝓝 0))
    (htail : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ≥0,
      (∀ᶠ i in l, metricVarianceTail (μ i : Measure (X i)) R ≤ η) ∧
      metricVarianceTail (ν : Measure Y) R ≤ η) :
    Tendsto (fun i => metricVariance (μ i : Measure (X i)) (μ i)) l
      (𝓝 (metricVariance (ν : Measure Y) ν)) := by
  rw [ENNReal.tendsto_nhds hν]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hRμ, hRν⟩ := htail (ε / 2) hε2
  have h4 : Tendsto (fun i => 4 * (R : ℝ≥0∞) * gromovWassersteinOne (μ i) ν) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hGW (Or.inr (by finiteness))
  have hsmall : ∀ᶠ i in l, 4 * (R : ℝ≥0∞) * gromovWassersteinOne (μ i) ν ≤ ε / 2 :=
    h4.eventually (Iic_mem_nhds hε2)
  filter_upwards [hRμ, hsmall] with i hti hgi
  constructor
  · apply tsub_le_iff_right.mpr
    have h := metricVariance_self_le_add_gromovWassersteinOne ν (μ i) R
    rw [gromovWassersteinOne_comm] at h
    calc
      metricVariance (ν : Measure Y) ν ≤ metricVariance (μ i : Measure (X i)) (μ i) +
          4 * R * gromovWassersteinOne (μ i) ν + metricVarianceTail (ν : Measure Y) R := h
      _ ≤ metricVariance (μ i : Measure (X i)) (μ i) + ε / 2 + ε / 2 := by gcongr
      _ = metricVariance (μ i : Measure (X i)) (μ i) + ε := by
        rw [add_assoc, ENNReal.add_halves]
  · calc
      metricVariance (μ i : Measure (X i)) (μ i) ≤ metricVariance (ν : Measure Y) ν +
          4 * R * gromovWassersteinOne (μ i) ν + metricVarianceTail (μ i : Measure (X i)) R :=
        metricVariance_self_le_add_gromovWassersteinOne (μ i) ν R
      _ ≤ metricVariance (ν : Measure Y) ν + ε / 2 + ε / 2 := by gcongr
      _ = metricVariance (ν : Measure Y) ν + ε := by rw [add_assoc, ENNReal.add_halves]


/-- The tail beyond `R`, weighted by `R ^ (k - 2)`, is bounded by the `k`-th moment. -/
theorem metricVarianceTail_mul_pow_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (R : ℝ≥0) {k : ℕ} (hk : 2 ≤ k) :
    metricVarianceTail μ R * (R : ℝ≥0∞) ^ (k - 2) ≤ ∫⁻ x, ∫⁻ y, edist x y ^ k ∂μ ∂μ := by
  unfold metricVarianceTail
  rw [← lintegral_mul_const' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← lintegral_mul_const' _ _ (by finiteness)]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : (R : ℝ≥0∞) < edist x y
  · rw [ite_eq_left h]
    calc
      edist x y ^ 2 * (R : ℝ≥0∞) ^ (k - 2) ≤ edist x y ^ 2 * edist x y ^ (k - 2) := by
        gcongr
      _ = edist x y ^ k := by
        rw [← pow_add]
        congr 1
        omega
  · rw [ite_eq_right h, zero_mul]
    exact zero_le

/-- A uniform bound on `k`-th moments, `k > 2`, makes variance tails uniformly small. -/
theorem exists_metricVarianceTail_le_of_moment_le {k : ℕ} (hk : 2 < k) {K : ℝ≥0∞}
    (hK : K ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X),
      ∫⁻ x, ∫⁻ y, edist x y ^ k ∂μ ∂μ ≤ K → metricVarianceTail μ R ≤ η := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (k - 2)) atTop (𝓝 ∞) := by
    have h := ((ENNReal.continuous_pow (k - 2)).tendsto ∞).comp ENNReal.tendsto_nat_nhds_top
    rwa [ENNReal.top_pow (by omega)] at h
  have hlim : Tendsto (fun n : ℕ => K / (n : ℝ≥0∞) ^ (k - 2)) atTop (𝓝 0) := by
    simpa only [ENNReal.div_top] using ENNReal.Tendsto.const_div hpow (Or.inr hK)
  obtain ⟨n, hn, hn1⟩ :=
    ((hlim.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
  refine ⟨n, fun {X} _ _ μ hμ => ?_⟩
  have hR : ((n : ℝ≥0) : ℝ≥0∞) = (n : ℝ≥0∞) := ENNReal.coe_natCast n
  have hb0 : (n : ℝ≥0∞) ^ (k - 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hbt : (n : ℝ≥0∞) ^ (k - 2) ≠ ∞ := by finiteness
  have h := (metricVarianceTail_mul_pow_le μ n hk.le).trans hμ
  rw [hR, ← ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)] at h
  exact h.trans hn.le

/-- The fourth power of a distance is controlled by a Gaussian weight. -/
theorem edist_pow_four_le_gaussian {X : Type*} [PseudoMetricSpace X] {C : ℝ≥0} (hC : 0 < C)
    (x y : X) :
    edist x y ^ 4 ≤ ENNReal.ofReal (2 * (C : ℝ) ^ 2) *
      ENNReal.ofReal (Real.exp (dist x y ^ 2 / C)) := by
  have hC' : (0 : ℝ) < C := hC
  set d := dist x y with hd
  have hd0 : 0 ≤ d := dist_nonneg
  set z := d ^ 2 / C with hz
  have hz0 : 0 ≤ z := by positivity
  have hquad := Real.quadratic_le_exp_of_nonneg hz0
  have hzsq : z ^ 2 ≤ 2 * Real.exp z := by nlinarith
  have hd4 : d ^ 4 = (C : ℝ) ^ 2 * z ^ 2 := by
    rw [hz]
    field_simp
  rw [edist_dist, ← hd, ← ENNReal.ofReal_pow hd0, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hd4]
  nlinarith [sq_nonneg (C : ℝ)]

end MeasureTheory
