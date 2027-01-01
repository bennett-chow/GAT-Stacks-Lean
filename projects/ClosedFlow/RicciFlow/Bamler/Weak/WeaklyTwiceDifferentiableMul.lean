/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableMetricIndependence

/-! # Products of weakly twice differentiable functions (Bamler III, Prop. 4.7)

Source: arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.7 (`Prop_what_is_weakly_2_diff`):
"the fact that `u₁ ± u₂`, `u₁ u₂` are weakly twice differentiable is clear".

The product family is `v₁(rε) v₂(rε)` on the interior of a compact neighbourhood, where the
reparametrization `ε ↦ rε` makes `v₁, v₂` uniformly close to `u₁, u₂`, hence bounded, for all
`ε ∈ (0,1)`. The only geometric input is the named statement-only child
`HessianMulBoundStatement`, the pointwise product rule bound
`|∇²(ab)| ≤ |a| |∇²b| + |b| |∇²a| + 2 |∇a| |∇b|` for `C²` functions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (I M) in
/-- The product rule bound for the Hessian of a product of `C²` functions. Open. -/
def HessianMulBoundStatement [I.Boundaryless] : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (a b : M → ℝ) (U : Set M), IsOpen U →
    ContMDiffOn I 𝓘(ℝ) 2 a U → ContMDiffOn I 𝓘(ℝ) 2 b U → ∀ x ∈ U, ∀ Ca Cb : ℝ,
      0 ≤ Ca → 0 ≤ Cb →
      (∀ w : TangentSpace I x,
        |(show ℝ from mfderiv I 𝓘(ℝ) a x w)| ≤ Ca * Real.sqrt (g.inner x w w)) →
      (∀ w : TangentSpace I x,
        |(show ℝ from mfderiv I 𝓘(ℝ) b x w)| ≤ Cb * Real.sqrt (g.inner x w w)) →
      Real.sqrt (normSq0S g x 2 (hessTensorAt g (fun y => a y * b y) x)) ≤
        |a x| * Real.sqrt (normSq0S g x 2 (hessTensorAt g b x)) +
          |b x| * Real.sqrt (normSq0S g x 2 (hessTensorAt g a x)) + 2 * Ca * Cb

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Products of locally Lipschitz real functions are locally Lipschitz. -/
theorem locallyLipschitzOn_mul {s : Set E} {f h : E → ℝ} (hf : LocallyLipschitzOn s f)
    (hh : LocallyLipschitzOn s h) : LocallyLipschitzOn s (fun z => f z * h z) := by
  intro y hy
  obtain ⟨Kf, t₁, ht₁, hKf⟩ := hf hy
  obtain ⟨Kh, t₂, ht₂, hKh⟩ := hh hy
  set t := t₁ ∩ t₂ ∩ Metric.ball y 1
  have ht : t ∈ 𝓝[s] y :=
    inter_mem (inter_mem ht₁ ht₂) (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y one_pos))
  have hy₁ : y ∈ t₁ := mem_of_mem_nhdsWithin hy ht₁
  have hy₂ : y ∈ t₂ := mem_of_mem_nhdsWithin hy ht₂
  have hbd (φ : E → ℝ) (K : ℝ≥0) (t' : Set E) (hφ : LipschitzOnWith K φ t') (hyt : y ∈ t')
      (z : E) (hz : z ∈ t' ∩ Metric.ball y 1) : |φ z| ≤ |φ y| + K := by
    have h1 := hφ.dist_le_mul z hz.1 y hyt
    have h2 : dist z y < 1 := hz.2
    rw [Real.dist_eq] at h1
    have h3 : (K : ℝ) * dist z y ≤ K := by
      have := mul_le_mul_of_nonneg_left h2.le K.2
      simpa using this
    have := abs_sub_abs_le_abs_sub (φ z) (φ y)
    linarith
  set Bf := |f y| + Kf
  set Bh := |h y| + Kh
  have hBf : 0 ≤ Bf := by positivity
  have hBh : 0 ≤ Bh := by positivity
  refine ⟨⟨Bf * Kh + Bh * Kf, by positivity⟩, t, ht, LipschitzOnWith.of_dist_le_mul
    fun a ha b hb => ?_⟩
  have hfa := hbd f Kf t₁ hKf hy₁ a ⟨ha.1.1, ha.2⟩
  have hhb := hbd h Kh t₂ hKh hy₂ b ⟨hb.1.2, hb.2⟩
  have hdf := hKf.dist_le_mul a ha.1.1 b hb.1.1
  have hdh := hKh.dist_le_mul a ha.1.2 b hb.1.2
  rw [Real.dist_eq] at hdf hdh ⊢
  have hid : f a * h a - f b * h b = f a * (h a - h b) + h b * (f a - f b) := by ring
  have hd0 : 0 ≤ dist a b := dist_nonneg
  calc |f a * h a - f b * h b| ≤ |f a| * |h a - h b| + |h b| * |f a - f b| := by
        rw [hid]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ Bf * (Kh * dist a b) + Bh * (Kf * dist a b) := by
        gcongr
    _ = ((⟨Bf * Kh + Bh * Kf, by positivity⟩ : ℝ≥0) : ℝ) * dist a b := by
        change _ = (Bf * Kh + Bh * Kf) * dist a b
        ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Chartwise local Lipschitz continuity is preserved by products. -/
theorem ChartLocallyLipschitz.mul {u₁ u₂ : M → ℝ} (h₁ : ChartLocallyLipschitz I u₁)
    (h₂ : ChartLocallyLipschitz I u₂) : ChartLocallyLipschitz I (fun x => u₁ x * u₂ x) :=
  fun α => locallyLipschitzOn_mul (h₁ α) (h₂ α)

/-- Products, on a common open set and for a common metric: some smaller neighbourhood of each
point carries a product family. -/
theorem IsWeakC2Approximation.exists_mul [I.Boundaryless] (hHM : HessianMulBoundStatement I M)
    {g : SmoothRiemannianMetric I M} {U : Set M} (hU : IsOpen U) {u₁ u₂ : M → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) {v₁ v₂ : ℝ → M → ℝ} {C₁ C₂ : ℝ}
    (hA : IsWeakC2Approximation g U u₁ v₁ C₁) (hB : IsWeakC2Approximation g U u₂ v₂ C₂)
    {x : M} (hx : x ∈ U) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ (w : ℝ → M → ℝ) (C : ℝ),
      IsWeakC2Approximation g V (fun y => u₁ y * u₂ y) w C := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  have hKm : MeasurableSet K := hK.measurableSet
  obtain ⟨N₁, hN₁⟩ := hK.exists_bound_of_continuousOn hu₁.continuousOn
  obtain ⟨N₂, hN₂⟩ := hK.exists_bound_of_continuousOn hu₂.continuousOn
  set M₁ := max N₁ 0 + 1
  set M₂ := max N₂ 0 + 1
  have hM₁ : 1 ≤ M₁ := by simp [M₁]
  have hM₂ : 1 ≤ M₂ := by simp [M₂]
  have hu₁b : ∀ y ∈ K, |u₁ y| ≤ M₁ - 1 := fun y hy =>
    (Real.norm_eq_abs _ ▸ hN₁ y hy).trans (by simp [M₁])
  have hu₂b : ∀ y ∈ K, |u₂ y| ≤ M₂ - 1 := fun y hy =>
    (Real.norm_eq_abs _ ▸ hN₂ y hy).trans (by simp [M₂])
  -- a uniform window where the families are close to the limits
  have e₁ := Metric.tendstoUniformlyOn_iff.mp hA.tendstoUniformlyOn 1 one_pos
  have e₂ := Metric.tendstoUniformlyOn_iff.mp hB.tendstoUniformlyOn 1 one_pos
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (e₁.and e₂)
  set r := min δ 1
  have hr0 : 0 < r := lt_min hδ one_pos
  have hr (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : r * ε ∈ Ioo (0 : ℝ) 1 ∧ r * ε ∈ Ioo (0 : ℝ) δ := by
    have h1 : r * ε < r := by nlinarith [hε.1, hε.2]
    exact ⟨⟨mul_pos hr0 hε.1, h1.trans_le (min_le_right _ _)⟩,
      ⟨mul_pos hr0 hε.1, h1.trans_le (min_le_left _ _)⟩⟩
  have hvb₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y ∈ K, |v₁ (r * ε) y| ≤ M₁ := by
    intro ε hε y hy
    have h := ((hδsub (hr ε hε).2).1 y (hKU hy))
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (v₁ (r * ε) y) (u₁ y)
    rw [abs_sub_comm] at h
    linarith [hu₁b y hy]
  have hvb₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y ∈ K, |v₂ (r * ε) y| ≤ M₂ := by
    intro ε hε y hy
    have h := ((hδsub (hr ε hε).2).2 y (hKU hy))
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (v₂ (r * ε) y) (u₂ y)
    rw [abs_sub_comm] at h
    linarith [hu₂b y hy]
  have htr : Tendsto (fun ε : ℝ => r * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
      fun ε hε => mul_pos hr0 hε⟩
    have hc : Continuous fun ε : ℝ => r * ε := continuous_const.mul continuous_id
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hU₁ : TendstoUniformlyOn (fun ε => v₁ (r * ε)) u₁ (𝓝[>] 0) U :=
    fun s hs => htr.eventually (hA.tendstoUniformlyOn s hs)
  have hU₂ : TendstoUniformlyOn (fun ε => v₂ (r * ε)) u₂ (𝓝[>] 0) U :=
    fun s hs => htr.eventually (hB.tendstoUniformlyOn s hs)
  have hC₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, ContMDiffOn I 𝓘(ℝ) 2 (v₁ (r * ε)) U :=
    fun ε hε => hA.contMDiffOn _ (hr ε hε).1
  have hC₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, ContMDiffOn I 𝓘(ℝ) 2 (v₂ (r * ε)) U :=
    fun ε hε => hB.contMDiffOn _ (hr ε hε).1
  have hd (v : M → ℝ) (hv : ContMDiffOn I 𝓘(ℝ) 2 v U) (y : M) (hy : y ∈ U) :
      MDifferentiableAt I 𝓘(ℝ) v y :=
    (hv.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by norm_num)
  set D₁ := max C₁ 0
  set D₂ := max C₂ 0
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  have hD₂ : 0 ≤ D₂ := le_max_right _ _
  have hg₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U, ∀ w : TangentSpace I y,
      |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ (r * ε)) y w)| ≤ D₁ * Real.sqrt (g.inner y w w) :=
    fun ε hε y hy w => (hA.gradient_le _ (hr ε hε).1 y hy w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hg₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U, ∀ w : TangentSpace I y,
      |(show ℝ from mfderiv I 𝓘(ℝ) (v₂ (r * ε)) y w)| ≤ D₂ * Real.sqrt (g.inner y w w) :=
    fun ε hε y hy w => (hB.gradient_le _ (hr ε hε).1 y hy w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  set W := (riemannianVolumeMeasure I M g K).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hKfin : riemannianVolumeMeasure I M g K ≠ ⊤ :=
    (hK.measure_lt_top (μ := riemannianVolumeMeasure I M g)).ne
  set Cg := M₁ * D₂ + M₂ * D₁
  set Ch := M₁ * D₂ + M₂ * D₁ + 2 * D₁ * D₂ * W
  refine ⟨interior K, isOpen_interior, hxK, fun ε y => v₁ (r * ε) y * v₂ (r * ε) y,
    max Cg Ch, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ε hε => ((hC₁ ε hε).mul (hC₂ ε hε)).mono (interior_subset.trans hKU)
  · -- uniform convergence of the products
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hB0 : 0 < 2 * (M₁ + M₂) := by linarith
    have f₁ := Metric.tendstoUniformlyOn_iff.mp hU₁ (η / (2 * (M₁ + M₂))) (by positivity)
    have f₂ := Metric.tendstoUniformlyOn_iff.mp hU₂ (η / (2 * (M₁ + M₂))) (by positivity)
    filter_upwards [f₁, f₂, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε h₁ h₂ hε y hy
    have hyK := interior_subset hy
    have a₁ := h₁ y (hKU hyK)
    have a₂ := h₂ y (hKU hyK)
    rw [Real.dist_eq] at a₁ a₂ ⊢
    have hid : u₁ y * u₂ y - v₁ (r * ε) y * v₂ (r * ε) y =
        u₁ y * (u₂ y - v₂ (r * ε) y) + v₂ (r * ε) y * (u₁ y - v₁ (r * ε) y) := by ring
    have hb1 : |u₁ y| ≤ M₁ := (hu₁b y hyK).trans (by linarith)
    have hb2 := hvb₂ ε hε y hyK
    calc |u₁ y * u₂ y - v₁ (r * ε) y * v₂ (r * ε) y|
        ≤ |u₁ y| * |u₂ y - v₂ (r * ε) y| + |v₂ (r * ε) y| * |u₁ y - v₁ (r * ε) y| := by
          rw [hid]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ M₁ * (η / (2 * (M₁ + M₂))) + M₂ * (η / (2 * (M₁ + M₂))) := by
          gcongr
      _ = η / 2 := by field_simp
      _ < η := by linarith
  · -- a.e. convergence of gradients
    have h₁ := ae_restrict_of_ae_restrict_of_subset (interior_subset.trans hKU)
      hA.ae_tendsto_gradient
    have h₂ := ae_restrict_of_ae_restrict_of_subset (interior_subset.trans hKU)
      hB.ae_tendsto_gradient
    filter_upwards [h₁, h₂, ae_restrict_mem isOpen_interior.measurableSet] with y hy₁ hy₂ hy
    have hyU := hKU (interior_subset hy)
    refine ⟨hy₁.1.mul hy₂.1, ?_⟩
    rw [gradientFun_mul g hy₁.1 hy₂.1]
    have p₁ := (hU₁.tendsto_at hyU)
    have p₂ := (hU₂.tendsto_at hyU)
    refine ((p₁.smul (hy₂.2.comp htr)).add (p₂.smul (hy₁.2.comp htr))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (gradientFun_mul g (hd _ (hC₁ ε hε) y hyU) (hd _ (hC₂ ε hε) y hyU)).symm
  · -- gradient bound
    intro ε hε y hy w
    have hyK := interior_subset hy
    have hyU := hKU hyK
    have hprod := mvfderiv_mul (I := I) w (hd _ (hC₁ ε hε) y hyU) (hd _ (hC₂ ε hε) y hyU)
    have e : (show ℝ from mfderiv I 𝓘(ℝ) (fun z => v₁ (r * ε) z * v₂ (r * ε) z) y w) =
        v₁ (r * ε) y * (show ℝ from mfderiv I 𝓘(ℝ) (v₂ (r * ε)) y w) +
          (show ℝ from mfderiv I 𝓘(ℝ) (v₁ (r * ε)) y w) * v₂ (r * ε) y := hprod
    have hs := Real.sqrt_nonneg (g.inner y w w)
    calc |(show ℝ from mfderiv I 𝓘(ℝ) (fun z => v₁ (r * ε) z * v₂ (r * ε) z) y w)|
        ≤ |v₁ (r * ε) y| * |(show ℝ from mfderiv I 𝓘(ℝ) (v₂ (r * ε)) y w)| +
            |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ (r * ε)) y w)| * |v₂ (r * ε) y| := by
          rw [e]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ M₁ * (D₂ * Real.sqrt (g.inner y w w)) +
            (D₁ * Real.sqrt (g.inner y w w)) * M₂ := by
          gcongr
          · exact hvb₁ ε hε y hyK
          · exact hg₂ ε hε y hyU w
          · exact hg₁ ε hε y hyU w
          · exact hvb₂ ε hε y hyK
      _ = Cg * Real.sqrt (g.inner y w w) := by ring
      _ ≤ max Cg Ch * Real.sqrt (g.inner y w w) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  · -- Hessian bound
    intro ε hε
    set a := v₁ (r * ε)
    set b := v₂ (r * ε)
    have hM₁0 : 0 ≤ M₁ := by linarith
    have hM₂0 : 0 ≤ M₂ := by linarith
    have hDD : 0 ≤ 2 * D₁ * D₂ := mul_nonneg (mul_nonneg zero_le_two hD₁) hD₂
    have hpt : ∀ y ∈ K, ENNReal.ofReal (Real.sqrt
        (normSq0S g y 2 (hessTensorAt g (fun z => a z * b z) y))) ≤
        (ENNReal.ofReal M₁ * ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g b y))) +
          ENNReal.ofReal M₂ * ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g a y)))) +
          ENNReal.ofReal (2 * D₁ * D₂) := by
      intro y hy
      have hyU := hKU hy
      have h := hHM g a b U hU (hC₁ ε hε) (hC₂ ε hε) y hyU D₁ D₂ hD₁ hD₂
        (hg₁ ε hε y hyU) (hg₂ ε hε y hyU)
      have hHa := Real.sqrt_nonneg (normSq0S g y 2 (hessTensorAt g a y))
      have hHb := Real.sqrt_nonneg (normSq0S g y 2 (hessTensorAt g b y))
      rw [← ENNReal.ofReal_mul hM₁0, ← ENNReal.ofReal_mul hM₂0,
        ← ENNReal.ofReal_add (mul_nonneg hM₁0 hHb) (mul_nonneg hM₂0 hHa),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hM₁0 hHb) (mul_nonneg hM₂0 hHa)) hDD]
      exact ENNReal.ofReal_le_ofReal (h.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (hvb₁ ε hε y hy) hHb)
        (mul_le_mul_of_nonneg_right (hvb₂ ε hε y hy) hHa)) le_rfl))
    have hmeasA : AEMeasurable (fun y => ENNReal.ofReal M₁ *
        ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g b y))))
        ((riemannianVolumeMeasure I M g).restrict K) :=
      (((hessianNormContinuousOnStatement_holds g b U hU (hC₂ ε hε)).mono hKU).aemeasurable
        hKm).ennreal_ofReal.const_mul _
    have hIa : ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g a y)))
        ∂riemannianVolumeMeasure I M g ≤
        ENNReal.ofReal D₁ :=
      ((lintegral_mono_set hKU).trans (hA.hessian_lintegral_le _ (hr ε hε).1)).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hIb : ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g b y)))
        ∂riemannianVolumeMeasure I M g ≤
        ENNReal.ofReal D₂ :=
      ((lintegral_mono_set hKU).trans (hB.hessian_lintegral_le _ (hr ε hε).1)).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc ∫⁻ y in interior K, ENNReal.ofReal (Real.sqrt
          (normSq0S g y 2 (hessTensorAt g (fun z => a z * b z) y)))
          ∂riemannianVolumeMeasure I M g
        ≤ ∫⁻ y in K, ENNReal.ofReal (Real.sqrt
          (normSq0S g y 2 (hessTensorAt g (fun z => a z * b z) y)))
          ∂riemannianVolumeMeasure I M g := lintegral_mono_set interior_subset
      _ ≤ ∫⁻ y in K, ((ENNReal.ofReal M₁ *
            ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g b y))) +
            ENNReal.ofReal M₂ * ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g a y))))
            + ENNReal.ofReal (2 * D₁ * D₂)) ∂riemannianVolumeMeasure I M g :=
          setLIntegral_mono' hKm hpt
      _ = (ENNReal.ofReal M₁ * ∫⁻ y in K, ENNReal.ofReal
              (Real.sqrt (normSq0S g y 2 (hessTensorAt g b y))) ∂riemannianVolumeMeasure I M g +
            ENNReal.ofReal M₂ * ∫⁻ y in K, ENNReal.ofReal
              (Real.sqrt (normSq0S g y 2 (hessTensorAt g a y))) ∂riemannianVolumeMeasure I M g)
            + ENNReal.ofReal (2 * D₁ * D₂) * riemannianVolumeMeasure I M g K := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_left' hmeasA,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ (ENNReal.ofReal M₁ * ENNReal.ofReal D₂ + ENNReal.ofReal M₂ * ENNReal.ofReal D₁)
            + ENNReal.ofReal (2 * D₁ * D₂) * ENNReal.ofReal W := by
          rw [ENNReal.ofReal_toReal hKfin]
          gcongr
      _ = ENNReal.ofReal Ch := by
          rw [← ENNReal.ofReal_mul hM₁0, ← ENNReal.ofReal_mul hM₂0, ← ENNReal.ofReal_mul hDD,
            ← ENNReal.ofReal_add (mul_nonneg hM₁0 hD₂) (mul_nonneg hM₂0 hD₁),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hM₁0 hD₂) (mul_nonneg hM₂0 hD₁))
              (mul_nonneg hDD hW)]
      _ ≤ ENNReal.ofReal (max Cg Ch) := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Prop. 4.7, product clause**, over the Hessian product bound and metric independence. -/
theorem mulStatement_of [I.Boundaryless] (hHM : HessianMulBoundStatement I M)
    (hK5 : MetricIndependenceStatement I M) : MulStatement I M := by
  intro u₁ u₂ h₁ h₂
  refine ⟨h₁.continuous.mul h₂.continuous, h₁.locallyLipschitz.mul h₂.locallyLipschitz,
    fun x => ?_⟩
  obtain ⟨U₁, hU₁, hx₁, g, v₁, C₁, hA⟩ := h₁.exists_local x
  obtain ⟨U₂, hU₂, hx₂, v₂, C₂, hB⟩ := (hK5 u₂ h₂ g).exists_local x
  obtain ⟨V, hV, hxV, w, C, hW⟩ := IsWeakC2Approximation.exists_mul hHM (hU₁.inter hU₂)
    h₁.continuous h₂.continuous (hA.mono inter_subset_left) (hB.mono inter_subset_right)
    ⟨hx₁, hx₂⟩
  exact ⟨V, hV, hxV, g, w, C, hW⟩

end RicciFlow.Bamler.Weak
