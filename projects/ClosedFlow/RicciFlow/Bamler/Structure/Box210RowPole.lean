/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210RowPoleTools
import RicciFlow.Analysis.Heat.SmoothKernelContract
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-! # Approximating poles for the conjugate heat flow of a row (Bamler III, l.663–665)

`box210RowPole` proves `Box210RowPoleStatement` (`Box210RowFloor.lean`), so
`box210BoundsRowFloor_of_children box210RowPole` proves `Box210BoundsRowFloorStatement`.

Fix a row, `τ ∈ (0, T_i)`, and the times `-τ < -3τ/4 < -τ/2`. Write
`k(w, z) = K(w, -τ/2; z, -τ)` with `c₀ ≤ k ≤ C₀` on the compact `M × M`, and
`v(z) = ∫ k(·, z) dμ_{-τ/2}`, `φ = -log v`, `Φ(w) = ∫ φ dν_{w,-τ/2; -τ}`.

1. By the semigroup property `k(·, z) = ∫ K(·, -3τ/4; z, -τ) dν_{·,-τ/2; -3τ/4}`, and the Gaussian
   regularization law makes heat evolution of bounded data Lipschitz, so `k(·, z)` is
   `L₁`-Lipschitz uniformly in `z`; likewise `Φ` is `L₂`-Lipschitz.
2. `Var(μ_t) → 0` (`variance_tendsto`) gives poles `(y, t)`, `t` close to `0`, with
   `d_{W_1}(μ_t, δ_y) ≤ ε'`, hence `d_{W_1}(μ_{-τ/2}, ν_{y,t; -τ/2}) ≤ ε'`.
3. `K(y, t; z, -τ) = ∫ k(·, z) dν_{y,t;-τ/2}` is within `L₁ ε'` of `v(z)` and `≥ c₀`, so
   `-log K(y,t; ·, -τ) ≥ φ - L₁ ε'/c₀`, while `∫ φ dν_{y,t;-τ} = ∫ Φ dν_{y,t;-τ/2}` is within
   `L₂ ε'` of `∫ Φ dμ_{-τ/2} = ∫ φ dμ_{-τ}`. Since `t + τ ≤ τ`, the normalisation only helps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

universe u

/-- A bounded measurable function is integrable against a probability measure. -/
theorem integrable_of_mem_Icc {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f) {a b : ℝ}
    (hb : ∀ x, f x ∈ Icc a b) : Integrable f ν := by
  refine Integrable.mono' (integrable_const (|a| + |b|)) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := (hb x).1
  have h2 := (hb x).2
  constructor <;> linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, le_abs_self b]

/-- Integration against a composite kernel of a metric flow. -/
theorem integral_kernel_comp {I : Set ℝ} (F : MetricFlow.{u} I) (a r t : I) (har : a ≤ r)
    (hrt : r ≤ t) (x : F.Slice t) {φ : F.Slice a → ℝ}
    (hφ : Integrable φ (F.kernel a t (har.trans hrt) x)) :
    ∫ y, φ y ∂F.kernel a t (har.trans hrt) x =
      ∫ w, ∫ y, φ y ∂F.kernel a r har w ∂F.kernel r t hrt x := by
  rw [← F.kernel_comp a r t har hrt] at hφ ⊢
  exact Kernel.integral_comp hφ

/-- Integration against an earlier measure of a conjugate heat flow. -/
theorem integral_conjugate_reproduction {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) {φ : F.Slice s → ℝ}
    (hφ : Integrable φ (μ.probability s : Measure (F.Slice s))) :
    ∫ y, φ y ∂(μ.probability s : Measure (F.Slice s)) =
      ∫ w, ∫ y, φ y ∂F.kernel s t hst w ∂(μ.probability t : Measure (F.Slice t)) := by
  have hc : (F.kernel s t hst ∘ₖ Kernel.const Unit (μ.probability t : Measure (F.Slice t))) () =
      (μ.probability s : Measure (F.Slice s)) := by
    rw [Kernel.comp_apply, Kernel.const_apply, μ.reproduction s t hst]
  rw [← hc] at hφ ⊢
  rw [Kernel.integral_comp hφ, Kernel.const_apply]

/-- `log a ≤ log b + d / c` when `a - b ≤ d` and `0 < c ≤ b`. -/
theorem log_le_log_add_of_sub_le {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b)
    (hd : 0 ≤ d) (h : a - b ≤ d) : Real.log a ≤ Real.log b + d / c := by
  have hb : 0 < b := hc.trans_le hcb
  have h1 : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 : a / b - 1 ≤ d / c := by
    rw [div_sub_one hb.ne']
    calc (a - b) / b ≤ d / b := div_le_div_of_nonneg_right h hb.le
      _ ≤ d / c := div_le_div_of_nonneg_left hd hc hcb
  linarith

variable {n : ℕ} [NeZero n]

/-- Integration against a kernel row of a `SmoothSeq` row, through the kernel density. -/
theorem rowKernel_integral_eq (S : SmoothSeq n) (i : ℕ) (s t : limitTimes (S.T i))
    (hst : (s : ℝ) < t) (w : S.M i) (φ : S.M i → ℝ) :
    ∫ x, φ x ∂((S.rowFlow i).kernel s t hst.le w) =
      ∫ x, S.K i w t x s * φ x ∂sliceVolume (S.g i) s := by
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have hK : IsEvolvingHeatKernel (S.g i) s t (S.K i) :=
    S.isKernel i s t hst ((limitTimes_ordConnected _).out s.2 t.2)
  have hcont : Continuous fun x => S.K i w t x s :=
    (continuous_of_kernelSmoothOn hK.smooth le_rfl hst le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hk : ((S.rowFlow i).kernel s t hst.le w : Measure (S.M i)) =
      conjugateKernelMeasure (S.g i) (S.K i) t w s :=
    metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T i)) (S.isRicciFlowOn i)
      (S.isKernel i) hst.le w
  have e1 := hk.trans (conjugateKernelMeasure_of_lt _ _ hst w)
  have h2 := integral_withDensity_eq_integral_toReal_smul (μ := sliceVolume (S.g i) s)
    hcont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ
  refine (congrArg (fun m : Measure ((S.rowFlow i).Slice s) => ∫ x, φ x ∂m) e1).trans
    (h2.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hK.positive _ _ le_rfl hst le_rfl _ _).le]

/-- The semigroup property of a row kernel, read against a kernel row. -/
theorem rowKernel_eq_integral (S : SmoothSeq n) (i : ℕ) (a r t : limitTimes (S.T i))
    (har : (a : ℝ) < r) (hrt : (r : ℝ) < t) (w z : S.M i) :
    S.K i w t z a = ∫ x, S.K i x r z a ∂((S.rowFlow i).kernel r t hrt.le w) := by
  refine ((S.isKernel i a t (har.trans hrt)
    ((limitTimes_ordConnected _).out a.2 t.2)).composition a r t le_rfl har hrt le_rfl w z).trans ?_
  exact (rowKernel_integral_eq S i r t hrt w fun x => S.K i x r z a).symm

/-- **Approximating poles for the conjugate heat flow of a row** (Bamler III, l.663–665;
`Box210RowPoleStatement`). -/
theorem box210RowPole : Box210RowPoleStatement := by
  intro n _ S i τ hτ hτT b ε hb hε
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have hmem : ∀ r : ℝ, r < 0 → -τ ≤ r → r ∈ limitTimes (S.T i) := fun r hr h =>
    ⟨hr, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hτT⟩
  let s₃ : limitTimes (S.T i) := ⟨-τ, hmem _ (by linarith) le_rfl⟩
  let s₂ : limitTimes (S.T i) := ⟨-(3 * τ / 4), hmem _ (by linarith) (by linarith)⟩
  let s₁ : limitTimes (S.T i) := ⟨-(τ / 2), hmem _ (by linarith) (by linarith)⟩
  have h32 : (s₃ : ℝ) < s₂ := show -τ < -(3 * τ / 4) by linarith
  have h21 : (s₂ : ℝ) < s₁ := show -(3 * τ / 4) < -(τ / 2) by linarith
  have h31 : (s₃ : ℝ) < s₁ := h32.trans h21
  have hK1 : IsEvolvingHeatKernel (S.g i) (-τ) (-(τ / 2)) (S.K i) :=
    S.isKernel i _ _ h31 ((limitTimes_ordConnected _).out s₃.2 s₁.2)
  have hk : Continuous fun q : S.M i × S.M i => S.K i q.1 (-(τ / 2)) q.2 (-τ) :=
    continuous_of_kernelSmoothOn hK1.smooth le_rfl h31 le_rfl
  have hu : Continuous fun q : S.M i × S.M i => S.K i q.1 (-(3 * τ / 4)) q.2 (-τ) :=
    continuous_of_kernelSmoothOn hK1.smooth le_rfl h32 h21.le
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hk.continuousOn
  obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hk.continuousOn
  obtain ⟨p₂, -, hp₂⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
  set c₀ : ℝ := S.K i p₀.1 (-(τ / 2)) p₀.2 (-τ) with hc₀_def
  set C₀ : ℝ := S.K i p₁.1 (-(τ / 2)) p₁.2 (-τ) with hC₀_def
  set C₁ : ℝ := S.K i p₂.1 (-(3 * τ / 4)) p₂.2 (-τ) with hC₁_def
  have hc₀ : 0 < c₀ := hK1.positive _ _ le_rfl h31 le_rfl _ _
  have hkb : ∀ w z : S.M i, S.K i w (-(τ / 2)) z (-τ) ∈ Icc c₀ C₀ := fun w z =>
    ⟨isMinOn_iff.1 hp₀ (w, z) (mem_univ _), isMaxOn_iff.1 hp₁ (w, z) (mem_univ _)⟩
  have hc₀C₀ : c₀ ≤ C₀ := (hkb p₀.1 p₀.2).2
  set B₁ : ℝ≥0 := C₁.toNNReal + 1 with hB₁_def
  have hB₁ : (0 : ℝ≥0) < B₁ := by rw [hB₁_def]; positivity
  have hub : ∀ x z : S.M i, S.K i x (-(3 * τ / 4)) z (-τ) ∈ Icc 0 (0 + (B₁ : ℝ)) :=
    fun x z => ⟨(hK1.positive _ _ le_rfl h32 h21.le _ _).le, by
      have := isMaxOn_iff.1 hp₂ (x, z) (mem_univ _)
      rw [hB₁_def, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_one, zero_add]
      linarith [le_max_left C₁ 0]⟩
  -- the uniform Lipschitz bound of `k(·, z)` on the slice at `-τ/2`
  set L₁ : ℝ≥0 := B₁ * (gaussianSlope * (NNReal.sqrt (Real.toNNReal ((s₁ : ℝ) - s₂)))⁻¹)
    with hL₁
  have hlip1 : ∀ z : S.M i,
      LipschitzWith L₁ (fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ)) := by
    intro z
    have hmz : Measurable fun x : (S.rowFlow i).Slice s₂ => S.K i x (-(3 * τ / 4)) z (-τ) :=
      (hu.comp (continuous_id.prodMk continuous_const)).measurable
    have h := lipschitzWith_heat_of_mem_Icc (S.rowFlow i) s₂ s₁ h21 hB₁ _ hmz fun x => hub x z
    have heq : (fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ)) =
        fun w => ∫ x, S.K i x (-(3 * τ / 4)) z (-τ) ∂(S.rowFlow i).kernel s₂ s₁ h21.le w :=
      funext fun w => rowKernel_eq_integral S i s₃ s₂ s₁ h32 h21 w z
    rw [heq]
    exact h
  have hkm : ∀ z : S.M i,
      Measurable fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ) := fun z =>
    (hk.comp (continuous_id.prodMk continuous_const)).measurable
  -- the density `v` of `μ_{-τ}` and `φ = -log v`
  set v : S.M i → ℝ := fun z => ∫ w, S.K i w (-(τ / 2)) z (-τ)
    ∂((S.μ i).probability s₁ : Measure ((S.rowFlow i).Slice s₁)) with hv_def
  have hvb : ∀ z, v z ∈ Icc c₀ C₀ := fun z =>
    integral_mem_Icc_of_mem_Icc _ (hkm z) fun w => hkb w z
  have hvc : Continuous (fun z : (S.rowFlow i).Slice s₃ => v z) := by
    change Continuous fun z : (S.rowFlow i).Slice s₃ => ∫ w, S.K i w (-(τ / 2)) z (-τ)
      ∂((S.μ i).probability s₁ : Measure ((S.rowFlow i).Slice s₁))
    refine continuous_of_dominated (bound := fun _ => C₀) (fun z => (hkm z).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun w => ?_) (integrable_const C₀)
      (Eventually.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (hc₀.trans_le (hkb w z).1)]
      exact (hkb w z).2
    · exact hk.comp (continuous_const.prodMk continuous_id)
  set φ : S.M i → ℝ := fun z => -Real.log (v z) with hφ_def
  have hφm : Measurable fun z : (S.rowFlow i).Slice s₃ => φ z :=
    (hvc.log fun z => (hc₀.trans_le (hvb z).1).ne').neg.measurable
  have hφb : ∀ z, φ z ∈ Icc (-Real.log C₀) (-Real.log c₀) := fun z =>
    ⟨neg_le_neg (Real.log_le_log (hc₀.trans_le (hvb z).1) (hvb z).2),
      neg_le_neg (Real.log_le_log hc₀ (hvb z).1)⟩
  set B₂ : ℝ≥0 := (Real.log C₀ - Real.log c₀).toNNReal + 1 with hB₂_def
  have hB₂ : (0 : ℝ≥0) < B₂ := by rw [hB₂_def]; positivity
  have hφb' : ∀ z, φ z ∈ Icc (-Real.log C₀) (-Real.log C₀ + (B₂ : ℝ)) := fun z => by
    refine ⟨(hφb z).1, ?_⟩
    rw [hB₂_def, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_one]
    linarith [(hφb z).2, le_max_left (Real.log C₀ - Real.log c₀) 0]
  set L₂ : ℝ≥0 := B₂ * (gaussianSlope * (NNReal.sqrt (Real.toNNReal ((s₁ : ℝ) - s₃)))⁻¹)
    with hL₂
  have hlip2 : LipschitzWith L₂ (fun w : (S.rowFlow i).Slice s₁ =>
      ∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) :=
    lipschitzWith_heat_of_mem_Icc (S.rowFlow i) s₃ s₁ h31 hB₂ _ hφm hφb'
  have hΦb : ∀ w, |∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w| ≤
      |Real.log C₀| + |Real.log c₀| := fun w => by
    have h := integral_mem_Icc_of_mem_Icc ((S.rowFlow i).kernel s₃ s₁ h31.le w) hφm hφb
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, neg_abs_le (Real.log C₀), le_abs_self (Real.log C₀),
      neg_abs_le (Real.log c₀), le_abs_self (Real.log c₀)]
  -- the error budget
  set A : ℝ := (L₁ : ℝ) / c₀ + L₂ with hA
  have hA0 : 0 ≤ A := add_nonneg (div_nonneg L₁.coe_nonneg hc₀.le) L₂.coe_nonneg
  set e : ℝ := ε / (A + 1) with he
  have he0 : 0 < e := div_pos hε (by linarith)
  have hAe : A * e ≤ ε := by
    rw [he, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  -- the pole
  set m : ℝ := max b (-(τ / 2)) with hm
  have hm0 : m < 0 := max_lt hb (by linarith)
  have hne : (comap Subtype.val (𝓝[<] (0 : ℝ)) : Filter (limitTimes (S.T i))).NeBot := by
    refine NeBot.comap_of_range_mem inferInstance ?_
    rw [Subtype.range_coe]
    exact mem_of_superset (Ioo_mem_nhdsLT (show -τ < 0 by linarith))
      fun r hr => hmem r hr.2 hr.1.le
  have hev1 := (S.variance_tendsto i).eventually
    (Iio_mem_nhds (show (0 : ℝ) < (e / 2) ^ 2 by positivity))
  have hev2 : ∀ᶠ t : limitTimes (S.T i) in comap Subtype.val (𝓝[<] (0 : ℝ)), m < (t : ℝ) :=
    mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsLT hm0)) fun t ht => ht.1
  obtain ⟨t, htV, htm⟩ := (hev1.and hev2).exists
  have : CompactSpace ((S.rowFlow i).Slice t) := RiemannianSlice.instCompactSpace (S.g i t)
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := (S.rowFlow i).Slice t)).isBounded
  obtain ⟨y, hy⟩ := exists_wassersteinOnePrimal_dirac_le_of_metricVariance_le
    ((S.μ i).probability t) (fun x y => hD (mem_univ x) (mem_univ y))
    (by positivity : 0 < e / 2) (le_of_lt htV)
  rw [show 2 * (e / 2) = e by ring] at hy
  have h1t : (s₁ : ℝ) < t := show -(τ / 2) < (t : ℝ) by linarith [le_max_right b (-(τ / 2))]
  have h3t : (s₃ : ℝ) < t := h31.trans h1t
  have heε : e ≤ ε := div_le_self hε.le (by linarith)
  refine ⟨t, y, by linarith [le_max_left b (-(τ / 2))], h3t,
    hy.trans (ENNReal.ofReal_le_ofReal heε), ?_⟩
  have hW : wassersteinOnePrimal ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) ≤ ENNReal.ofReal e :=
    wassersteinOnePrimal_conjugate_kernel_le_of_dirac (S.rowFlow i) (S.μ i) s₁ t h1t.le y hy
  have hcoe : ((S.rowFlow i).kernelProbability s₁ t h1t.le y : Measure _) =
      (S.rowFlow i).kernel s₁ t h1t.le y := rfl
  -- the kernel of the pole at `-τ`
  have hKt : IsEvolvingHeatKernel (S.g i) (-τ) t (S.K i) :=
    S.isKernel i _ _ h3t ((limitTimes_ordConnected _).out s₃.2 t.2)
  set Ky : S.M i → ℝ := fun z => S.K i y t z (-τ) with hKy
  have hKyc : Continuous Ky :=
    (continuous_of_kernelSmoothOn hKt.smooth le_rfl h3t le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hKy_eq : ∀ z, Ky z =
      ∫ w, S.K i w (-(τ / 2)) z (-τ) ∂(S.rowFlow i).kernel s₁ t h1t.le y :=
    fun z => rowKernel_eq_integral S i s₃ s₁ t h31 h1t y z
  have hKyb : ∀ z, Ky z ∈ Icc c₀ C₀ := fun z => by
    rw [hKy_eq]
    exact integral_mem_Icc_of_mem_Icc _ (hkm z) fun w => hkb w z
  have hKyv : ∀ z, Ky z - v z ≤ L₁ * e := fun z => by
    have h := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ (hlip1 z) (C := C₀)
      (fun w => by rw [abs_of_pos (hc₀.trans_le (hkb w z).1)]; exact (hkb w z).2) he0.le hW
    rw [hcoe] at h
    rw [hKy_eq]
    have h' := (abs_le.1 h).1
    change -(↑L₁ * e) ≤ v z - _ at h'
    linarith
  have hlog : ∀ z, φ z - L₁ * e / c₀ ≤ -Real.log (Ky z) := fun z => by
    have h := log_le_log_add_of_sub_le (hc₀.trans_le (hKyb z).1) hc₀ (hvb z).1
      (mul_nonneg L₁.coe_nonneg he0.le) (hKyv z)
    change -Real.log (v z) - L₁ * e / c₀ ≤ -Real.log (Ky z)
    linarith
  have hlKym : Measurable fun z : (S.rowFlow i).Slice s₃ => -Real.log (Ky z) :=
    (hKyc.log fun z => (hc₀.trans_le (hKyb z).1).ne').neg.measurable
  have hlKyb : ∀ z, -Real.log (Ky z) ∈ Icc (-Real.log C₀) (-Real.log c₀) := fun z =>
    ⟨neg_le_neg (Real.log_le_log (hc₀.trans_le (hKyb z).1) (hKyb z).2),
      neg_le_neg (Real.log_le_log hc₀ (hKyb z).1)⟩
  have hint3 : Integrable (fun z : (S.rowFlow i).Slice s₃ => φ z)
      ((S.rowFlow i).kernel s₃ t h3t.le y) := integrable_of_mem_Icc _ hφm hφb
  have hint3' : Integrable (fun z : (S.rowFlow i).Slice s₃ => -Real.log (Ky z))
      ((S.rowFlow i).kernel s₃ t h3t.le y) := integrable_of_mem_Icc _ hlKym hlKyb
  -- the entropies
  have hP0 : pointedNashEntropy (S.g i) (S.K i) (-τ) t y =
      -(∫ z, S.K i y t z (-τ) * Real.log (S.K i y t z (-τ)) ∂sliceVolume (S.g i) (-τ)) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) - (n : ℝ) / 2 := by
    simp only [pointedNashEntropy, finrank_euclideanSpace_fin]
  have hP1 : (∫ z, -Real.log (Ky z) ∂(S.rowFlow i).kernel s₃ t h3t.le y) =
      -(∫ z, S.K i y t z (-τ) * Real.log (S.K i y t z (-τ)) ∂sliceVolume (S.g i) (-τ)) := by
    have h := rowKernel_integral_eq S i s₃ t h3t y fun z => -Real.log (Ky z)
    refine h.trans ?_
    simp only [mul_neg]
    rw [integral_neg]
  have hR : S.rowNash i τ =
      (∫ z, φ z ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃))) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) - (n : ℝ) / 2 := by
    rw [SmoothSeq.rowNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, s₃.2, s₁.2⟩)]
    change (∫ z, (φ z - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃))) - (n : ℝ) / 2 = _
    rw [integral_sub (integrable_of_mem_Icc _ hφm hφb) (integrable_const _), integral_const]
    simp
  have h6 : (∫ z, φ z ∂(S.rowFlow i).kernel s₃ t h3t.le y) - L₁ * e / c₀ ≤
      ∫ z, -Real.log (Ky z) ∂(S.rowFlow i).kernel s₃ t h3t.le y := by
    have h := integral_mono (f := fun z : (S.rowFlow i).Slice s₃ => φ z - (L₁ : ℝ) * e / c₀)
      (g := fun z : (S.rowFlow i).Slice s₃ => -Real.log (Ky z))
      (hint3.sub (integrable_const _)) hint3' hlog
    rw [integral_sub hint3 (integrable_const _), integral_const] at h
    simpa using h
  have h7 : (∫ z, φ z ∂(S.rowFlow i).kernel s₃ t h3t.le y) =
      ∫ w, (∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) ∂(S.rowFlow i).kernel s₁ t h1t.le y :=
    integral_kernel_comp (S.rowFlow i) s₃ s₁ t h31.le h1t.le y hint3
  have h8 : (∫ z, φ z ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃))) =
      ∫ w, (∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w)
        ∂((S.μ i).probability s₁ : Measure ((S.rowFlow i).Slice s₁)) :=
    integral_conjugate_reproduction (S.rowFlow i) (S.μ i) s₃ s₁ h31.le
      (integrable_of_mem_Icc _ hφm hφb)
  have h9 := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
    ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ hlip2 hΦb he0.le hW
  rw [hcoe] at h9
  have h9' := (abs_le.1 h9).2
  have h10 : (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) ≤
      (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
    have htn : (t : ℝ) < 0 := t.2.1
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])) (by positivity)
  have hsum : (L₁ : ℝ) * e / c₀ + L₂ * e = A * e := by
    rw [hA]
    ring
  rw [hP0, hR]
  linarith

/-- **The uniform Nash floor at converging row points** (`Box210BoundsRowFloorStatement`), with no
remaining children. -/
theorem box210BoundsRowFloor : Box210BoundsRowFloorStatement :=
  box210BoundsRowFloor_of_children box210RowPole

end RicciFlow.Bamler.Structure
