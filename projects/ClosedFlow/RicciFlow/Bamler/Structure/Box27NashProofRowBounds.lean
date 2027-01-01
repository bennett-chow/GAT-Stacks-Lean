/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashProofFloor

/-! # The (N2) row bounds of Theorem 2.14: `Box27NashRowBoundsStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.663–671 and l.5283–5291
(`Prop_L_infty_HK_bound`, `Prop_int_ealphaf`), with `μ_i` in place of `ν_{x'_i}`.

Fix a row `i`, `τ ∈ (0, T_i)` and the times `-τ < -3τ/4 < -τ/2`, and write
`v(z) = ∫ K(w, -τ/2; z, -τ) dμ_{-τ/2}(w)` (the density of `μ_{-τ}`), `φ = -log v - (n/2) log(4πτ)`
(the integrand `rowIntegrand`). As in `box210RowPole`, `w ↦ K(w, -τ/2; z, -τ)` is Lipschitz
uniformly in `z`, and so is `w ↦ ∫ e^{φ/2} dν_{w,-τ/2; -τ}`. A pole `(y, t)`, `t` close to `0`,
with `d_{W_1}(μ_t, δ_y) ≤ e` (`variance_tendsto`) then has

1. `|K(y, t; ·, -τ) - v| ≤ L₁ e`, so `φ` and the smooth potential `f` of `(y, t)` at `-τ` differ
   by at most `L₁ e / c₀` up to the normalisation `(n/2) log((t + τ)/τ) ≤ 0`;
2. a Nash floor `𝒩_{y,t}(τ) ≥ -Y` with `Y` uniform in `i` (`exists_row_nashFloor`), hence
   `𝒩_{y,t}(t + τ) ≥ -Y` by monotonicity, and `kernelPotential_bounds_of_nashFloor` bounds `f`
   below and `∫ e^{f/2} dν_{y,t;-τ}` above, uniformly;
3. `|∫ e^{φ/2} dμ_{-τ} - ∫ e^{φ/2} dν_{y,t;-τ}| ≤ L₃ e` by the reproduction formula.

Letting `e` be small gives `EntropyBounds` for `(μ_{i,-τ}, φ)` with one constant for all large `i`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.HeatKernelBootstrap
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The bounds for one row from the uniform floor.** See the module docstring. -/
theorem NoncollapsedRFLimit.rowEntropyBounds_of_floor {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {τ a' Y : ℝ} (hτ : 0 < τ)
    (ha't : a' < -τ) (i : ℕ) (hai : a' ∈ limitTimes (L.toSmoothSeq.T i))
    (hY : ∀ (t : limitTimes (L.toSmoothSeq.T i)) (y : L.toSmoothSeq.M i),
      a' + (-τ - a') / 2 ≤ (t : ℝ) - τ → a' + -a' / 2 < (t : ℝ) →
      (∀ (s : limitTimes (L.toSmoothSeq.T i)) (hs : s ≤ t), (s : ℝ) = a' + -a' / 2 →
        wassersteinOnePrimal ((L.toSmoothSeq.μ i).probability s)
          ((L.toSmoothSeq.rowFlow i).kernelProbability s t hs y) < 3) →
      -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t : ℝ) - τ) t y)
    (hi : 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T i) ∧
      -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T i)) :
    EntropyBounds (L.toSmoothSeq.rowBaseMeasure i τ hi) (L.toSmoothSeq.rowIntegrand i τ hi)
      (max (max (Real.log (kernelBound n ((n : ℝ) / (2 * (-τ - a')) * τ)) + Y +
          (n : ℝ) / 2 * Real.log (4 * Real.pi) + 1)
        (Real.exp (1 / 4) * Real.exp (((n : ℝ) + τ * ((n : ℝ) / (2 * (-τ - a')))) * (1 / 2)) +
          1)) 0) := by
  set S := L.toSmoothSeq with hSdef
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have hτT : ENNReal.ofReal τ < S.T i := by simpa using hi.2.1.2
  have hmem : ∀ r : ℝ, r < 0 → -τ ≤ r → r ∈ limitTimes (S.T i) := fun r hr h =>
    ⟨hr, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hτT⟩
  let s₃ : limitTimes (S.T i) := ⟨-τ, hi.2.1⟩
  let s₂ : limitTimes (S.T i) := ⟨-(3 * τ / 4), hmem _ (by linarith) (by linarith)⟩
  let s₁ : limitTimes (S.T i) := ⟨-(τ / 2), hi.2.2⟩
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
  -- the density `v` of `μ_{-τ}` and the integrand `φ`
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
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  set φ : S.M i → ℝ := fun z => -Real.log (v z) - cn with hφ_def
  have hφeq : S.rowIntegrand i τ hi = fun z => φ z := rfl
  have hμeq : S.rowBaseMeasure i τ hi =
      ((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃)) := rfl
  have hφb : ∀ z, φ z ∈ Icc (-Real.log C₀ - cn) (-Real.log c₀ - cn) := fun z =>
    ⟨by linarith [Real.log_le_log (hc₀.trans_le (hvb z).1) (hvb z).2],
      by linarith [Real.log_le_log hc₀ (hvb z).1]⟩
  set F : S.M i → ℝ := fun z => Real.exp (φ z / 2) with hF_def
  have hFc : Continuous (fun z : (S.rowFlow i).Slice s₃ => F z) :=
    Real.continuous_exp.comp ((((hvc.log fun z => (hc₀.trans_le (hvb z).1).ne').neg).sub
      continuous_const).div_const 2)
  have hFm : Measurable (fun z : (S.rowFlow i).Slice s₃ => F z) := hFc.measurable
  set lo : ℝ := Real.exp ((-Real.log C₀ - cn) / 2) with hlo
  set hi' : ℝ := Real.exp ((-Real.log c₀ - cn) / 2) with hhi'
  have hFb : ∀ z, F z ∈ Icc lo hi' := fun z =>
    ⟨Real.exp_le_exp.2 (by linarith [(hφb z).1]), Real.exp_le_exp.2 (by linarith [(hφb z).2])⟩
  set B₃ : ℝ≥0 := (hi' - lo).toNNReal + 1 with hB₃_def
  have hB₃ : (0 : ℝ≥0) < B₃ := by rw [hB₃_def]; positivity
  have hFb' : ∀ z, F z ∈ Icc lo (lo + (B₃ : ℝ)) := fun z => by
    refine ⟨(hFb z).1, ?_⟩
    rw [hB₃_def, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_one]
    linarith [(hFb z).2, le_max_left (hi' - lo) 0]
  set L₃ : ℝ≥0 := B₃ * (gaussianSlope * (NNReal.sqrt (Real.toNNReal ((s₁ : ℝ) - s₃)))⁻¹)
    with hL₃
  have hlip3 : LipschitzWith L₃ (fun w : (S.rowFlow i).Slice s₁ =>
      ∫ z, F z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) :=
    lipschitzWith_heat_of_mem_Icc (S.rowFlow i) s₃ s₁ h31 hB₃ _ hFm hFb'
  have hΦb : ∀ w, |∫ z, F z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w| ≤ |lo| + |hi'| := fun w => by
    have h := integral_mem_Icc_of_mem_Icc ((S.rowFlow i).kernel s₃ s₁ h31.le w) hFm hFb
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, neg_abs_le lo, le_abs_self lo, neg_abs_le hi',
      le_abs_self hi']
  -- the error budget
  set e : ℝ := min 1 (min (c₀ / (2 * ((L₁ : ℝ) + 1))) (1 / ((L₃ : ℝ) + 1))) with he
  have he0 : 0 < e := lt_min one_pos (lt_min (by positivity) (by positivity))
  have he1 : e ≤ 1 := min_le_left _ _
  have hL₁e : (L₁ : ℝ) * e ≤ c₀ / 2 := by
    have h1 : e ≤ c₀ / (2 * ((L₁ : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h1' : e * (2 * ((L₁ : ℝ) + 1)) ≤ c₀ := (le_div_iff₀ (by positivity)).1 h1
    calc (L₁ : ℝ) * e ≤ ((L₁ : ℝ) + 1) * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
      _ = e * (2 * ((L₁ : ℝ) + 1)) / 2 := by ring
      _ ≤ c₀ / 2 := div_le_div_of_nonneg_right h1' (by norm_num)
  have hL₁ec : (L₁ : ℝ) * e / c₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hc₀]
    linarith
  have hL₃e : (L₃ : ℝ) * e ≤ 1 := by
    have h1 : e ≤ 1 / ((L₃ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h1' : e * ((L₃ : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    calc (L₃ : ℝ) * e ≤ ((L₃ : ℝ) + 1) * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
      _ = e * ((L₃ : ℝ) + 1) := mul_comm _ _
      _ ≤ 1 := h1'
  -- the pole
  set m : ℝ := max ((a' + τ) / 2) (-(τ / 2)) with hm
  have hm0 : m < 0 := max_lt (by linarith) (by linarith)
  have hne : (comap Subtype.val (𝓝[<] (0 : ℝ)) : Filter (limitTimes (S.T i))).NeBot := by
    refine NeBot.comap_of_range_mem inferInstance ?_
    rw [Subtype.range_coe]
    exact mem_of_superset (Ioo_mem_nhdsLT (show -τ < 0 by linarith))
      fun r hr => hmem r hr.2 hr.1.le
  have hev1 := (S.variance_tendsto i).eventually
    (Iio_mem_nhds (show (0 : ℝ) < (e / 2) ^ 2 by positivity))
  have hev2 : ∀ᶠ t : limitTimes (S.T i) in comap Subtype.val (𝓝[<] (0 : ℝ)), m < (t : ℝ) :=
    mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsLT hm0)) fun t ht => ht.1
  have hev3 : ∀ᶠ t : limitTimes (S.T i) in comap Subtype.val (𝓝[<] (0 : ℝ)),
      cn - 1 / 2 < (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) := by
    have hT : Tendsto (fun t : limitTimes (S.T i) => (t : ℝ))
        (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have hc : ContinuousAt (fun r : ℝ => (n : ℝ) / 2 * Real.log (4 * Real.pi * (r - -τ))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
      · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
      · have h4 : 4 * Real.pi * ((0 : ℝ) - -τ) ≠ 0 := by
          rw [sub_neg_eq_add, zero_add]
          positivity
        exact h4
    have h0 : (n : ℝ) / 2 * Real.log (4 * Real.pi * ((0 : ℝ) - -τ)) = cn := by
      rw [hcn, sub_neg_eq_add, zero_add]
    have := (hc.tendsto.comp hT).eventually (lt_mem_nhds (show cn - 1 / 2 <
      (n : ℝ) / 2 * Real.log (4 * Real.pi * ((0 : ℝ) - -τ)) by rw [h0]; linarith))
    exact this
  obtain ⟨t, ⟨htV, htm⟩, htl⟩ := ((hev1.and hev2).and hev3).exists
  have : CompactSpace ((S.rowFlow i).Slice t) := RiemannianSlice.instCompactSpace (S.g i t)
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := (S.rowFlow i).Slice t)).isBounded
  obtain ⟨y, hy⟩ := exists_wassersteinOnePrimal_dirac_le_of_metricVariance_le
    ((S.μ i).probability t) (fun x y => hD (mem_univ x) (mem_univ y))
    (by positivity : 0 < e / 2) (le_of_lt htV)
  rw [show 2 * (e / 2) = e by ring] at hy
  have htneg : (t : ℝ) < 0 := t.2.1
  have hmτ : -(τ / 2) ≤ m := le_max_right _ _
  have hma : (a' + τ) / 2 ≤ m := le_max_left _ _
  have h1t : (s₁ : ℝ) < t := show -(τ / 2) < (t : ℝ) by linarith
  have h3t : (s₃ : ℝ) < t := h31.trans h1t
  have h1t' : -(τ / 2) < (t : ℝ) := h1t
  have h3t' : -τ < (t : ℝ) := h3t
  have hW : wassersteinOnePrimal ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) ≤ ENNReal.ofReal e :=
    wassersteinOnePrimal_conjugate_kernel_le_of_dirac (S.rowFlow i) (S.μ i) s₁ t h1t.le y hy
  have hcoe : ((S.rowFlow i).kernelProbability s₁ t h1t.le y : Measure _) =
      (S.rowFlow i).kernel s₁ t h1t.le y := rfl
  -- the kernel of the pole at `-τ`
  set Ky : S.M i → ℝ := fun z => S.K i y t z (-τ) with hKy
  have hKt : IsEvolvingHeatKernel (S.g i) (-τ) t (S.K i) :=
    S.isKernel i _ _ h3t ((limitTimes_ordConnected _).out s₃.2 t.2)
  have hKyc : Continuous Ky :=
    (continuous_of_kernelSmoothOn hKt.smooth le_rfl h3t le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hKy_eq : ∀ z, Ky z =
      ∫ w, S.K i w (-(τ / 2)) z (-τ) ∂(S.rowFlow i).kernel s₁ t h1t.le y :=
    fun z => rowKernel_eq_integral S i s₃ s₁ t h31 h1t y z
  have hKyb : ∀ z, Ky z ∈ Icc c₀ C₀ := fun z => by
    rw [hKy_eq]
    exact integral_mem_Icc_of_mem_Icc _ (hkm z) fun w => hkb w z
  have hKyv : ∀ z, |v z - Ky z| ≤ L₁ * e := fun z => by
    have h := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ (hlip1 z) (C := C₀)
      (fun w => by rw [abs_of_pos (hc₀.trans_le (hkb w z).1)]; exact (hkb w z).2) he0.le hW
    rw [hcoe] at h
    rw [hKy_eq]
    exact h
  -- the floor at the pole
  have hroomt : a' + (-τ - a') / 2 ≤ (t : ℝ) - τ := by linarith
  have hkr : a' + -a' / 2 < (t : ℝ) := by linarith
  have hW3 : ∀ (s : limitTimes (S.T i)) (hs : s ≤ t), (s : ℝ) = a' + -a' / 2 →
      wassersteinOnePrimal ((S.μ i).probability s)
        ((S.rowFlow i).kernelProbability s t hs y) < 3 := fun s hs _ => by
    refine (wassersteinOnePrimal_conjugate_kernel_le_of_dirac (S.rowFlow i) (S.μ i) s t hs y
      hy).trans_lt ?_
    refine (ENNReal.ofReal_le_ofReal he1).trans_lt ?_
    rw [ENNReal.ofReal_one]
    norm_num
  have hNt := hY t y hroomt hkr hW3
  have hwinr : Icc a' (t : ℝ) ⊆ limitTimes (S.T i) := fun r hr =>
    (limitTimes_ordConnected _).out hai t.2 hr
  have hwin2 : Icc ((t : ℝ) - τ) t ⊆ limitTimes (S.T i) :=
    fun r hr => hwinr ⟨by linarith [hr.1], hr.2⟩
  have hP := pointedNashBasicProperties_on_interval (S.isRicciFlowOn i) (S.isKernel i)
    (sub_lt_self _ hτ) hwin2 y
  set c : ℝ := (-τ - a') / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hR : ∀ s ∈ Icc ((t : ℝ) - τ) ((t : ℝ) - ((t : ℝ) + τ)), ∀ y,
      -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / (2 * c) ≤
        metricScalarAt (S.g i s) y := fun s hs y =>
    scalar_ge_of_past_room (S.isRicciFlowOn i) hc (by linarith [hs.1])
      (fun r hr => hwinr ⟨hr.1, by linarith [hr.2, hs.2]⟩) y
  obtain ⟨-, -, hmono⟩ := hP.two_scale ((t : ℝ) + τ) τ _ (by linarith) (by linarith)
    (by linarith) hR
  rw [show (t : ℝ) - ((t : ℝ) + τ) = -τ by ring] at hmono
  have hNτ : -Y ≤ pointedNashEntropy (S.g i) (S.K i) (-τ) t y := hNt.trans hmono
  obtain ⟨hb1, hb2⟩ := kernelPotential_bounds_of_nashFloor (S.isRicciFlowOn i) (S.isKernel i)
    (s := -τ) (c := -τ - a') (by linarith) (by linarith) h3t' hwinr y hNτ
  simp only [kernelPotential, finrank_euclideanSpace_fin] at hb1 hb2
  -- the uniform constants
  set B1 : ℝ := Real.log (kernelBound n ((n : ℝ) / (2 * (-τ - a')) * τ)) + Y +
    (n : ℝ) / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp (((n : ℝ) + τ * ((n : ℝ) / (2 * (-τ - a')))) * (1 / 2)) with hB2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / (2 * (-τ - a')) := div_nonneg (Nat.cast_nonneg _)
    (by linarith)
  have hκ : kernelBound n ((n : ℝ) / (2 * (-τ - a')) * ((t : ℝ) - -τ)) ≤
      kernelBound n ((n : ℝ) / (2 * (-τ - a')) * τ) :=
    kernelBound_monotoneOn (Nat.pos_of_ne_zero (NeZero.ne n))
      (mem_Ici.2 (mul_nonneg hn0 (by linarith))) (mem_Ici.2 (mul_nonneg hn0 hτ.le))
      (mul_le_mul_of_nonneg_left (by linarith) hn0)
  have hlogκ := Real.log_le_log (kernelBound_pos (Nat.pos_of_ne_zero (NeZero.ne n))
    (mul_nonneg hn0 (by linarith))) hκ
  have hB2' : Real.exp (((n : ℝ) + ((t : ℝ) - -τ) * ((n : ℝ) / (2 * (-τ - a')))) * (1 / 2)) ≤
      B2 := by
    rw [hB2]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    have hq := mul_le_mul_of_nonneg_right (show (t : ℝ) - -τ ≤ τ by linarith) hn0
    linarith
  have hlogt : (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) ≤ cn := by
    rw [hcn]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
  -- `φ` against the potential of the pole
  have hlow : ∀ z, -(B1 + 1) ≤ φ z := fun z => by
    have hl := log_le_log_add_of_sub_le (hc₀.trans_le (hvb z).1) hc₀ (hKyb z).1
      (mul_nonneg L₁.coe_nonneg he0.le) (abs_le.1 (hKyv z)).2
    have h1 := hb1 z
    change -Real.log (v z) - cn ≥ -(B1 + 1)
    change _ ≤ -Real.log (Ky z) - _ at h1
    linarith
  have hupp : ∀ z, φ z / 2 ≤ (-Real.log (Ky z) - (n : ℝ) / 2 *
      Real.log (4 * Real.pi * ((t : ℝ) - -τ))) / 2 + 1 / 4 := fun z => by
    have hl := log_le_log_add_of_sub_le (hc₀.trans_le (hKyb z).1) hc₀ (hvb z).1
      (mul_nonneg L₁.coe_nonneg he0.le) (by linarith [(abs_le.1 (hKyv z)).1])
    change (-Real.log (v z) - cn) / 2 ≤ _
    linarith
  -- the integral bound
  have hprob : IsProbabilityMeasure ((S.rowFlow i).kernel s₃ t h3t.le y) :=
    ((S.rowFlow i).markov s₃ t h3t.le).isProbabilityMeasure y
  have hFi : Integrable (fun z : (S.rowFlow i).Slice s₃ => F z)
      ((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃)) :=
    integrable_of_mem_Icc _ hFm hFb
  have hFi' : Integrable (fun z : (S.rowFlow i).Slice s₃ => F z)
      ((S.rowFlow i).kernel s₃ t h3t.le y) := integrable_of_mem_Icc _ hFm hFb
  set fp : S.M i → ℝ := fun z => Real.exp ((-Real.log (Ky z) - (n : ℝ) / 2 *
    Real.log (4 * Real.pi * ((t : ℝ) - -τ))) / 2) with hfp
  have hfpm : Measurable (fun z : (S.rowFlow i).Slice s₃ => fp z) :=
    (Real.continuous_exp.comp ((((hKyc.log fun z => (hc₀.trans_le (hKyb z).1).ne').neg).sub
      continuous_const).div_const 2)).measurable
  have hfpb : ∀ z, fp z ∈ Icc 0 (Real.exp ((-Real.log c₀ - (n : ℝ) / 2 *
      Real.log (4 * Real.pi * ((t : ℝ) - -τ))) / 2)) := fun z =>
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith [Real.log_le_log hc₀ (hKyb z).1])⟩
  have hfpi : Integrable (fun z : (S.rowFlow i).Slice s₃ => fp z)
      ((S.rowFlow i).kernel s₃ t h3t.le y) := integrable_of_mem_Icc _ hfpm hfpb
  have hk3 : ((S.rowFlow i).kernel s₃ t h3t.le y : Measure (S.M i)) =
      conjugateKernelMeasure (S.g i) (S.K i) t y s₃ :=
    metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T i)) (S.isRicciFlowOn i)
      (S.isKernel i) h3t.le y
  have hfp_int : ∫ z, fp z ∂(S.rowFlow i).kernel s₃ t h3t.le y ≤ B2 := by
    refine le_trans (le_of_eq ?_) (hb2.trans hB2')
    exact congrArg (fun μ : Measure ((S.rowFlow i).Slice s₃) => ∫ z, fp z ∂μ) hk3
  have hFν : ∫ z, F z ∂(S.rowFlow i).kernel s₃ t h3t.le y ≤ Real.exp (1 / 4) * B2 := by
    have h := integral_mono hFi' (hfpi.const_mul (Real.exp (1 / 4))) fun z => by
      change Real.exp (φ z / 2) ≤ Real.exp (1 / 4) * fp z
      calc Real.exp (φ z / 2) ≤ Real.exp (1 / 4 + (-Real.log (Ky z) - (n : ℝ) / 2 *
            Real.log (4 * Real.pi * ((t : ℝ) - -τ))) / 2) :=
            Real.exp_le_exp.2 (by linarith [hupp z])
        _ = Real.exp (1 / 4) * fp z := Real.exp_add _ _
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hfp_int (Real.exp_pos _).le)
  have h7 : (∫ z, F z ∂(S.rowFlow i).kernel s₃ t h3t.le y) =
      ∫ w, (∫ z, F z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) ∂(S.rowFlow i).kernel s₁ t h1t.le y :=
    integral_kernel_comp (S.rowFlow i) s₃ s₁ t h31.le h1t.le y hFi'
  have h8 : (∫ z, F z ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃))) =
      ∫ w, (∫ z, F z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w)
        ∂((S.μ i).probability s₁ : Measure ((S.rowFlow i).Slice s₁)) :=
    integral_conjugate_reproduction (S.rowFlow i) (S.μ i) s₃ s₁ h31.le hFi
  have h9 := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
    ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ hlip3 hΦb he0.le hW
  rw [hcoe] at h9
  have h9' := (abs_le.1 h9).2
  have hFμ : ∫ z, F z ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃)) ≤
      Real.exp (1 / 4) * B2 + 1 := by
    rw [h8]
    rw [h7] at hFν
    linarith
  -- assembly
  rw [hμeq, hφeq]
  refine ⟨ae_of_all _ fun z => ?_, hFi, ?_⟩
  · exact (neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))).trans (hlow z)
  · exact hFμ.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- **Child ((N2) rows: the bounds), proved** (Bamler III, l.670–671 and l.5283–5291 with `μ_i`
in place of `ν_{x'_i}`). -/
theorem box27NashRowBounds : Box27NashRowBoundsStatement := by
  intro n _ Y₀ τ₀ Tinf L τ hτ hτT
  have h := L.final_times hτ hτT
  obtain ⟨a', ha', ha't⟩ := limitTimes_leftOpen Tinf _ (L.limit.subset h.2.1)
  obtain ⟨Y, hY⟩ := L.exists_row_nashFloor hτ ha't
  have haa : Icc a' a' ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha'
  have hev_a : ∀ᶠ k in atTop, a' ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.converges a' a' haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  refine ⟨max (max (Real.log (kernelBound n ((n : ℝ) / (2 * (-τ - a')) * τ)) + Y +
      (n : ℝ) / 2 * Real.log (4 * Real.pi) + 1)
    (Real.exp (1 / 4) * Real.exp (((n : ℝ) + τ * ((n : ℝ) / (2 * (-τ - a')))) * (1 / 2)) +
      1)) 0, le_max_right _ _, ?_⟩
  filter_upwards [hev_a] with i hai
  intro hi
  exact L.rowEntropyBounds_of_floor hτ ha't i hai
    (fun t y h1 h2 h3 => hY i t y hai h1 h2 h3) hi

end RicciFlow.Bamler.Structure
