/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
import RicciFlow.Bamler.Structure.Box210RowPole

/-! # Nash lower bounds at almost every late pole of a row

`noncollapsedRFLimitRowNash` proves the frozen `NoncollapsedRFLimitRowNashStatement`
(`NoncollapsedRFLimitRowMass.lean`), the one child of `noncollapsedRFLimitRowMass_of_nash` and
`noncollapsedRFLimitPoleMass_of_nash`.

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.661–662 with (2.13); Bamler I,
arXiv:2008.07093v3, Proposition 5.2 (monotonicity and the two-scale bound).

1. `rowPole_nash_floor`: the argument of `box210RowPole`, uniformly in the pole. For every
   `ε > 0` there is `e > 0` with `𝒩_{y,t}(t + τ) ≥ 𝒩_{(μ_{i,t})}(τ) - ε` at every `(y, t)` with
   `t > -τ/2` and `d_{W_1}(μ_{i,t}, δ_y) ≤ e`.
2. `measure_not_wassersteinOnePrimal_dirac_le`: Markov's inequality, the `ρ`-mass of the `y`
   with `d_{W_1}(ρ, δ_y) > 2η` is at most `Var(ρ)/η²`.
3. `rowNash_scale_change`: from scale `t + τ₀` to `t - u`, by monotonicity if `-u ≤ τ₀` and
   otherwise by the two-scale bound with `R ≥ -n/(2(u - a))` at times `≥ u`.
4. `Var(μ_{i,t}) → 0` (`variance_tendsto`) then makes the bad mass small for `t` near `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {n : ℕ} [NeZero n]

/-- **The Nash floor at every pole near `μ_{i,t}`** (Bamler III, l.661–662): the argument of
`box210RowPole`, uniform in the pole. For `τ ∈ (0, T_i)` and `ε > 0` there is `e > 0` such that
`𝒩_{(μ_{i,t})}(τ) - ε ≤ 𝒩_{y,t}(t + τ)` whenever `t > -τ/2` and `d_{W_1}(μ_{i,t}, δ_y) ≤ e`. -/
theorem rowPole_nash_floor (S : SmoothSeq n) (i : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hτT : ENNReal.ofReal τ < S.T i) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : limitTimes (S.T i), -(τ / 2) < (t : ℝ) →
      ∀ y : (S.rowFlow i).Slice t,
      wassersteinOnePrimal ((S.μ i).probability t) (Measure.dirac y).toProbabilityMeasure ≤
        ENNReal.ofReal e →
      S.rowNash i τ - ε ≤ pointedNashEntropy (S.g i) (S.K i) (-τ) t y := by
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
  refine ⟨e, he0, fun t h1t' y hy => ?_⟩
  have h1t : (s₁ : ℝ) < t := h1t'
  have h3t : (s₃ : ℝ) < t := h31.trans h1t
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

/-- **Markov's inequality for the distance to a Dirac mass.** On a space of bounded distances,
the `ρ`-mass of the `y` with `d_{W_1}(ρ, δ_y) > 2η` is at most `Var(ρ)/η²`: if
`∫ d(y, ·)² dρ ≤ η²` then `d_{W_1}(ρ, δ_y) ≤ 2η`, since `d ≤ η + d²/η`. -/
theorem measure_not_wassersteinOnePrimal_dirac_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (ρ : ProbabilityMeasure X)
    {D : ℝ} (hD : ∀ x y : X, dist x y ≤ D) {η : ℝ} (hη : 0 < η) :
    (ρ : Measure X) {y | ¬ wassersteinOnePrimal ρ (Measure.dirac y).toProbabilityMeasure ≤
      ENNReal.ofReal (2 * η)} ≤ ENNReal.ofReal (metricVariance ρ / η ^ 2) := by
  have hd2m : Measurable fun p : X × X => dist p.1 p.2 ^ 2 :=
    (continuous_dist.pow 2).measurable
  have hbd : ∀ x y : X, ‖dist x y ^ 2‖ ≤ D ^ 2 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ dist_nonneg (hD x y) 2
  set G : X → ℝ := fun x => ∫ y, dist x y ^ 2 ∂(ρ : Measure X) with hG
  have hgm : Measurable G :=
    (hd2m.stronglyMeasurable.integral_prod_right' (ν := (ρ : Measure X))).measurable
  have hg : Integrable G (ρ : Measure X) := by
    refine Integrable.mono' (integrable_const (D ^ 2)) hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall (hbd x))).trans ?_
    simp
  have hpt : ∀ y : X, G y ≤ η ^ 2 →
      wassersteinOnePrimal ρ (Measure.dirac y).toProbabilityMeasure ≤
        ENNReal.ofReal (2 * η) := by
    intro y hy
    rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
    have hmy : Measurable fun x : X => dist y x :=
      (continuous_const.dist continuous_id).measurable
    have hint2 : Integrable (fun x : X => dist y x ^ 2) (ρ : Measure X) :=
      Integrable.mono' (integrable_const (D ^ 2)) (hmy.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => hbd y x)
    have hpt : ∀ x : X, edist y x ≤ ENNReal.ofReal (η + dist y x ^ 2 / η) := fun x => by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (dist y x) η with h | h
      · have : 0 ≤ dist y x ^ 2 / η := by positivity
        linarith
      · have h1 : dist y x ≤ dist y x ^ 2 / η := by
          rw [le_div_iff₀ hη, sq]
          exact mul_le_mul_of_nonneg_left h.le dist_nonneg
        linarith
    calc ∫⁻ x, edist y x ∂(ρ : Measure X)
        ≤ ∫⁻ x, ENNReal.ofReal (η + dist y x ^ 2 / η) ∂(ρ : Measure X) := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ x, (η + dist y x ^ 2 / η) ∂(ρ : Measure X)) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrable_const η).add (hint2.div_const η))
            (Eventually.of_forall fun x =>
              add_nonneg hη.le (div_nonneg (sq_nonneg _) hη.le))).symm
      _ ≤ ENNReal.ofReal (2 * η) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (integrable_const η) (hint2.div_const η), integral_const,
            integral_div]
          simp only [probReal_univ, one_smul]
          have hle : ∫ x, dist y x ^ 2 ∂(ρ : Measure X) ≤ η ^ 2 := hy
          have : (∫ x, dist y x ^ 2 ∂(ρ : Measure X)) / η ≤ η := by
            rw [div_le_iff₀ hη]
            nlinarith
          linarith
  have hsub : {y | ¬ wassersteinOnePrimal ρ (Measure.dirac y).toProbabilityMeasure ≤
      ENNReal.ofReal (2 * η)} ⊆ {y | η ^ 2 ≤ G y} := fun y hy =>
    le_of_lt (not_le.1 (mt (hpt y) hy))
  refine (measure_mono hsub).trans ?_
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg (dist x y)) hg (η ^ 2)
  have hV : ∫ x, G x ∂(ρ : Measure X) = metricVariance ρ := rfl
  rw [hV] at hM
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The constant of the scale change: `Λ = (-u)/(τ₀/2) · (1 + (-u - τ₀)/(u - a))`. -/
def rowNashScaleConstant (τ₀ a u : ℝ) : ℝ := (-u) / (τ₀ / 2) * (1 + (-u - τ₀) / (u - a))

/-- **The scale change** (Bamler I, Proposition 5.2). On a row defined on `[a, 0)` and at
`-τ₀`, a pole `(y, t)` with `t > max(-τ₀/2, u)` and `𝒩_{y,t}(t + τ₀) ≥ -Y` has
`𝒩_{y,t}(t - u) ≥ -Y - (n/2)|log Λ|`: by monotonicity if `-u ≤ τ₀`, and otherwise by the
two-scale bound with `R ≥ -n/(2(u - a))` on `[u, -τ₀]`. -/
theorem rowNash_scale_change (S : SmoothSeq n) (i : ℕ) {τ₀ a u Y : ℝ}
    (hτ₀T : -τ₀ ∈ limitTimes (S.T i)) (hai : a ∈ limitTimes (S.T i)) (hau : a < u)
    (t : limitTimes (S.T i)) (ht : -(τ₀ / 2) < (t : ℝ)) (htu : u < t) (y : S.M i)
    (hN : -Y ≤ pointedNashEntropy (S.g i) (S.K i) (-τ₀) t y) :
    -(Y + (n : ℝ) / 2 * |Real.log (rowNashScaleConstant τ₀ a u)|) ≤
      pointedNashEntropy (S.g i) (S.K i) u t y := by
  have htneg : (t : ℝ) < 0 := t.2.1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have habs : 0 ≤ (n : ℝ) / 2 * |Real.log (rowNashScaleConstant τ₀ a u)| := by positivity
  rcases le_or_gt (-τ₀) u with hA | hB
  · have hlt : -τ₀ < (t : ℝ) := by linarith
    have hwindow : Icc (-τ₀) (t : ℝ) ⊆ limitTimes (S.T i) :=
      (limitTimes_ordConnected _).out hτ₀T t.2
    let D := RealTimeInterval.closed (-τ₀) t hlt.le
    let Sol : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓡 n) (M := S.M i) D :=
      { base := { metric := S.g i } }
    have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn Sol :=
      ((S.isRicciFlowOn i).mono hwindow).isSolutionOn_of_ordConnected ordConnected_Icc hlt
        (fun _ h => h)
    have hk : IsEvolvingHeatKernel Sol.family.metric (-τ₀) t (S.K i) :=
      S.isKernel i _ _ hlt hwindow
    have hg : MetricFamilyLocallySmoothOn Sol.family.metric (-τ₀) t :=
      (S.isRicciFlowOn i).metric_local_extension.mono hwindow
    have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne n)
    have hmono := pointedNashEntropy_antitoneOn_scale Sol hS hk hg le_rfl (fun _ h => h)
      (fun _ h => h) hn y
    have h := hmono (a := (t : ℝ) - u) (b := (t : ℝ) - -τ₀) ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ (by linarith)
    simp only [sub_sub_cancel] at h
    change pointedNashEntropy (S.g i) (S.K i) (-τ₀) t y ≤
      pointedNashEntropy (S.g i) (S.K i) u t y at h
    linarith
  · have hat : a < (t : ℝ) := by linarith
    have hwin : Icc a (t : ℝ) ⊆ limitTimes (S.T i) := (limitTimes_ordConnected _).out hai t.2
    have hP := pointedNashBasicProperties_on_interval (S.isRicciFlowOn i) (S.isKernel i) hat
      hwin y
    have hc : 0 < u - a := by linarith
    set Rmin : ℝ := -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / (2 * (u - a))
      with hRmin
    have hR : ∀ s ∈ Icc ((t : ℝ) - ((t : ℝ) - u)) ((t : ℝ) - ((t : ℝ) + τ₀)), ∀ z,
        Rmin ≤ metricScalarAt (S.g i s) z := fun s hs z =>
      scalar_ge_of_past_room (S.isRicciFlowOn i) hc (by linarith [hs.1])
        (fun r hr => hwin ⟨hr.1, by linarith [hr.2, hs.2]⟩) z
    obtain ⟨hpos, h2, -⟩ := hP.two_scale ((t : ℝ) + τ₀) ((t : ℝ) - u) Rmin (by linarith)
      (by linarith) (by linarith) hR
    rw [show (t : ℝ) - ((t : ℝ) + τ₀) = -τ₀ by ring, show (t : ℝ) - ((t : ℝ) - u) = u by ring,
      finrank_euclideanSpace_fin] at h2
    rw [finrank_euclideanSpace_fin] at hpos
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hfac : 1 - 2 * Rmin / (n : ℝ) * ((t : ℝ) - u - ((t : ℝ) + τ₀)) =
        1 + (-u - τ₀) / (u - a) := by
      rw [hRmin, finrank_euclideanSpace_fin]
      field_simp
      ring
    rw [hfac] at h2 hpos
    have hq : ((t : ℝ) - u) / ((t : ℝ) + τ₀) ≤ (-u) / (τ₀ / 2) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have hf1 : 1 ≤ 1 + (-u - τ₀) / (u - a) := le_add_of_nonneg_right (div_nonneg (by linarith)
      hc.le)
    have hle : ((t : ℝ) - u) / ((t : ℝ) + τ₀) * (1 + (-u - τ₀) / (u - a)) ≤
        rowNashScaleConstant τ₀ a u :=
      mul_le_mul_of_nonneg_right hq (by linarith)
    have hlog := Real.log_le_log hpos hle
    have hlog' : (n : ℝ) / 2 * Real.log (((t : ℝ) - u) / ((t : ℝ) + τ₀) *
        (1 + (-u - τ₀) / (u - a))) ≤
        (n : ℝ) / 2 * |Real.log (rowNashScaleConstant τ₀ a u)| :=
      mul_le_mul_of_nonneg_left (hlog.trans (le_abs_self _)) (by positivity)
    change pointedNashEntropy (S.g i) (S.K i) (-τ₀) t y - _ ≤
      pointedNashEntropy (S.g i) (S.K i) u t y at h2
    linarith

/-- **Nash lower bounds at almost every late pole of a row** (`NoncollapsedRFLimitRowNashStatement`;
Bamler III, l.661–662 with (2.13)), with `Y = Y₀ + 1 + (n/2)|log Λ|`. -/
theorem noncollapsedRFLimitRowNash : NoncollapsedRFLimitRowNashStatement := by
  intro n _ Y₀ τ₀ Tinf L a u hau hu
  have hτ₀ := L.τ₀_pos
  refine ⟨Y₀ + 1 + (n : ℝ) / 2 * |Real.log (rowNashScaleConstant τ₀ a u)|, ?_⟩
  intro i hai s hs ε hε
  set S := L.toSmoothSeq with hSdef
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have hτ₀T : -τ₀ ∈ limitTimes (S.T i) := ⟨by linarith, by rw [neg_neg]; exact L.τ₀_lt i⟩
  obtain ⟨e, he, hfloor⟩ := rowPole_nash_floor S i hτ₀ (L.τ₀_lt i) one_pos
  set δ : ℝ := (min ε 1).toReal with hδ
  have hδ0 : 0 < δ := ENNReal.toReal_pos (lt_min hε one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hδε : ENNReal.ofReal δ ≤ ε := by
    rw [hδ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  set η : ℝ := e / 2 with hη
  have hη0 : 0 < η := by positivity
  set m : ℝ := max s (max (-(τ₀ / 2)) u) with hm
  have hm0 : m < 0 := max_lt hs (max_lt (by linarith) hu)
  have hev1 := (S.variance_tendsto i).eventually
    (Iio_mem_nhds (show (0 : ℝ) < η ^ 2 * δ by positivity))
  have hev2 : ∀ᶠ t : limitTimes (S.T i) in comap Subtype.val (𝓝[<] (0 : ℝ)), m < (t : ℝ) :=
    mem_of_superset (preimage_mem_comap (Ioo_mem_nhdsLT hm0)) fun t ht => ht.1
  have hne : (comap Subtype.val (𝓝[<] (0 : ℝ)) : Filter (limitTimes (S.T i))).NeBot := by
    refine NeBot.comap_of_range_mem inferInstance ?_
    rw [Subtype.range_coe]
    exact mem_of_superset (Ioo_mem_nhdsLT (show -τ₀ < 0 by linarith)) fun r hr =>
      ⟨hr.2, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hr.1])) (L.τ₀_lt i)⟩
  obtain ⟨t, htV, htm⟩ := (hev1.and hev2).exists
  have hts : s < (t : ℝ) := (le_max_left _ _).trans_lt htm
  have htτ : -(τ₀ / 2) < (t : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt htm
  have htu : u < (t : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt htm
  refine ⟨t, hts, ?_⟩
  have : CompactSpace ((S.rowFlow i).Slice t) := RiemannianSlice.instCompactSpace (S.g i t)
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := (S.rowFlow i).Slice t)).isBounded
  have hmk := measure_not_wassersteinOnePrimal_dirac_le ((S.μ i).probability t)
    (fun x y => hD (mem_univ x) (mem_univ y)) hη0
  rw [show 2 * η = e by rw [hη]; ring] at hmk
  have hV : metricVariance ((S.μ i).probability t) < η ^ 2 * δ := htV
  refine le_trans (measure_mono ?_) (hmk.trans ((ENNReal.ofReal_le_ofReal ?_).trans hδε))
  · intro y hy hW
    have h1 := hfloor t htτ y hW
    have h2 := L.noncollapsed i
    have h3 := rowNash_scale_change S i hτ₀T hai hau t htτ htu y (Y := Y₀ + 1) (by linarith)
    have hy' : pointedNashEntropy (S.g i) (S.K i) u t y <
        -(Y₀ + 1 + (n : ℝ) / 2 * |Real.log (rowNashScaleConstant τ₀ a u)|) := hy
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

end RicciFlow.Bamler.Structure
