/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeTimeShift
import RicciFlow.Bamler.Structure.Box210RowPole

/-! # The entropy half of Lemma 19.1, uniform on compact scales

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391), with the pole argument of l.663–665. `rowBridgePoleNash` proves
`RowBridgePoleNashStatement` (`RowBridgeTimeShift.lean`), so `rowBridgeTimeShift rowBridgePoleNash`
proves child (a) `RowBridgeTimeShiftStatement`.

* `continuousOn_kernelUncurry_comp`: a kernel with local smooth extensions is continuous along
  any continuous family of points of its time-separation domain.
* `rowPoleNash_abs_le`: the two-sided form, at one scale `τ`, of the estimate of
  `box210RowPole`, with explicit constants: if `c₀ ≤ K(·, -τ/2; ·, -τ) ≤ C₀`,
  `K(·, -3τ/4; ·, -τ) ≤ C₁` and `d_{W_1}(μ_t, δ_y) ≤ e` with `t > -τ/2`, then
  `|𝒩_{y,t}(t + τ) - 𝒩_{(μ)}(τ)| ≤ (L₁/c₀ + L₂) e + (n/2) log (τ/(t + τ))`, where
  `L₁ = (C₁ + 1) Φ'(0) (τ/4)^{-1/2}` and `L₂ = (log C₀ - log c₀ + 1) Φ'(0) (τ/2)^{-1/2}`.
* `rowPoleNash_uniform`: on a compact scale set `[κ, m]` inside `(0, T_i)` the bounds
  `c₀, C₀, C₁` are uniform (joint continuity of the kernel on a compact set, positivity), the
  Lipschitz constants decrease in `τ`, and `log (τ/(t + τ)) ≤ 2η/κ` when `t > -η ≥ -κ/4`.
* `rowBridgePoleNash`: the admissible scales `κ ≤ τ ≤ κ⁻¹`, `(1 + κ) τ ≤ T_i` lie in such an
  `[κ, m]`.

Inputs: only the fields of the `SmoothSeq` (kernel contract, `μ_i`) and the pole tools of
`Box210RowPole.lean`; no hypothesis on all `φ` or `Δ`, no `Thm214Nash`, no Box 2.10 or
bootstrap statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold

namespace RicciFlow.Bamler.Structure

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Continuity along the time-separation domain.** A kernel with local smooth extensions on
`a ≤ s < t ≤ b` is continuous along any continuous map into that domain. -/
theorem continuousOn_kernelUncurry_comp {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) {X : Type*} [TopologicalSpace X]
    {f : X → (ℝ × M) × (ℝ × M)} (hf : Continuous f) {s : Set X}
    (hs : MapsTo f s (kernelDomain M a b)) :
    ContinuousOn (fun x => kernelUncurry K (f x)) s := by
  intro x hx
  obtain ⟨U, hU, F, hF, hEq⟩ := hK (f x) (hs hx)
  have hFc : ContinuousAt (fun x => F (f x)) x :=
    (hF.continuousOn.continuousAt hU).comp hf.continuousAt
  refine hFc.continuousWithinAt.congr_of_eventuallyEq ?_ (hEq ⟨mem_of_mem_nhds hU, hs hx⟩).symm
  filter_upwards [nhdsWithin_le_nhds (hf.continuousAt.preimage_mem_nhds hU),
    self_mem_nhdsWithin] with x' hx' hxs
  exact (hEq ⟨hx', hs hxs⟩).symm

end Continuity

attribute [local instance] borelOf

/-- `|∫ f - ∫ g| ≤ d` against a probability measure when `|f - g| ≤ d` pointwise. -/
theorem abs_integral_sub_le_of_abs_sub_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) {d : ℝ}
    (h : ∀ x, |f x - g x| ≤ d) : |∫ x, f x ∂ν - ∫ x, g x ∂ν| ≤ d := by
  rw [← integral_sub hf hg, abs_le]
  constructor
  · have h1 := integral_mono (f := fun _ => -d) (g := fun x => f x - g x) (integrable_const _)
      (hf.sub hg) fun x => (abs_le.1 (h x)).1
    simpa using h1
  · have h2 := integral_mono (f := fun x => f x - g x) (g := fun _ => d) (hf.sub hg)
      (integrable_const _) fun x => (abs_le.1 (h x)).2
    simpa using h2

variable {n : ℕ} [NeZero n]

/-- **The two-sided pole estimate at one scale, with explicit constants** (Bamler III,
l.663–665, Lem 19.1): the argument of `box210RowPole`, run in both directions. -/
theorem rowPoleNash_abs_le (S : SmoothSeq n) (i : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hτT : ENNReal.ofReal τ < S.T i) {c₀ C₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hkb : ∀ w z : S.M i, S.K i w (-(τ / 2)) z (-τ) ∈ Icc c₀ C₀)
    (hub : ∀ x z : S.M i, S.K i x (-(3 * τ / 4)) z (-τ) ≤ C₁)
    (t : limitTimes (S.T i)) (y : S.M i) (ht : -(τ / 2) < (t : ℝ)) {e : ℝ} (he0 : 0 ≤ e)
    (hy : wassersteinOnePrimal ((S.μ i).probability t)
        (Measure.dirac (show (S.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
      ENNReal.ofReal e) :
    |pointedNashEntropy (S.g i) (S.K i) (-τ) t y - S.rowNash i τ| ≤
      ((((C₁.toNNReal + 1) * (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 4)))⁻¹) :
          ℝ≥0) : ℝ) / c₀ +
        ((((Real.log C₀ - Real.log c₀).toNNReal + 1) *
          (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 2)))⁻¹) : ℝ≥0) : ℝ)) * e +
      (n : ℝ) / 2 * (Real.log (4 * Real.pi * τ) - Real.log (4 * Real.pi * ((t : ℝ) - -τ))) := by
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
  set B₁ : ℝ≥0 := C₁.toNNReal + 1 with hB₁_def
  have hB₁ : (0 : ℝ≥0) < B₁ := by rw [hB₁_def]; positivity
  have hub' : ∀ x z : S.M i, S.K i x (-(3 * τ / 4)) z (-τ) ∈ Icc 0 (0 + (B₁ : ℝ)) :=
    fun x z => ⟨(hK1.positive _ _ le_rfl h32 h21.le _ _).le, by
      have := hub x z
      rw [hB₁_def, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_one, zero_add]
      linarith [le_max_left C₁ 0]⟩
  have hs12 : ((s₁ : ℝ) - s₂) = τ / 4 := by
    change -(τ / 2) - -(3 * τ / 4) = τ / 4
    ring
  have hs13 : ((s₁ : ℝ) - s₃) = τ / 2 := by
    change -(τ / 2) - -τ = τ / 2
    ring
  set L₁ : ℝ≥0 := B₁ * (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 4)))⁻¹) with hL₁
  have hlip1 : ∀ z : S.M i,
      LipschitzWith L₁ (fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ)) := by
    intro z
    have hmz : Measurable fun x : (S.rowFlow i).Slice s₂ => S.K i x (-(3 * τ / 4)) z (-τ) :=
      (hu.comp (continuous_id.prodMk continuous_const)).measurable
    have h := lipschitzWith_heat_of_mem_Icc (S.rowFlow i) s₂ s₁ h21 hB₁ _ hmz fun x => hub' x z
    rw [hs12] at h
    have heq : (fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ)) =
        fun w => ∫ x, S.K i x (-(3 * τ / 4)) z (-τ) ∂(S.rowFlow i).kernel s₂ s₁ h21.le w :=
      funext fun w => rowKernel_eq_integral S i s₃ s₂ s₁ h32 h21 w z
    rw [heq]
    exact h
  have hkm : ∀ z : S.M i,
      Measurable fun w : (S.rowFlow i).Slice s₁ => S.K i w (-(τ / 2)) z (-τ) := fun z =>
    (hk.comp (continuous_id.prodMk continuous_const)).measurable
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
  set L₂ : ℝ≥0 := B₂ * (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 2)))⁻¹) with hL₂
  have hlip2 : LipschitzWith L₂ (fun w : (S.rowFlow i).Slice s₁ =>
      ∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) := by
    have h := lipschitzWith_heat_of_mem_Icc (S.rowFlow i) s₃ s₁ h31 hB₂ _ hφm hφb'
    rw [hs13] at h
    exact h
  have hΦb : ∀ w, |∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w| ≤
      |Real.log C₀| + |Real.log c₀| := fun w => by
    have h := integral_mem_Icc_of_mem_Icc ((S.rowFlow i).kernel s₃ s₁ h31.le w) hφm hφb
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, neg_abs_le (Real.log C₀), le_abs_self (Real.log C₀),
      neg_abs_le (Real.log c₀), le_abs_self (Real.log c₀)]
  -- the pole
  have h1t : (s₁ : ℝ) < t := ht
  have h3t : (s₃ : ℝ) < t := h31.trans h1t
  have hW : wassersteinOnePrimal ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) ≤ ENNReal.ofReal e :=
    wassersteinOnePrimal_conjugate_kernel_le_of_dirac (S.rowFlow i) (S.μ i) s₁ t h1t.le y hy
  have hcoe : ((S.rowFlow i).kernelProbability s₁ t h1t.le y : Measure _) =
      (S.rowFlow i).kernel s₁ t h1t.le y := rfl
  have : IsProbabilityMeasure ((S.rowFlow i).kernel s₁ t h1t.le y) :=
    ((S.rowFlow i).markov s₁ t h1t.le).isProbabilityMeasure y
  have : IsProbabilityMeasure ((S.rowFlow i).kernel s₃ t h3t.le y) :=
    ((S.rowFlow i).markov s₃ t h3t.le).isProbabilityMeasure y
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
  have hKyv : ∀ z, |v z - Ky z| ≤ L₁ * e := fun z => by
    have h := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
      ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ (hlip1 z) (C := C₀)
      (fun w => by rw [abs_of_pos (hc₀.trans_le (hkb w z).1)]; exact (hkb w z).2) he0 hW
    rw [hcoe] at h
    rw [hKy_eq]
    exact h
  have hlog : ∀ z, |-Real.log (Ky z) - φ z| ≤ L₁ * e / c₀ := fun z => by
    have hd : 0 ≤ (L₁ : ℝ) * e := mul_nonneg L₁.coe_nonneg he0
    have hvK := abs_le.1 (hKyv z)
    have h1 := log_le_log_add_of_sub_le (hc₀.trans_le (hKyb z).1) hc₀ (hvb z).1 hd
      (by linarith [hvK.1])
    have h2 := log_le_log_add_of_sub_le (hc₀.trans_le (hvb z).1) hc₀ (hKyb z).1 hd
      (by linarith [hvK.2])
    change |-Real.log (Ky z) - -Real.log (v z)| ≤ _
    rw [abs_le]
    constructor <;> linarith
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
  have h6 : |(∫ z, -Real.log (Ky z) ∂(S.rowFlow i).kernel s₃ t h3t.le y) -
      ∫ z, φ z ∂(S.rowFlow i).kernel s₃ t h3t.le y| ≤ L₁ * e / c₀ :=
    abs_integral_sub_le_of_abs_sub_le _ hint3' hint3 hlog
  have h7 : (∫ z, φ z ∂(S.rowFlow i).kernel s₃ t h3t.le y) =
      ∫ w, (∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w) ∂(S.rowFlow i).kernel s₁ t h1t.le y :=
    integral_kernel_comp (S.rowFlow i) s₃ s₁ t h31.le h1t.le y hint3
  have h8 : (∫ z, φ z ∂((S.μ i).probability s₃ : Measure ((S.rowFlow i).Slice s₃))) =
      ∫ w, (∫ z, φ z ∂(S.rowFlow i).kernel s₃ s₁ h31.le w)
        ∂((S.μ i).probability s₁ : Measure ((S.rowFlow i).Slice s₁)) :=
    integral_conjugate_reproduction (S.rowFlow i) (S.μ i) s₃ s₁ h31.le
      (integrable_of_mem_Icc _ hφm hφb)
  have h9 := abs_integral_sub_le_of_lipschitzWith ((S.μ i).probability s₁)
    ((S.rowFlow i).kernelProbability s₁ t h1t.le y) _ hlip2 hΦb he0 hW
  rw [hcoe, ← h7, ← h8] at h9
  have h10 : (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) ≤
      (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
    have htn : (t : ℝ) < 0 := t.2.1
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])) (by positivity)
  have hsum : ((L₁ : ℝ) / c₀ + L₂) * e = L₁ * e / c₀ + L₂ * e := by ring
  have hD : (n : ℝ) / 2 * (Real.log (4 * Real.pi * τ) -
      Real.log (4 * Real.pi * ((t : ℝ) - -τ))) = (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - -τ)) := by ring
  rw [hP0, hR, hsum, hD]
  obtain ⟨h6a, h6b⟩ := abs_le.1 h6
  obtain ⟨h9a, h9b⟩ := abs_le.1 h9
  rw [abs_le]
  constructor <;> linarith

/-- **The pole estimate, uniform on a compact scale set `[κ, m] ⊂ (0, T_i)`** (Bamler III,
Lem 19.1): the bounds of `rowPoleNash_abs_le` are uniform, by joint continuity and positivity
of the kernel on the compact set `[κ, m] × M × M`. -/
theorem rowPoleNash_uniform (S : SmoothSeq n) (i : ℕ) {κ m δ : ℝ} (hκ : 0 < κ) (hκm : κ ≤ m)
    (hmT : ENNReal.ofReal m < S.T i) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (t : limitTimes (S.T i)) (y : S.M i), -η < (t : ℝ) →
      wassersteinOnePrimal ((S.μ i).probability t)
          (Measure.dirac (show (S.rowFlow i).Slice t from y)).toProbabilityMeasure ≤
        ENNReal.ofReal η →
      ∀ τ ∈ Icc κ m, |pointedNashEntropy (S.g i) (S.K i) (-τ) t y - S.rowNash i τ| ≤ δ := by
  have hmm : -m ∈ limitTimes (S.T i) := ⟨by linarith, by simpa using hmT⟩
  have hmk : -(κ / 2) ∈ limitTimes (S.T i) :=
    ⟨by linarith, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hmT⟩
  have hK : IsEvolvingHeatKernel (S.g i) (-m) (-(κ / 2)) (S.K i) :=
    S.isKernel i (-m) (-(κ / 2)) (show -m < -(κ / 2) by linarith)
      ((limitTimes_ordConnected _).out hmm hmk)
  set A₀ : Set (ℝ × S.M i × S.M i) := Icc κ m ×ˢ univ with hA₀
  have hcpt : IsCompact A₀ := isCompact_Icc.prod isCompact_univ
  have hne : A₀.Nonempty := (nonempty_Icc.2 hκm).prod univ_nonempty
  have hc1 : ContinuousOn (fun q : ℝ × S.M i × S.M i => S.K i q.2.1 (-(q.1 / 2)) q.2.2 (-q.1))
      A₀ :=
    continuousOn_kernelUncurry_comp hK.smooth
      (f := fun q : ℝ × S.M i × S.M i => ((-(q.1 / 2), q.2.1), (-q.1, q.2.2))) (by fun_prop)
      fun q hq => by
        have h1 := hq.1.1
        have h2 := hq.1.2
        change -m ≤ -q.1 ∧ -q.1 < -(q.1 / 2) ∧ -(q.1 / 2) ≤ -(κ / 2)
        exact ⟨by linarith, by linarith, by linarith⟩
  have hc2 : ContinuousOn
      (fun q : ℝ × S.M i × S.M i => S.K i q.2.1 (-(3 * q.1 / 4)) q.2.2 (-q.1)) A₀ :=
    continuousOn_kernelUncurry_comp hK.smooth
      (f := fun q : ℝ × S.M i × S.M i => ((-(3 * q.1 / 4), q.2.1), (-q.1, q.2.2)))
      (by fun_prop) fun q hq => by
        have h1 := hq.1.1
        have h2 := hq.1.2
        change -m ≤ -q.1 ∧ -q.1 < -(3 * q.1 / 4) ∧ -(3 * q.1 / 4) ≤ -(κ / 2)
        exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hcpt.exists_isMinOn hne hc1
  obtain ⟨q₁, -, hmax⟩ := hcpt.exists_isMaxOn hne hc1
  obtain ⟨q₂, -, hmax2⟩ := hcpt.exists_isMaxOn hne hc2
  set c₀ : ℝ := S.K i q₀.2.1 (-(q₀.1 / 2)) q₀.2.2 (-q₀.1) with hc₀_def
  set C₀ : ℝ := S.K i q₁.2.1 (-(q₁.1 / 2)) q₁.2.2 (-q₁.1) with hC₀_def
  set C₁ : ℝ := S.K i q₂.2.1 (-(3 * q₂.1 / 4)) q₂.2.2 (-q₂.1) with hC₁_def
  have hc₀ : 0 < c₀ := by
    have h1 := hq₀.1.1
    have h2 := hq₀.1.2
    exact hK.positive _ _ (by linarith) (by linarith) (by linarith) _ _
  have hkb : ∀ τ ∈ Icc κ m, ∀ w z : S.M i, S.K i w (-(τ / 2)) z (-τ) ∈ Icc c₀ C₀ :=
    fun τ hτ w z => ⟨isMinOn_iff.1 hmin (τ, w, z) ⟨hτ, mem_univ _⟩,
      isMaxOn_iff.1 hmax (τ, w, z) ⟨hτ, mem_univ _⟩⟩
  have hub : ∀ τ ∈ Icc κ m, ∀ x z : S.M i, S.K i x (-(3 * τ / 4)) z (-τ) ≤ C₁ :=
    fun τ hτ x z => isMaxOn_iff.1 hmax2 (τ, x, z) ⟨hτ, mem_univ _⟩
  -- the uniform constants
  set L₁ : ℝ≥0 := (C₁.toNNReal + 1) * (gaussianSlope * (NNReal.sqrt (Real.toNNReal (κ / 4)))⁻¹)
    with hL₁
  set L₂ : ℝ≥0 := ((Real.log C₀ - Real.log c₀).toNNReal + 1) *
    (gaussianSlope * (NNReal.sqrt (Real.toNNReal (κ / 2)))⁻¹) with hL₂
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ B : ℝ≥0,
      B * (gaussianSlope * (NNReal.sqrt (Real.toNNReal b))⁻¹) ≤
        B * (gaussianSlope * (NNReal.sqrt (Real.toNNReal a))⁻¹) := by
    intro a b ha hab B
    have hpos : 0 < NNReal.sqrt (Real.toNNReal a) :=
      NNReal.sqrt_pos.2 (Real.toNNReal_pos.2 ha)
    have hs : NNReal.sqrt (Real.toNNReal a) ≤ NNReal.sqrt (Real.toNNReal b) :=
      NNReal.sqrt_le_sqrt.2 (Real.toNNReal_le_toNNReal hab)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hs) zero_le) zero_le
  set A : ℝ := (L₁ : ℝ) / c₀ + L₂ + (n : ℝ) / κ with hA
  have hA0 : 0 ≤ A := by positivity
  set η : ℝ := min (κ / 4) (δ / (A + 1)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (div_pos hδ (by linarith))
  have hAη : A * η ≤ δ := by
    calc A * η ≤ A * (δ / (A + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA0
      _ ≤ δ := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
  refine ⟨η, hη0, fun t y ht hW τ hτ => ?_⟩
  have hτ0 : 0 < τ := hκ.trans_le hτ.1
  have hητ : η ≤ κ / 4 := min_le_left _ _
  have hτT : ENNReal.ofReal τ < S.T i := (ENNReal.ofReal_le_ofReal hτ.2).trans_lt hmT
  have ht2 : -(τ / 2) < (t : ℝ) := by linarith [hτ.1]
  have hcore := rowPoleNash_abs_le S i hτ0 hτT hc₀ (hkb τ hτ) (hub τ hτ) t y ht2 hη0.le hW
  have hL₁τ : (((C₁.toNNReal + 1) * (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 4)))⁻¹) :
      ℝ≥0) : ℝ) ≤ L₁ :=
    NNReal.coe_le_coe.2 (hmono (by linarith) (by linarith [hτ.1]) _)
  have hL₂τ : ((((Real.log C₀ - Real.log c₀).toNNReal + 1) *
      (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 2)))⁻¹) : ℝ≥0) : ℝ) ≤ L₂ :=
    NNReal.coe_le_coe.2 (hmono (by linarith) (by linarith [hτ.1]) _)
  -- the normalisation term
  have htn : (t : ℝ) < 0 := t.2.1
  have hb : 0 < 4 * Real.pi * ((t : ℝ) - -τ) := by
    have : 0 < (t : ℝ) - -τ := by linarith [hτ.1]
    positivity
  have hlog : Real.log (4 * Real.pi * τ) - Real.log (4 * Real.pi * ((t : ℝ) - -τ)) ≤
      2 * η / κ := by
    rw [← Real.log_div (by positivity) hb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hb)).trans ?_
    rw [mul_div_mul_left _ _ (by positivity : (4 * Real.pi) ≠ 0),
      div_sub_one (by linarith [hτ.1]), div_le_div_iff₀ (by linarith [hτ.1]) hκ]
    have e1 : 0 < (η + t) * κ := mul_pos (by linarith) hκ
    have e2 : η * (3 * κ / 4) ≤ η * ((t : ℝ) - -τ) :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hη0.le
    nlinarith
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hlog' : (n : ℝ) / 2 * (Real.log (4 * Real.pi * τ) -
      Real.log (4 * Real.pi * ((t : ℝ) - -τ))) ≤ (n : ℝ) / κ * η := by
    calc _ ≤ (n : ℝ) / 2 * (2 * η / κ) := mul_le_mul_of_nonneg_left hlog hn
      _ = (n : ℝ) / κ * η := by ring
  have hfirst : ((((C₁.toNNReal + 1) *
      (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 4)))⁻¹) : ℝ≥0) : ℝ) / c₀ +
      ((((Real.log C₀ - Real.log c₀).toNNReal + 1) *
        (gaussianSlope * (NNReal.sqrt (Real.toNNReal (τ / 2)))⁻¹) : ℝ≥0) : ℝ)) * η ≤
      ((L₁ : ℝ) / c₀ + L₂) * η :=
    mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hL₁τ hc₀.le) hL₂τ)
      hη0.le
  calc _ ≤ _ := hcore
    _ ≤ ((L₁ : ℝ) / c₀ + L₂) * η + (n : ℝ) / κ * η := add_le_add hfirst hlog'
    _ = A * η := by rw [hA]; ring
    _ ≤ δ := hAη

/-- **The entropy half of Lemma 19.1, uniform on compact scales** (`RowBridgePoleNashStatement`;
Bamler III, arXiv:2009.03243v2, Lem 19.1, l.7380–7391). The admissible scales lie in a compact
`[κ, m]` with `m < T_i`: `m = κ⁻¹` if `T_i = ∞`, and `m = T_i / (1 + κ/2)` otherwise. -/
theorem rowBridgePoleNash : RowBridgePoleNashStatement := by
  intro n _ S i κ δ hκ hδ
  by_cases hex : ∃ τ : ℝ, κ ≤ τ ∧ τ ≤ κ⁻¹ ∧ ENNReal.ofReal (τ * (1 + κ)) ≤ S.T i
  swap
  · exact ⟨1, one_pos, fun t y _ _ τ h1 h2 h3 => absurd ⟨τ, h1, h2, h3⟩ hex⟩
  obtain ⟨τ₀, h01, h02, h03⟩ := hex
  obtain ⟨m, hκm, hmT, hm⟩ : ∃ m : ℝ, κ ≤ m ∧ ENNReal.ofReal m < S.T i ∧
      ∀ τ : ℝ, κ ≤ τ → τ ≤ κ⁻¹ → ENNReal.ofReal (τ * (1 + κ)) ≤ S.T i → τ ≤ m := by
    by_cases hT : S.T i = ⊤
    · exact ⟨κ⁻¹, h01.trans h02, by rw [hT]; exact ENNReal.ofReal_lt_top, fun τ _ h _ => h⟩
    · set r := (S.T i).toReal with hr
      have hTr : S.T i = ENNReal.ofReal r := (ENNReal.ofReal_toReal hT).symm
      have hle : ∀ τ : ℝ, ENNReal.ofReal (τ * (1 + κ)) ≤ S.T i → τ * (1 + κ) ≤ r :=
        fun τ h => by
          rw [hTr] at h
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h
      have hr0 := hle τ₀ h03
      have hpos : 0 < τ₀ * (1 + κ) := by
        have : 0 < τ₀ := hκ.trans_le h01
        positivity
      refine ⟨r / (1 + κ / 2), ?_, ?_, fun τ h1 _ h3 => ?_⟩
      · rw [le_div_iff₀ (by positivity)]
        nlinarith
      · rw [hTr]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
          (div_lt_self (by linarith) (by linarith))
      · have := hle τ h3
        rw [le_div_iff₀ (by positivity)]
        nlinarith
  obtain ⟨η, hη, hP⟩ := rowPoleNash_uniform S i hκ hκm hmT hδ
  exact ⟨η, hη, fun t y ht hW τ h1 h2 h3 => hP t y ht hW τ ⟨h1, hm τ h1 h2 h3⟩⟩

end RicciFlow.Bamler.Structure
