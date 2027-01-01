import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Polish

/-!
# Volterra series and kernel algebras

For a bounded bilinear composition on a Banach space, time convolution, iterated corrections with
factorial bounds, the convergent Volterra series `S = R + S # R` with exponential bounds, and
preservation of `e^{-c/t}` smallness. Bounded continuous kernels on a compact space with a finite
measure form a Banach algebra under integral composition.
-/
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

/-! ### The Volterra series of a time convolution

Abstract form of the Duhamel/Levi parametrix iteration (APS step A2). `𝒜` is a Banach space with
a bounded bilinear "composition" `m` (for heat kernels: kernel composition `∫_Y A(x,y) B(y,z) dy`).
For continuous families `A B : ℝ → 𝒜` the time convolution is
`(A # B)(t) = ∫₀ᵗ m (A (t - s)) (B s) ds`. For the error term `R` of a parametrix, the iterates
`R^{#(k+1)}` obey `‖R^{#(k+1)}(t)‖ ≤ C (‖m‖ C)^k t^k / k!`, the Volterra series
`S = Σ_k R^{#(k+1)}` converges uniformly on `[0, T]`, and `S = R + S # R`. -/

namespace Volterra

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] [CompleteSpace 𝒜]
  (m : 𝒜 →L[ℝ] 𝒜 →L[ℝ] 𝒜)

/-- Time convolution `(A # B)(t) = ∫₀ᵗ m (A (t - s)) (B s) ds`. -/
def conv (A B : ℝ → 𝒜) (t : ℝ) : 𝒜 := ∫ s in (0 : ℝ)..t, m (A (t - s)) (B s)

/-- The iterates `iter m R k = R^{#(k+1)}` (`iter 0 = R`, `iter (k+1) = iter k # R`). -/
def iter (R : ℝ → 𝒜) : ℕ → ℝ → 𝒜
  | 0 => R
  | k + 1 => conv m (iter R k) R

omit [CompleteSpace 𝒜] in
theorem iter_zero (R : ℝ → 𝒜) : iter m R 0 = R := rfl

omit [CompleteSpace 𝒜] in
theorem iter_succ (R : ℝ → 𝒜) (k : ℕ) : iter m R (k + 1) = conv m (iter m R k) R := rfl

omit [CompleteSpace 𝒜] in
private theorem continuous_conv_aux {A B : ℝ → 𝒜} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun p : ℝ × ℝ => m (A (p.1 - p.2)) (B p.2)) :=
  (m.continuous.comp (hA.comp (continuous_fst.sub continuous_snd))).clm_apply
    (hB.comp continuous_snd)

omit [CompleteSpace 𝒜] in
theorem continuous_conv_aux' {A B : ℝ → 𝒜} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun p : ℝ × ℝ => m (A (p.1 - p.2)) (B p.2)) :=
  continuous_conv_aux m hA hB

omit [CompleteSpace 𝒜] in
theorem continuous_conv {A B : ℝ → 𝒜} (hA : Continuous A) (hB : Continuous B) :
    Continuous (conv m A B) :=
  continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (f := fun t s => m (A (t - s)) (B s)) (continuous_conv_aux m hA hB) continuous_id

omit [CompleteSpace 𝒜] in
theorem continuous_iter {R : ℝ → 𝒜} (hR : Continuous R) (k : ℕ) : Continuous (iter m R k) := by
  induction k with
  | zero => exact hR
  | succ k ih => exact continuous_conv m ih hR

private theorem integral_sub_pow (t : ℝ) (k : ℕ) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ k = t ^ (k + 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ k) t, sub_self, sub_zero,
    integral_pow]
  simp

omit [CompleteSpace 𝒜] in
/-- **Factorial bound for the Volterra iterates.** -/
theorem norm_iter_le {R : ℝ → 𝒜} {C T : ℝ} (hC : 0 ≤ C) (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iter m R k t‖ ≤ C * (‖m‖ * C) ^ k * t ^ k / k.factorial := by
  induction k generalizing t with
  | zero =>
    show ‖R t‖ ≤ _
    simpa using hb t ht
  | succ k ih =>
    rw [iter_succ, conv]
    have hmC : 0 ≤ ‖m‖ * C := mul_nonneg m.opNorm_nonneg hC
    set c : ℝ := C * (‖m‖ * C) ^ k / k.factorial * (‖m‖ * C) with hc
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖m (iter m R k (t - s)) (R s)‖ ≤ c * (t - s) ^ k := by
      intro s hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h1 := ih hts
      have h2 := hb s hsT
      calc ‖m (iter m R k (t - s)) (R s)‖
          ≤ ‖m‖ * ‖iter m R k (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (C * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg) h2 (norm_nonneg _)
            (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1))
        _ = c * (t - s) ^ k := by rw [hc]; ring
    have hint : IntervalIntegrable (fun s => c * (t - s) ^ k) volume 0 t :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable _ _
    refine (norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt) hint).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_sub_pow, hc, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The Volterra series `S(t) = Σ_k R^{#(k+1)}(t)`. -/
def series (R : ℝ → 𝒜) (t : ℝ) : 𝒜 := ∑' k, iter m R k t

omit [CompleteSpace 𝒜] in
private theorem norm_iter_le' {R : ℝ → 𝒜} {C T : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iter m R k t‖ ≤ C * ((‖m‖ * C * T) ^ k / k.factorial) := by
  have hmC : 0 ≤ ‖m‖ * C := mul_nonneg m.opNorm_nonneg hC
  have hle : ‖m‖ * C * t ≤ ‖m‖ * C * T := mul_le_mul_of_nonneg_left ht.2 hmC
  calc ‖iter m R k t‖ ≤ C * (‖m‖ * C) ^ k * t ^ k / k.factorial := norm_iter_le m hC hb k ht
    _ = C * ((‖m‖ * C * t) ^ k / k.factorial) := by rw [mul_pow]; ring
    _ ≤ C * ((‖m‖ * C * T) ^ k / k.factorial) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hmC ht.1) hle k) (Nat.cast_nonneg _)) hC

theorem summable_iter {R : ℝ → 𝒜} {C T : ℝ} (hC : 0 ≤ C) (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Summable fun k => iter m R k t :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left C)
    fun k => norm_iter_le' m hC hb k ht

omit [CompleteSpace 𝒜] in
/-- The Volterra series is bounded by `C e^{‖m‖ C T}` on `[0, T]`. -/
theorem norm_series_le {R : ℝ → 𝒜} {C T : ℝ} (hC : 0 ≤ C) (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖series m R t‖ ≤ C * Real.exp (‖m‖ * C * T) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left C).hasSum
    fun k => norm_iter_le' m hC hb k ht

theorem continuousOn_series {R : ℝ → 𝒜} (hR : Continuous R) {C T : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C) : ContinuousOn (series m R) (Icc 0 T) :=
  continuousOn_tsum (fun k => (continuous_iter m hR k).continuousOn)
    ((Real.summable_pow_div_factorial _).mul_left C) fun k _ ht => norm_iter_le' m hC hb k ht

/-- **The Volterra equation** `S = R + S # R` on `[0, T]`. -/
theorem series_eq {R : ℝ → 𝒜} (hR : Continuous R) {C T : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    series m R t = R t + conv m (series m R) R t := by
  have hsum := (summable_iter m hC hb ht).hasSum
  rw [series, (summable_iter m hC hb ht).tsum_eq_zero_add, iter_zero]
  congr 1
  have key : HasSum (fun k => conv m (iter m R k) R t) (conv m (series m R) R t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => ‖m‖ * (C * ((‖m‖ * C * T) ^ k / k.factorial)) * C)
      (fun k => ((continuous_conv_aux m (continuous_iter m hR k) hR).comp
        (Continuous.prodMk_right t)).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro k
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc ‖m (iter m R k (t - s)) (R s)‖
          ≤ ‖m‖ * ‖iter m R k (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (C * ((‖m‖ * C * T) ^ k / k.factorial)) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_iter_le' m hC hb k hts) m.opNorm_nonneg)
            (hb s hsT) (norm_nonneg _)
            (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans (norm_iter_le' m hC hb k hts)))
    · exact Eventually.of_forall fun s _ =>
        (((Real.summable_pow_div_factorial _).mul_left C).mul_left ‖m‖).mul_right C
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have h := (summable_iter m hC hb hts).hasSum
      exact ((m.flip (R s)).hasSum h)
  exact key.tsum_eq

end Volterra

namespace Volterra

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜]
  (m : 𝒜 →L[ℝ] 𝒜 →L[ℝ] 𝒜)

private theorem exp_weight_mul_le {c t s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Ioc 0 t) :
    Real.exp (-c / (t - s)) * Real.exp (-c / s) ≤ Real.exp (-c / t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht : 0 < t := hs.1.trans_le hs.2
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h, sub_self, div_zero, zero_add]
  · have h1 : -c / (t - s) ≤ -c / t := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hc (by linarith) (by linarith [hs.1])
    have h2 : -c / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hs.1.le
    linarith

/-- **Exponentially small error terms stay exponentially small**: if `‖R s‖ ≤ C e^{-c/s}` on
`[0, T]`, then `‖R^{#(k+1)}(t)‖ ≤ C (‖m‖ C)^k t^k / k! · e^{-c/t}`. -/
theorem norm_iter_le_exp {R : ℝ → 𝒜} {C c T : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C * Real.exp (-c / s)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖iter m R k t‖ ≤ C * (‖m‖ * C) ^ k * t ^ k / k.factorial * Real.exp (-c / t) := by
  induction k generalizing t with
  | zero =>
    show ‖R t‖ ≤ _
    simpa using hb t ht
  | succ k ih =>
    rw [iter_succ, conv]
    set c' : ℝ := C * (‖m‖ * C) ^ k / k.factorial * (‖m‖ * C) * Real.exp (-c / t) with hc'
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
        ‖m (iter m R k (t - s)) (R s)‖ ≤ c' * (t - s) ^ k := by
      intro s hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h1 := ih hts
      have h2 := hb s hsT
      have hw := exp_weight_mul_le hc hs
      have hA : 0 ≤ C * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial :=
        div_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (mul_nonneg m.opNorm_nonneg hC) _))
          (pow_nonneg (by linarith [hs.2]) _)) (Nat.cast_nonneg _)
      calc ‖m (iter m R k (t - s)) (R s)‖
          ≤ ‖m‖ * ‖iter m R k (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (C * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial * Real.exp (-c / (t - s))) *
              (C * Real.exp (-c / s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg) h2 (norm_nonneg _)
            (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1))
        _ = ‖m‖ * C * (C * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial) *
              (Real.exp (-c / (t - s)) * Real.exp (-c / s)) := by ring
        _ ≤ ‖m‖ * C * (C * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial) * Real.exp (-c / t) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg m.opNorm_nonneg hC) hA)
        _ = c' * (t - s) ^ k := by rw [hc']; ring
    have hint : IntervalIntegrable (fun s => c' * (t - s) ^ k) volume 0 t :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable _ _
    refine (norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt) hint).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x => x ^ k) t, sub_self, sub_zero, integral_pow, hc', Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The Volterra series of an exponentially small error is exponentially small:
`‖S(t)‖ ≤ C e^{‖m‖ C T} e^{-c/t}` on `[0, T]`. -/
theorem norm_series_le_exp {R : ℝ → 𝒜} {C c T : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C * Real.exp (-c / s)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖series m R t‖ ≤ C * Real.exp (‖m‖ * C * T) * Real.exp (-c / t) := by
  have hmC : 0 ≤ ‖m‖ * C := mul_nonneg m.opNorm_nonneg hC
  have hle : ‖m‖ * C * t ≤ ‖m‖ * C * T := mul_le_mul_of_nonneg_left ht.2 hmC
  have hk : ∀ k, ‖iter m R k t‖ ≤ C * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) := by
    intro k
    calc ‖iter m R k t‖
        ≤ C * (‖m‖ * C) ^ k * t ^ k / k.factorial * Real.exp (-c / t) :=
          norm_iter_le_exp m hC hc hb k ht
      _ = C * Real.exp (-c / t) * ((‖m‖ * C * t) ^ k / k.factorial) := by rw [mul_pow]; ring
      _ ≤ C * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg hmC ht.1) hle k) (Nat.cast_nonneg _))
            (mul_nonneg hC (Real.exp_pos _).le)
  have hE : Real.exp (‖m‖ * C * T) = ∑' k : ℕ, (‖m‖ * C * T) ^ k / k.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc ‖series m R t‖
      ≤ ∑' k : ℕ, C * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) :=
        tsum_of_norm_bounded ((Real.summable_pow_div_factorial (‖m‖ * C * T)).mul_left
          (C * Real.exp (-c / t))).hasSum hk
    _ = C * Real.exp (-c / t) * ∑' k : ℕ, (‖m‖ * C * T) ^ k / k.factorial := tsum_mul_left
    _ = C * Real.exp (‖m‖ * C * T) * Real.exp (-c / t) := by rw [hE]; ring

end Volterra

/-! ### Continuous kernels on a compact space and their composition

The Banach space `X × X →ᵇ G` of continuous kernels on a compact metrizable space with a finite
measure, valued in a finite-dimensional space `G` with a bounded bilinear product `c` (for
matrix kernels `G = F →L F` and `c` = composition), and kernel composition
`(A ∘ B)(x, z) = ∫ c (A(x, y)) (B(y, z)) dμ(y)` as a bounded bilinear map of norm `≤ μ(X) ‖c‖`:
the input of the abstract Volterra series. -/

namespace Volterra
open scoped BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (c : G →L[ℝ] G →L[ℝ] G)

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ G] in
private theorem continuous_kernel_integrand (A B : X × X →ᵇ G) :
    Continuous fun q : (X × X) × X => c (A (q.1.1, q.2)) (B (q.2, q.1.2)) :=
  (c.continuous.comp (A.continuous.comp (continuous_fst.fst.prodMk continuous_snd))).clm_apply
    (B.continuous.comp (continuous_snd.prodMk continuous_fst.snd))

omit [FiniteDimensional ℝ G] in
private theorem integrable_kernel_integrand (A B : X × X →ᵇ G) (x z : X) :
    Integrable (fun y => c (A (x, y)) (B (y, z))) μ := by
  have hc : Continuous fun y => c (A (x, y)) (B (y, z)) :=
    (continuous_kernel_integrand c A B).comp
      (continuous_const.prodMk continuous_id : Continuous fun y : X => (((x, z) : X × X), y))
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

/-- Kernel composition `(A ∘ B)(x, z) = ∫ c (A(x, y)) (B(y, z)) dμ(y)`. -/
def kernelCompFun (A B : X × X →ᵇ G) : X × X →ᵇ G :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => ∫ y, c (A (p.1, y)) (B (y, p.2)) ∂μ, by
      have h := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun (p : X × X) (y : X) => c (A (p.1, y)) (B (y, p.2)))
        (continuous_kernel_integrand c A B) isCompact_univ
      simpa [Measure.restrict_univ] using h⟩

theorem kernelCompFun_apply (A B : X × X →ᵇ G) (x z : X) :
    kernelCompFun μ c A B (x, z) = ∫ y, c (A (x, y)) (B (y, z)) ∂μ := rfl

theorem norm_kernelCompFun_le (A B : X × X →ᵇ G) :
    ‖kernelCompFun μ c A B‖ ≤ μ.real univ * ‖c‖ * ‖A‖ * ‖B‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  obtain ⟨x, z⟩ := p
  rw [kernelCompFun_apply]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => c (A (x, y)) (B (y, z))) (C := ‖c‖ * ‖A‖ * ‖B‖)
    (Eventually.of_forall fun y => (c.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm _) c.opNorm_nonneg)
        (B.norm_coe_le_norm _) (norm_nonneg _)
        (mul_nonneg c.opNorm_nonneg (norm_nonneg A))))
  linarith [h, show ‖c‖ * ‖A‖ * ‖B‖ * μ.real univ = μ.real univ * ‖c‖ * ‖A‖ * ‖B‖ by ring]

/-- Kernel composition as a bounded bilinear map, of norm `≤ μ(X) ‖c‖`. -/
def kernelComp : (X × X →ᵇ G) →L[ℝ] (X × X →ᵇ G) →L[ℝ] (X × X →ᵇ G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (kernelCompFun μ c)
      (fun A₁ A₂ B => by
        refine BoundedContinuousFunction.ext fun p => ?_
        show ∫ y, c ((A₁ + A₂) (p.1, y)) (B (y, p.2)) ∂μ =
          ∫ y, c (A₁ (p.1, y)) (B (y, p.2)) ∂μ + ∫ y, c (A₂ (p.1, y)) (B (y, p.2)) ∂μ
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add,
          add_apply]
        exact integral_add (integrable_kernel_integrand μ c A₁ B p.1 p.2)
          (integrable_kernel_integrand μ c A₂ B p.1 p.2))
      (fun r A B => by
        refine BoundedContinuousFunction.ext fun p => ?_
        show ∫ y, c ((r • A) (p.1, y)) (B (y, p.2)) ∂μ = r • ∫ y, c (A (p.1, y)) (B (y, p.2)) ∂μ
        simp only [BoundedContinuousFunction.coe_smul, map_smul,
          smul_apply]
        exact integral_smul r _)
      (fun A B₁ B₂ => by
        refine BoundedContinuousFunction.ext fun p => ?_
        show ∫ y, c (A (p.1, y)) ((B₁ + B₂) (y, p.2)) ∂μ =
          ∫ y, c (A (p.1, y)) (B₁ (y, p.2)) ∂μ + ∫ y, c (A (p.1, y)) (B₂ (y, p.2)) ∂μ
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add]
        exact integral_add (integrable_kernel_integrand μ c A B₁ p.1 p.2)
          (integrable_kernel_integrand μ c A B₂ p.1 p.2))
      (fun r A B => by
        refine BoundedContinuousFunction.ext fun p => ?_
        show ∫ y, c (A (p.1, y)) ((r • B) (y, p.2)) ∂μ = r • ∫ y, c (A (p.1, y)) (B (y, p.2)) ∂μ
        simp only [BoundedContinuousFunction.coe_smul, map_smul]
        exact integral_smul r _))
    (μ.real univ * ‖c‖) (fun A B => by
      rw [mul_assoc (μ.real univ)]
      simpa [mul_assoc] using norm_kernelCompFun_le μ c A B)

theorem kernelComp_apply (A B : X × X →ᵇ G) (x z : X) :
    kernelComp μ c A B (x, z) = ∫ y, c (A (x, y)) (B (y, z)) ∂μ := rfl

theorem norm_kernelComp_le : ‖kernelComp μ c‖ ≤ μ.real univ * ‖c‖ :=
  LinearMap.mkContinuous₂_norm_le _ (mul_nonneg measureReal_nonneg c.opNorm_nonneg) _

/-- Pointwise form of the kernel time convolution:
`(A # B)(t)(x, z) = ∫₀ᵗ ∫ c (A(t-s)(x, y)) (B(s)(y, z)) dμ(y) ds`. -/
theorem conv_kernelComp_apply {A B : ℝ → X × X →ᵇ G} (hA : Continuous A)
    (hB : Continuous B) (t : ℝ) (x z : X) :
    conv (kernelComp μ c) A B t (x, z) =
      ∫ s in (0 : ℝ)..t, ∫ y, c (A (t - s) (x, y)) (B s (y, z)) ∂μ := by
  have hint : IntervalIntegrable (fun s => kernelComp μ c (A (t - s)) (B s)) volume 0 t :=
    ((continuous_conv_aux' (kernelComp μ c) hA hB).comp
      (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (t, s))).intervalIntegrable _ _
  exact ((BoundedContinuousFunction.evalCLM ℝ ((x, z) : X × X)).intervalIntegral_comp_comm hint).symm

end Volterra

end IndexTheory
