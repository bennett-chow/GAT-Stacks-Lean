/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramNormalizerComparison
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strict polynomial norm reserve on a supplied closed strong branch

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_Transformation_Theorem`, `eq_ONB_y`, `propty_y_p_3`, and
`Cl_slow_poly_a,b`. The finite-chain argument derives the initial reserve
from the original delta data and retains the supplied eta normalizer.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w
namespace RicciFlow.Bamler.Structure

-- Cauchy–Schwarz in the actual Euclidean model; the empty rank is included.
private theorem reserve_entry_operator_bound {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ i j, |D i j| ≤ ε) :
    ‖D‖ ≤ (k : ℝ) * ε := by
  classical
  change ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D‖ ≤ _
  apply (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D).opNorm_le_bound (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hrow (i : Fin k) : (∑ j, D i j * x j) ^ 2 ≤
      (k : ℝ) * ε ^ 2 * ‖x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) (fun j => x j)
    have hs : ∑ j, D i j ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin k, ε ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          nlinarith [hD i j, abs_nonneg (D i j), sq_abs (D i j)]
        _ = _ := by simp
    have hx : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using x.norm_sq_eq.symm
    rw [hx] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  calc
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D x‖ ^ 2 = ∑ i, (∑ j, D i j * x j) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin k, (k : ℝ) * ε ^ 2 * ‖x‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = ((k : ℝ) * ε * ‖x‖) ^ 2 := by simp; ring

private theorem reserve_ratio_numeric {C η : ℝ} (hη : 0 < η)
    (hcap : C * η ≤ 1 / 8) : 1 + C * η ^ 2 ≤ Real.rpow 2 η := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have he := Real.add_one_le_exp (Real.log 2 * η)
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc := mul_le_mul_of_nonneg_right hcap hη.le
  nlinarith [mul_le_mul_of_nonneg_right hlog hη.le]

private theorem reserve_normalizer_unique {k : ℕ}
    {G A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A)
    (hB : IsPositiveLowerGramNormalizer G B) : A = B := by
  let := invertibleOfRightInverse A (G * A.transpose)
    (by simpa only [Matrix.mul_assoc] using hA.2.2)
  have hG : G.PosDef := by
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible A)).mp
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA.2.2] using
      (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef)
  obtain ⟨P, _, hu⟩ := existsUnique_positiveLowerGramNormalizer G hG
  exact (hu A hA).trans (hu B hB).symm

private theorem reserve_finite_chain (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) (hstep : ∀ j < m, f j ≤ t * f (j + 1)) :
    f 0 ≤ t ^ m * f m := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hf : f 1 ≤ t ^ m * f (m + 1) :=
      ih (fun j => f (j + 1)) (fun j hj => hstep (j + 1) (by omega))
    calc
      f 0 ≤ t * f 1 := hstep 0 (by omega)
      _ ≤ t * (t ^ m * f (m + 1)) := mul_le_mul_of_nonneg_left hf ht
      _ = t ^ (m + 1) * f (m + 1) := by rw [pow_succ]; ring

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- The absolute budget controls the average only after actual integrability.
private theorem reserve_signed_average
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T q : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc s d ×ˢ univ)) (i j : Fin k)
    (hbudget : (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
        ∂conjugateKernelMeasure g K T p t) ≤ q) :
    |((d - s)⁻¹ • gradientGram g K T p s d y) i j - (if i = j then 1 else 0)| ≤
      q / (d - s) := by
  classical
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let c : ℝ := if i = j then 1 else 0
  have htime : Icc s d ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hm (y i) (y j) (hy i) (hy j)
  have hspace (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hFc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean : ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
      hTb p htime F hFc
  have habsmean : ContinuousOn (fun t => ∫ x, |F t x - c| ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
      hTb p htime (fun t x => |F t x - c|) (hFc.sub continuousOn_const).abs
  have hsub (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, F t x ∂ν t) - c = ∫ x, (F t x - c) ∂ν t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    rw [integral_sub (hspace t ht) (integrable_const c), integral_const]
    simp only [probReal_univ, one_smul]
  have hid : (∫ t in s..d, ∫ x, F t x ∂ν t) - (d - s) * c =
      ∫ t in s..d, ∫ x, (F t x - c) ∂ν t := by
    have hc : (∫ _t in s..d, c) = (d - s) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc, ← intervalIntegral.integral_sub
      (hmean.intervalIntegrable_of_Icc hsd.le) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hsub t (by simpa only [uIcc_of_le hsd.le] using ht)
  have habs : |(∫ t in s..d, ∫ x, F t x ∂ν t) - (d - s) * c| ≤ q := by
    rw [hid]
    apply ((intervalIntegral.abs_integral_le_integral_abs hsd.le).trans ?_).trans hbudget
    calc
      _ = ∫ t in s..d, |(∫ x, F t x ∂ν t) - c| := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact congrArg abs (hsub t (by simpa only [uIcc_of_le hsd.le] using ht)).symm
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hsd.le
          ((hmean.sub continuousOn_const).abs.intervalIntegrable_of_Icc hsd.le)
          (habsmean.intervalIntegrable_of_Icc hsd.le)
        intro t ht
        change |(∫ x, F t x ∂ν t) - c| ≤ ∫ x, |F t x - c| ∂ν t
        rw [hsub t ht]
        exact abs_integral_le_integral_abs
  have hell : 0 < d - s := sub_pos.mpr hsd
  have hnormal : |((d - s)⁻¹ • gradientGram g K T p s d y) i j - c| =
      (d - s)⁻¹ * |(∫ t in s..d, ∫ x, F t x ∂ν t) - (d - s) * c| := by
    change |(d - s)⁻¹ * (∫ t in s..d, ∫ x, F t x ∂ν t) - c| = _
    calc
      _ = |(d - s)⁻¹ * ((∫ t in s..d, ∫ x, F t x ∂ν t) - (d - s) * c)| := by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
      _ = _ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hell)]
  change |((d - s)⁻¹ • gradientGram g K T p s d y) i j - c| ≤ _
  rw [hnormal, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hell.le)

-- Restrict the ORIGINAL delta absolute budget, retaining the eta average.
private theorem reserve_initial_entry_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T δ η r₀ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr₀ : 0 < r₀)
    (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : IsStrongSplittingMap g K T δ r₀ p y) (i j : Fin k) :
    |averagedSplittingGram g K T η r₀ p y i j - (if i = j then 1 else 0)| ≤
      δ / (η⁻¹ - η) := by
  have hηpos : 0 < η := hδ.trans_le hδη
  obtain ⟨horder, hterminal⟩ := splitting_time_order (T := T) hηpos hη hr₀
  have hstart : splittingStart T δ r₀ ≤ splittingStart T η r₀ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ hδη) (sq_nonneg r₀)) T
  have hend : splittingEnd T η r₀ ≤ splittingEnd T δ r₀ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r₀)) T
  have hys (i : Fin k) := (hy.smooth i).mono
    (prod_mono (Icc_subset_Icc hstart hend) Subset.rfl)
  have hbudget := (hy.isWeakSplittingMap hδ (hδη.trans_lt hη) hr₀).gram_integral_le_subband
    hK hg has hTb hδ (hδη.trans_lt hη) hr₀
      hstart horder.le hend i j
  have hh := reserve_signed_average hK hg (has.trans hstart) horder hterminal hTb
    p y hys i j hbudget
  have hlen : splittingEnd T η r₀ - splittingStart T η r₀ =
      (η⁻¹ - η) * r₀ ^ 2 := by
    simp only [splittingEnd, splittingStart]
    ring
  have havg : (splittingEnd T η r₀ - splittingStart T η r₀)⁻¹ •
      gradientGram g K T p (splittingStart T η r₀) (splittingEnd T η r₀) y =
      averagedSplittingGram g K T η r₀ p y := by
    ext l m
    simp only [hlen, Matrix.smul_apply, smul_eq_mul, gradientGram, averagedSplittingGram]
  rw [havg, hlen] at hh
  have hcancel : δ * r₀ ^ 2 / ((η⁻¹ - η) * r₀ ^ 2) = δ / (η⁻¹ - η) := by
    field_simp [hr₀.ne']
  exact hh.trans_eq hcancel

set_option maxHeartbeats 800000 in
-- Uniform-rank normalizer reconstruction requires a long dependent reduction.
/-- The actual positive lower normalizer at a positive lower endpoint has
strict polynomial norm reserve on a supplied strong normalized branch.
The initial reserve is derived from the original delta-strong map. -/
theorem positiveLowerSplittingGramNormalizer_norm_lt_of_strong_branch :
∀ n : ℕ, ∃ η₀ : ℝ,
  0 < η₀ ∧ η₀ ≤ 1 / 10 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ η / 4 →
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T r₀ : ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
  a ≤ splittingStart T δ r₀ → T ≤ b → 0 < r₀ →
  ∀ (p : M) (k : ℕ), k ≤ n →
  ∀ y : Fin k → ℝ → M → ℝ,
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) →
  IsStrongSplittingMap g K T δ r₀ p y →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
  ∀ A : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A →
  (∀ r ∈ Icc ρ r₀, ∃ B : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) B ∧
    IsStrongSplittingMap g K T η r p (splittingLinearAction B y)) →
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
    10 * Real.rpow (ρ / r₀) (-η)
 := by
  classical
  intro n
  obtain ⟨C, θ, hC, hθ, hθsmall, hcap, hcompare⟩ :=
    positiveLowerSplittingGramNormalizer_comparable_radii.{u, v, w} n
  obtain ⟨d, L, hd, hdhalf, _hL, hlocal⟩ :=
    exists_positiveLowerGramNormalizer_local_bounds n
  let N : ℝ := (n : ℝ) + 1
  let η₀ : ℝ := min θ (Real.sqrt (d / N))
  have hN : 1 ≤ N := by dsimp [N]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hNp : 0 < N := by linarith
  refine ⟨η₀, by dsimp [η₀]; positivity, (min_le_left _ _).trans hθsmall, ?_⟩
  intro η hη hηbound δ hδ hδη E H M _ _ _ _ I _ _ _ _ _ _
    g K a b T r₀ hK hg has hTb hr₀ p k hk y hy hstrong ρ hρ hρr₀ A hA hbranch
  have hηθ : η ≤ θ := hηbound.trans (min_le_left _ _)
  have hη10 : η ≤ 1 / 10 := hηθ.trans hθsmall
  have hη1 : η < 1 := by linarith
  have hδη' : δ ≤ η := by linarith
  have hLength : 0 < η⁻¹ - η := sub_pos.mpr (hη1.trans ((one_lt_inv₀ hη).mpr hη1))
  have hroot : η ≤ Real.sqrt (d / N) := hηbound.trans (min_le_right _ _)
  have hηsq : η ^ 2 ≤ d / N := by
    have hh := (sq_le_sq₀ hη.le (Real.sqrt_nonneg _)).mpr hroot
    rwa [Real.sq_sqrt (by positivity)] at hh
  have hNη : N * η ^ 2 ≤ d := by
    have hh := (le_div_iff₀ hNp).mp hηsq
    nlinarith only [hh]
  have hkN : (k : ℝ) ≤ N := by
    have hh : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    dsimp [N]
    linarith
  have hLengthEta : (η⁻¹ - η) * η = 1 - η ^ 2 := by field_simp [hη.ne']
  have he : δ / (η⁻¹ - η) ≤ η ^ 2 / 2 := by
    apply (div_le_iff₀ hLength).mpr
    have hh : (1 : ℝ) / 2 ≤ (η⁻¹ - η) * η := by rw [hLengthEta]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh hη.le]
  have hke : (k : ℝ) * (δ / (η⁻¹ - η)) ≤ d / 2 := by
    calc
      _ ≤ (k : ℝ) * (η ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)
      _ ≤ N * η ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hkN (sq_nonneg η)]
      _ ≤ d / 2 := by linarith
  have hmargin : (k : ℝ) * δ < η⁻¹ - η := by
    have hh : (k : ℝ) * (δ / (η⁻¹ - η)) < 1 := by linarith
    rw [← mul_div_assoc, div_lt_one hLength] at hh
    exact hh
  have hG : (averagedSplittingGram g K T η r₀ p y).PosDef :=
    averagedSplittingGram_posDef_of_strong g K a b T p δ η r₀ k y
      hK hg hδ hδη' hη1 hr₀ has hTb hmargin hstrong
  have hGnorm : ‖averagedSplittingGram g K T η r₀ p y - 1‖ ≤ d := by
    have hh := reserve_entry_operator_bound
      (averagedSplittingGram g K T η r₀ p y - 1) (div_nonneg hδ.le hLength.le) (by
        intro i j
        simpa only [Matrix.sub_apply, Matrix.one_apply] using
          reserve_initial_entry_bound hK hg has hTb hδ hδη' hη1 hr₀ p y hstrong i j)
    exact hh.trans (hke.trans (by linarith))
  have hinitial (B : Matrix (Fin k) (Fin k) ℝ)
      (hB : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r₀ p y) B) :
      ‖B‖ ≤ 2 :=
    (hlocal k hk _ B hG hB.1 hB.2.1 hB.2.2 hGnorm).2.2.1
  have hpower : Real.rpow (ρ / r₀) (-η) = Real.rpow (r₀ / ρ) η := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_neg_eq_inv_rpow, inv_div]
  change ‖A‖ < 10 * Real.rpow (ρ / r₀) (-η)
  rw [hpower]
  by_cases heq : ρ = r₀
  · subst ρ
    have hh := hinitial A hA
    simpa only [Real.rpow_eq_pow, div_self hr₀.ne', Real.one_rpow, mul_one] using
      (lt_of_le_of_lt hh (by norm_num : (2 : ℝ) < 10))
  have hρlt : ρ < r₀ := lt_of_le_of_ne hρr₀ heq
  have hcapη : C * η ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hηθ (by linarith)).trans hcap
  have hstep (r r' : ℝ) (hr : r ∈ Icc ρ r₀) (hr' : r' ∈ Icc ρ r₀)
      (hlo : r ≤ r') (hhi : r' ≤ 2 * r)
      (B B' : Matrix (Fin k) (Fin k) ℝ)
      (hB : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) B)
      (hB' : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r' p y) B')
      (hstrongB : IsStrongSplittingMap g K T η r p (splittingLinearAction B y))
      (hstrongB' : IsStrongSplittingMap g K T η r' p (splittingLinearAction B' y)) :
      ‖B‖ ≤ Real.rpow 2 η * ‖B'‖ := by
    have hrpos : 0 < r := hρ.trans_le hr.1
    have hr'pos : 0 < r' := hρ.trans_le hr'.1
    have herr := (hcompare η hη hηθ δ hδ hδη E H M I g K a b T r₀
      hK hg has hTb hr₀ p k hk y hy r r' hrpos hr.2 hr'pos hr'.2
      (by linarith) hhi B B' hB hB' hstrongB hstrongB').1
    change ‖B * B'⁻¹ - 1‖ ≤ C * η ^ 2 at herr
    have hI : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
      change ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) 1‖ ≤ 1
      simpa only [map_one, ContinuousLinearMap.one_def] using
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)))
    have hratio : ‖B * B'⁻¹‖ ≤ Real.rpow 2 η := by
      have hh := norm_add_le (B * B'⁻¹ - 1) (1 : Matrix (Fin k) (Fin k) ℝ)
      rw [sub_add_cancel] at hh
      exact (show ‖B * B'⁻¹‖ ≤ 1 + C * η ^ 2 by linarith).trans
        (reserve_ratio_numeric hη hcapη)
    let := invertibleOfRightInverse B' ((averagedSplittingGram g K T η r' p y) * B'.transpose)
      (by simpa only [Matrix.mul_assoc] using hB'.2.2)
    calc
      ‖B‖ = ‖(B * B'⁻¹) * B'‖ := by rw [Matrix.inv_mul_cancel_right_of_invertible]
      _ ≤ ‖B * B'⁻¹‖ * ‖B'‖ := norm_mul_le _ _
      _ ≤ Real.rpow 2 η * ‖B'‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have hex : ∃ m : ℕ, r₀ ≤ (2 : ℝ) ^ m * ρ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r₀ / ρ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, ((div_lt_iff₀ hρ).mp hm).le⟩
  let m := Nat.find hex
  have hm : r₀ ≤ (2 : ℝ) ^ m * ρ := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    simp only [hm0, pow_zero, one_mul] at hm
    exact (not_le_of_gt hρlt) hm
  have hprev : (2 : ℝ) ^ (m - 1) * ρ < r₀ := by
    exact lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))
  have hpowm : (2 : ℝ) ^ m < 2 * (r₀ / ρ) := by
    have he : m = (m - 1) + 1 := by omega
    rw [he, pow_succ, ← mul_div_assoc]
    apply (lt_div_iff₀ hρ).mpr
    nlinarith only [hprev]
  let s : ℕ → ℝ := fun j => min ((2 : ℝ) ^ j * ρ) r₀
  have hs (j : ℕ) : s j ∈ Icc ρ r₀ := by
    have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact ⟨le_min (by nlinarith) hρr₀, min_le_right _ _⟩
  have hs0 : s 0 = ρ := by dsimp [s]; simp [min_eq_left hρr₀]
  have hsm : s m = r₀ := min_eq_right hm
  have hsstep (j : ℕ) : s j ≤ s (j + 1) ∧ s (j + 1) ≤ 2 * s j := by
    have hp : (0 : ℝ) ≤ 2 ^ j * ρ := by positivity
    dsimp [s]
    rw [pow_succ]
    constructor
    · exact min_le_min (by nlinarith) le_rfl
    · by_cases hj : (2 : ℝ) ^ j * ρ ≤ r₀
      · rw [min_eq_left hj]
        exact (min_le_left _ _).trans_eq (by ring)
      · rw [min_eq_right (le_of_not_ge hj)]
        exact (min_le_right _ _).trans (by linarith)
  choose B hBn hBs using fun j => hbranch (s j) (hs j)
  have hB0 : B 0 = A := reserve_normalizer_unique (by simpa only [hs0] using hBn 0) hA
  have hBm : ‖B m‖ ≤ 2 := hinitial (B m) (by simpa only [hsm] using hBn m)
  have hchain : ‖B 0‖ ≤ (Real.rpow 2 η) ^ m * ‖B m‖ := by
    apply reserve_finite_chain (fun j => ‖B j‖) (Real.rpow_nonneg (by norm_num) η) m
    intro j _hj
    exact hstep (s j) (s (j + 1)) (hs j) (hs (j + 1))
      (hsstep j).1 (hsstep j).2 (B j) (B (j + 1)) (hBn j) (hBn (j + 1)) (hBs j) (hBs (j + 1))
  have htwo : Real.rpow 2 η ≤ 2 := by
    calc
      _ ≤ Real.rpow 2 1 := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1.le
      _ = 2 := Real.rpow_one _
  have hchainpow : (Real.rpow 2 η) ^ m ≤ 2 * Real.rpow (r₀ / ρ) η := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * (r₀ / ρ)) ^ η := Real.rpow_le_rpow (by positivity) hpowm.le hη.le
      _ = (2 : ℝ) ^ η * (r₀ / ρ) ^ η := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (r₀ / ρ) ^ η := mul_le_mul_of_nonneg_right htwo (by positivity)
  have hfinal : ‖A‖ ≤ 4 * Real.rpow (r₀ / ρ) η := by
    rw [← hB0]
    calc
      _ ≤ (Real.rpow 2 η) ^ m * ‖B m‖ := hchain
      _ ≤ (2 * Real.rpow (r₀ / ρ) η) * 2 :=
        mul_le_mul hchainpow hBm (norm_nonneg _)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hr₀.le hρ.le) η))
      _ = _ := by ring
  have hp : 0 < Real.rpow (r₀ / ρ) η := Real.rpow_pos_of_pos (div_pos hr₀ hρ) η
  exact hfinal.trans_lt (by nlinarith)

end RicciFlow.Bamler.Structure
