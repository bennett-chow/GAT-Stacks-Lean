/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenBranchBounds
import RicciFlow.Bamler.Structure.SplittingGramNormalizerComparison
import RicciFlow.Bamler.Structure.SplittingGramRelativeGrowth

/-! # Relative growth of the normalizers on a strong branch, with branch smoothness only

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_slow_poly_a,c` (lines 6205–6215).
This file proves the child `BranchBoundsRelativeGrowthStatement` and hence the frozen
`SplitPrefixBranchBoundsStatementGen` (`splitPrefixBranchBoundsGen`).

The proofs are those of `positiveLowerSplittingGramNormalizer_comparable_radii` and
`positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch` (whose helpers are
private there and are repeated here), with one change: the smoothness of the coordinates on
the common slab `[T - r² / (4 η), T - 4 η r²]` is derived from the strong map `A y` and
`y = A⁻¹ (A y)`, instead of from a hypothesis on `[T - r₀² / δ, T]`. The kernel slab is only
required to reach the `η`-bands of the compared radii.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u uE v w
namespace RicciFlow.Bamler.Structure

-- Cauchy–Schwarz in the actual Euclidean model; the empty rank is included.
private theorem entry_operator_bound {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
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

private theorem lower_product_diagonal {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin k) :
    (A * B) i i = A i i * B i i := by
  classical
  change ∑ j, A i j * B j i = _
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hB h, mul_zero]
    · rw [hA h, zero_mul]
  · simp

-- Local proof normalizers identify the SAME supplied A and B by uniqueness.
private theorem common_normalizer_ratios {k : ℕ}
    {G GA GB HA HB A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer GA A)
    (hB : IsPositiveLowerGramNormalizer GB B)
    (hHA : HA.PosDef) (hHB : HB.PosDef)
    (hcovA : HA = A * G * A.transpose) (hcovB : HB = B * G * B.transpose)
    {L e : ℝ}
    (hb : ∀ H P : Matrix (Fin k) (Fin k) ℝ,
      H.PosDef → IsPositiveLowerGramNormalizer H P →
      ‖H - 1‖ ≤ e →
      ‖P - 1‖ ≤ L * e ∧ ‖P⁻¹ - 1‖ ≤ L * e ∧ ‖P‖ ≤ 2 ∧ ‖P⁻¹‖ ≤ 2)
    (hnA : ‖HA - 1‖ ≤ e) (hnB : ‖HB - 1‖ ≤ e) :
    ‖A * B⁻¹ - 1‖ ≤ 3 * L * e ∧ ‖B * A⁻¹ - 1‖ ≤ 3 * L * e := by
  classical
  let := invertibleOfRightInverse A (GA * A.transpose)
    (by simpa only [Matrix.mul_assoc] using hA.2.2)
  let := invertibleOfRightInverse B (GB * B.transpose)
    (by simpa only [Matrix.mul_assoc] using hB.2.2)
  have hG : G.PosDef := by
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible A)).mp
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← hcovA] using hHA
  obtain ⟨P, hP, _⟩ := existsUnique_positiveLowerGramNormalizer HA hHA
  obtain ⟨Q, hQ, _⟩ := existsUnique_positiveLowerGramNormalizer HB hHB
  let := invertibleOfRightInverse P (HA * P.transpose)
    (by simpa only [Matrix.mul_assoc] using hP.2.2)
  let := invertibleOfRightInverse Q (HB * Q.transpose)
    (by simpa only [Matrix.mul_assoc] using hQ.2.2)
  have hPA : IsPositiveLowerGramNormalizer G (P * A) := by
    refine ⟨hP.1.mul hA.1, fun i => ?_, ?_⟩
    · rw [lower_product_diagonal hP.1 hA.1]
      exact mul_pos (hP.2.1 i) (hA.2.1 i)
    · simpa only [Matrix.transpose_mul, Matrix.mul_assoc, hcovA] using hP.2.2
  have hQB : IsPositiveLowerGramNormalizer G (Q * B) := by
    refine ⟨hQ.1.mul hB.1, fun i => ?_, ?_⟩
    · rw [lower_product_diagonal hQ.1 hB.1]
      exact mul_pos (hQ.2.1 i) (hB.2.1 i)
    · simpa only [Matrix.transpose_mul, Matrix.mul_assoc, hcovB] using hQ.2.2
  obtain ⟨R, _, hu⟩ := existsUnique_positiveLowerGramNormalizer G hG
  have heq : P * A = Q * B := (hu _ hPA).trans (hu _ hQB).symm
  have hAB : A * B⁻¹ = P⁻¹ * Q := by
    have hh := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => P⁻¹ * X * B⁻¹) heq
    simpa only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
      Matrix.mul_inv_of_invertible, Matrix.mul_one] using hh
  have hBA : B * A⁻¹ = Q⁻¹ * P := by
    have hh := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => Q⁻¹ * X * A⁻¹) heq.symm
    simpa only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
      Matrix.mul_inv_of_invertible, Matrix.mul_one] using hh
  have hp := hb HA P hHA hP hnA
  have hq := hb HB Q hHB hQ hnB
  have hest (U V : Matrix (Fin k) (Fin k) ℝ)
      (hU : ‖U‖ ≤ 2) (hUe : ‖U - 1‖ ≤ L * e) (hVe : ‖V - 1‖ ≤ L * e) :
      ‖U * V - 1‖ ≤ 3 * L * e := by
    calc
      _ = ‖U * (V - 1) + (U - 1)‖ := by congr 1; noncomm_ring
      _ ≤ ‖U‖ * ‖V - 1‖ + ‖U - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ 2 * (L * e) + L * e := by gcongr
      _ = _ := by ring
  rw [hAB, hBA]
  exact ⟨hest P⁻¹ Q hp.2.2.2 hp.2.1 hq.1,
    hest Q⁻¹ P hq.2.2.2 hq.2.1 hp.1⟩


section Growth
variable {E : Type uE} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- The absolute budget controls the average only after actual integrability.
private theorem common_average_entry_bound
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

private theorem common_average_covariance
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc s d ×ˢ univ)) (A : Matrix (Fin k) (Fin k) ℝ) :
    (d - s)⁻¹ • gradientGram g K T p s d (splittingLinearAction A y) =
      A * ((d - s)⁻¹ • gradientGram g K T p s d y) * A.transpose := by
  classical
  ext i j
  have ha (l : Fin k) (t : ℝ) : splittingLinearAction A y l t = ∑ m, A l m • y m t := by
    ext x
    simp [splittingLinearAction]
  have hh := integral_gradient_pairing_sum_smul hK hg has hsd hdT hTb p y hy (A i) (A j)
  simp_rw [← ha] at hh
  simp only [Matrix.smul_apply, smul_eq_mul, gradientGram] at *
  rw [hh]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_apply, smul_eq_mul, gradientGram]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring


private theorem common_slab_arithmetic {T η r r' : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 10) (hr : 0 < r) (hr' : 0 < r')
    (hlo : r / 2 ≤ r') (hhi : r' ≤ 2 * r) :
    let s := T - r ^ 2 / (4 * η)
    let d := T - 4 * η * r ^ 2
    splittingStart T η r ≤ s ∧ splittingStart T η r' ≤ s ∧
      s < d ∧ d ≤ splittingEnd T η r ∧ d ≤ splittingEnd T η r' ∧
      d < T ∧ r ^ 2 ≤ 8 * η * (d - s) := by
  dsimp only
  have hsqr : r ^ 2 / 4 ≤ r' ^ 2 := by nlinarith
  have hsqr' : r' ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  have hηsq : η ^ 2 ≤ 1 / 100 := by nlinarith
  have hsr : r ^ 2 / (4 * η) ≤ η⁻¹ * r ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * η)).mpr
    field_simp
    nlinarith [sq_nonneg r]
  have hsr' : r ^ 2 / (4 * η) ≤ η⁻¹ * r' ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * η)).mpr
    field_simp
    nlinarith
  have hlen : (T - 4 * η * r ^ 2) - (T - r ^ 2 / (4 * η)) =
      (1 - 16 * η ^ 2) * r ^ 2 / (4 * η) := by field_simp; ring
  have hlength : r ^ 2 ≤ 8 * η *
      ((T - 4 * η * r ^ 2) - (T - r ^ 2 / (4 * η))) := by
    rw [hlen]
    have heq : 8 * η * ((1 - 16 * η ^ 2) * r ^ 2 / (4 * η)) =
        2 * (1 - 16 * η ^ 2) * r ^ 2 := by field_simp; ring
    rw [heq]
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - 32 * η ^ 2) (sq_nonneg r)]
  refine ⟨sub_le_sub_left hsr T, sub_le_sub_left hsr' T, ?_, ?_, ?_, ?_, hlength⟩
  · have hp := sq_pos_of_pos hr
    have hh : 0 < (T - 4 * η * r ^ 2) - (T - r ^ 2 / (4 * η)) := by
      nlinarith
    exact sub_pos.mp hh
  · dsimp only [splittingEnd]
    nlinarith [mul_pos hη (sq_pos_of_pos hr)]
  · dsimp only [splittingEnd]
    have hh := sub_le_sub_left (mul_le_mul_of_nonneg_left hsqr' hη.le) T
    nlinarith only [hh]
  · exact sub_lt_self _ (by positivity)


/-- The actual positive lower normalizers at two comparable positive radii
have both Euclidean ratio errors bounded quadratically in the same accuracy; the kernel
slab only reaches the two `η`-bands and no smoothness outside them is assumed. -/
private theorem bb_comparable_radii :
∀ n : ℕ, ∃ C η₀ : ℝ,
  1 ≤ C ∧ 0 < η₀ ∧ η₀ ≤ 1 / 10 ∧ C * η₀ ≤ 1 / 8 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ (E : Type uE) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b → T ≤ b →
  ∀ (p : M) (k : ℕ), k ≤ n →
  ∀ y : Fin k → ℝ → M → ℝ,
  ∀ r r' : ℝ, 0 < r → 0 < r' →
    a ≤ splittingStart T η r → a ≤ splittingStart T η r' →
    r / 2 ≤ r' → r' ≤ 2 * r →
  ∀ A B : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) A →
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r' p y) B →
  IsStrongSplittingMap g K T η r p (splittingLinearAction A y) →
  IsStrongSplittingMap g K T η r' p (splittingLinearAction B y) →
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A * B⁻¹ - 1)‖ ≤ C * η ^ 2 ∧
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (B * A⁻¹ - 1)‖ ≤ C * η ^ 2 := by
  classical
  intro n
  obtain ⟨d₀, L, hd₀, hdhalf, hL, hlocal⟩ :=
    exists_positiveLowerGramNormalizer_local_bounds n
  let N : ℝ := (n : ℝ) + 1
  let C : ℝ := 96 * N * L
  let η₀ : ℝ := min (1 / 10) (min (Real.sqrt (d₀ / (32 * N))) (1 / (8 * C)))
  have hN : 1 ≤ N := by dsimp [N]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hNp : 0 < N := by linarith
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hL)]
  have hCp : 0 < C := by linarith
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀small : η₀ ≤ 1 / 10 := min_le_left _ _
  have hcap : C * η₀ ≤ 1 / 8 := by
    have hh : η₀ ≤ 1 / (8 * C) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 8 * C)).mp hh
    nlinarith
  refine ⟨C, η₀, hC, hη₀, hη₀small, hcap, ?_⟩
  intro η hη hηbound E H M _ _ _ _ I _ _ _ _ _ _
    g K a b T hK hg hTb p k hk y r r' hr hr' hasA hasB hlo hhi A B
    hA hB hstrongA hstrongB
  have hη10 : η ≤ 1 / 10 := hηbound.trans hη₀small
  have hη1 : η < 1 := by linarith
  have hroot : η ≤ Real.sqrt (d₀ / (32 * N)) :=
    hηbound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηsq : η ^ 2 ≤ d₀ / (32 * N) := by
    have hh := (sq_le_sq₀ hη.le (Real.sqrt_nonneg _)).mpr hroot
    rwa [Real.sq_sqrt (by positivity)] at hh
  let e : ℝ := 32 * N * η ^ 2
  have he : e ≤ d₀ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 32 * N)).mp hηsq
    dsimp [e]
    nlinarith only [hh]
  have hkN : (k : ℝ) ≤ N := by
    have hh : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    dsimp [N]
    linarith
  let s : ℝ := T - r ^ 2 / (4 * η)
  let d : ℝ := T - 4 * η * r ^ 2
  obtain ⟨hstartA, hstartB, hsd, hendA, hendB, hdT, hlength⟩ :=
    common_slab_arithmetic (T := T) hη hη10 hr hr' hlo hhi
  change splittingStart T η r ≤ s at hstartA
  change splittingStart T η r' ≤ s at hstartB
  change s < d at hsd
  change d ≤ splittingEnd T η r at hendA
  change d ≤ splittingEnd T η r' at hendB
  change d < T at hdT
  change r ^ 2 ≤ 8 * η * (d - s) at hlength
  have hell : 0 < d - s := sub_pos.mpr hsd
  have hasS : a ≤ s := hasA.trans hstartA
  have hyAs (i : Fin k) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (splittingLinearAction A y i)) (Icc s d ×ˢ univ) :=
    (hstrongA.smooth i).mono (prod_mono (Icc_subset_Icc hstartA hendA) Subset.rfl)
  have hyBs (i : Fin k) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (splittingLinearAction B y i)) (Icc s d ×ˢ univ) :=
    (hstrongB.smooth i).mono (prod_mono (Icc_subset_Icc hstartB hendB) Subset.rfl)
  have hys (i : Fin k) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ) := by
    let := invertibleOfRightInverse A (averagedSplittingGram g K T η r p y * A.transpose)
      (by simpa only [Matrix.mul_assoc] using hA.2.2)
    have hone : splittingLinearAction (1 : Matrix (Fin k) (Fin k) ℝ) y = y := by
      funext j t x
      simp [splittingLinearAction, Matrix.one_apply]
    have hyA : splittingLinearAction A⁻¹ (splittingLinearAction A y) = y := by
      rw [← splittingLinearAction_mul, Matrix.inv_mul_of_invertible, hone]
    have h : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry
        (splittingLinearAction A⁻¹ (splittingLinearAction A y) i)) (Icc s d ×ˢ univ) := by
      change ContMDiffOn _ _ ∞
        (fun q : ℝ × M => ∑ j, A⁻¹ i j * splittingLinearAction A y j q.1 q.2) _
      exact contMDiffOn_finsetSum (fun j _ => (contMDiffOn_const (c := A⁻¹ i j)).mul (hyAs j))
    rwa [hyA] at h
  let G := (d - s)⁻¹ • gradientGram g K T p s d y
  let HA := (d - s)⁻¹ • gradientGram g K T p s d (splittingLinearAction A y)
  let HB := (d - s)⁻¹ • gradientGram g K T p s d (splittingLinearAction B y)
  have hentryA (i j : Fin k) : |HA i j - (if i = j then 1 else 0)| ≤ 32 * η ^ 2 := by
    have hbudget := (hstrongA.isWeakSplittingMap hη hη1 hr).gram_integral_le_subband
      hK hg hasA hTb hη hη1 hr hstartA hsd.le hendA i j
    have hh := common_average_entry_bound hK hg hasS hsd hdT hTb p
      (splittingLinearAction A y) hyAs i j hbudget
    apply hh.trans
    apply (div_le_iff₀ hell).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlength hη.le]
  have hentryB (i j : Fin k) : |HB i j - (if i = j then 1 else 0)| ≤ 32 * η ^ 2 := by
    have hbudget := (hstrongB.isWeakSplittingMap hη hη1 hr').gram_integral_le_subband
      hK hg hasB hTb hη hη1 hr' hstartB hsd.le hendB i j
    have hh := common_average_entry_bound hK hg hasS hsd hdT hTb p
      (splittingLinearAction B y) hyBs i j hbudget
    apply hh.trans
    apply (div_le_iff₀ hell).mpr
    have hsq : r' ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hh₁ := mul_le_mul_of_nonneg_left hsq hη.le
    have hh₂ := mul_le_mul_of_nonneg_left hlength hη.le
    nlinarith only [hh₁, hh₂]
  have hnorm (H : Matrix (Fin k) (Fin k) ℝ)
      (hentry : ∀ i j, |H i j - (if i = j then 1 else 0)| ≤ 32 * η ^ 2) :
      ‖H - 1‖ ≤ e := by
    have hh : ‖H - 1‖ ≤ (k : ℝ) * (32 * η ^ 2) :=
      entry_operator_bound (H - 1) (by positivity) (by
        intro i j
        simpa only [Matrix.sub_apply, Matrix.one_apply] using hentry i j)
    exact hh.trans (by dsimp [e]; nlinarith [mul_le_mul_of_nonneg_right hkN (sq_nonneg η)])
  have hnA := hnorm HA hentryA
  have hnB := hnorm HB hentryB
  have hpos (z : Fin k → ℝ → M → ℝ)
      (hz : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (z i))
        (Icc s d ×ˢ univ))
      (hn : ‖(d - s)⁻¹ • gradientGram g K T p s d z - 1‖ ≤ e) :
      ((d - s)⁻¹ • gradientGram g K T p s d z).PosDef := by
    let H := (d - s)⁻¹ • gradientGram g K T p s d z
    have hps : H.PosSemidef :=
      (gradientGram_posSemidef hK hg hasS hsd.le hdT hTb p z hz).smul
        (inv_nonneg.mpr hell.le)
    have hsmall : ‖1 - H‖ < 1 := by
      rw [norm_sub_rev]
      exact lt_of_le_of_lt (hn.trans he) (by linarith)
    have hu : IsUnit H := by
      simpa only [Units.val_oneSub, sub_sub_cancel] using (Units.oneSub (1 - H) hsmall).isUnit
    exact hps.posDef_iff_isUnit.mpr hu
  have hHA := hpos (splittingLinearAction A y) hyAs hnA
  have hHB := hpos (splittingLinearAction B y) hyBs hnB
  have hcovA : HA = A * G * A.transpose :=
    common_average_covariance hK hg hasS hsd.le hdT hTb p y hys A
  have hcovB : HB = B * G * B.transpose :=
    common_average_covariance hK hg hasS hsd.le hdT hTb p y hys B
  have hb (H P : Matrix (Fin k) (Fin k) ℝ) (hH : H.PosDef)
      (hP : IsPositiveLowerGramNormalizer H P) (hn : ‖H - 1‖ ≤ e) :
      ‖P - 1‖ ≤ L * e ∧ ‖P⁻¹ - 1‖ ≤ L * e ∧ ‖P‖ ≤ 2 ∧ ‖P⁻¹‖ ≤ 2 := by
    have hh := hlocal k hk H P hH hP.1 hP.2.1 hP.2.2 (hn.trans he)
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_left hn (by linarith)),
      hh.2.1.trans (mul_le_mul_of_nonneg_left hn (by linarith)), hh.2.2⟩
  have hh := common_normalizer_ratios hA hB hHA hHB hcovA hcovB hb hnA hnB
  have heq : 3 * L * e = C * η ^ 2 := by dsimp [e, C]; ring
  simpa only [Matrix.l2_opNorm_toEuclideanCLM, heq] using hh

private theorem relative_ratio_numeric {C η : ℝ} (hη : 0 < η)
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

private theorem relative_normalizer_unique {k : ℕ}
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

private theorem relative_identity_norm {k : ℕ} :
    ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
  change ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) 1‖ ≤ 1
  simpa only [map_one, ContinuousLinearMap.one_def] using
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)))

-- The forward telescope appends on the right; the reverse appends on the left.
private theorem relative_matrix_chain {k : ℕ}
    (Q : ℕ → Matrix (Fin k) (Fin k) ℝ) (hQ : ∀ j, IsUnit (Q j))
    {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ j, ‖Q j * (Q (j + 1))⁻¹‖ ≤ q ∧
      ‖Q (j + 1) * (Q j)⁻¹‖ ≤ q) (m : ℕ) :
    ‖Q 0 * (Q m)⁻¹‖ ≤ q ^ m ∧ ‖Q m * (Q 0)⁻¹‖ ≤ q ^ m := by
  induction m with
  | zero =>
    let : Invertible (Q 0) := (hQ 0).invertible
    simpa only [Matrix.mul_inv_of_invertible, pow_zero] using
      (And.intro (relative_identity_norm (k := k)) (relative_identity_norm (k := k)))
  | succ j ih =>
    let : Invertible (Q j) := (hQ j).invertible
    have hf : Q 0 * (Q (j + 1))⁻¹ =
        (Q 0 * (Q j)⁻¹) * (Q j * (Q (j + 1))⁻¹) := by
      simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]
    have hr : Q (j + 1) * (Q 0)⁻¹ =
        (Q (j + 1) * (Q j)⁻¹) * (Q j * (Q 0)⁻¹) := by
      simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible]
    constructor
    · calc
        _ = ‖(Q 0 * (Q j)⁻¹) * (Q j * (Q (j + 1))⁻¹)‖ := congrArg norm hf
        _ ≤ ‖Q 0 * (Q j)⁻¹‖ * ‖Q j * (Q (j + 1))⁻¹‖ := norm_mul_le _ _
        _ ≤ q ^ j * q := mul_le_mul ih.1 (hstep j).1 (norm_nonneg _) (pow_nonneg hq _)
        _ = q ^ (j + 1) := (pow_succ _ _).symm
    · calc
        _ = ‖(Q (j + 1) * (Q j)⁻¹) * (Q j * (Q 0)⁻¹)‖ := congrArg norm hr
        _ ≤ ‖Q (j + 1) * (Q j)⁻¹‖ * ‖Q j * (Q 0)⁻¹‖ := norm_mul_le _ _
        _ ≤ q * q ^ j := mul_le_mul (hstep j).2 ih.2 (norm_nonneg _) hq
        _ = q ^ (j + 1) := by rw [pow_succ]; ring

/-- **The relative growth child, proved.** Both canonical endpoint ratios have sharp
polynomial growth on a supplied closed strong branch, with no smoothness assumed outside
the branch bands. -/
theorem branchBoundsRelativeGrowth : BranchBoundsRelativeGrowthStatement.{uE, v, w} := by
  classical
  intro n
  obtain ⟨C, θ, hC, hθ, hθsmall, hcap, hcompare⟩ := bb_comparable_radii.{uE, v, w} n
  refine ⟨θ, hθ, hθsmall, ?_⟩
  intro η hη hηθ E H M _ _ _ _ I _ _ _ _ _ _
    g K a b T hK hg hTb p k hk y ρ R hρ hρR has A B hA hB hbranch
  have _hC := hC
  have hcapη : C * η ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hηθ (by linarith)).trans hcap
  have hnumeric : 1 + C * η ^ 2 ≤ Real.rpow 2 η := relative_ratio_numeric hη hcapη
  have hstep (r r' : ℝ) (hr : r ∈ Icc ρ R) (hr' : r' ∈ Icc ρ R)
      (hlo : r ≤ r') (hhi : r' ≤ 2 * r)
      (P P' : Matrix (Fin k) (Fin k) ℝ)
      (hP : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) P)
      (hP' : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r' p y) P')
      (hsP : IsStrongSplittingMap g K T η r p (splittingLinearAction P y))
      (hsP' : IsStrongSplittingMap g K T η r' p (splittingLinearAction P' y)) :
      ‖P * P'⁻¹‖ ≤ Real.rpow 2 η ∧ ‖P' * P⁻¹‖ ≤ Real.rpow 2 η := by
    have hrpos : 0 < r := hρ.trans_le hr.1
    have hr'pos : 0 < r' := hρ.trans_le hr'.1
    have hsq (ρ' : ℝ) (h0 : 0 < ρ') (h1 : ρ' ≤ R) : a ≤ splittingStart T η ρ' := by
      refine has.trans ?_
      dsimp only [splittingStart]
      have hsq' : ρ' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0.le h1 2
      nlinarith [mul_le_mul_of_nonneg_left hsq' (inv_nonneg.mpr hη.le)]
    have herr := hcompare η hη hηθ E H M I g K a b T
      hK hg hTb p k hk y r r' hrpos hr'pos (hsq r hrpos hr.2) (hsq r' hr'pos hr'.2)
      (by linarith) hhi P P' hP hP' hsP hsP'
    change ‖P * P'⁻¹ - 1‖ ≤ C * η ^ 2 ∧ ‖P' * P⁻¹ - 1‖ ≤ C * η ^ 2 at herr
    have hb (D : Matrix (Fin k) (Fin k) ℝ) (hd : ‖D - 1‖ ≤ C * η ^ 2) :
        ‖D‖ ≤ Real.rpow 2 η := by
      have hh := norm_add_le (D - 1) (1 : Matrix (Fin k) (Fin k) ℝ)
      rw [sub_add_cancel] at hh
      have hI := relative_identity_norm (k := k)
      exact (show ‖D‖ ≤ 1 + C * η ^ 2 by linarith).trans hnumeric
    exact ⟨hb _ herr.1, hb _ herr.2⟩
  have hex : ∃ m : ℕ, R ≤ (2 : ℝ) ^ m * ρ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / ρ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, ((div_lt_iff₀ hρ).mp hm).le⟩
  let m := Nat.find hex
  have hm : R ≤ (2 : ℝ) ^ m * ρ := Nat.find_spec hex
  have hpowm : (2 : ℝ) ^ m ≤ 2 * (R / ρ) := by
    by_cases hm0 : m = 0
    · have hx : (1 : ℝ) ≤ R / ρ := (le_div_iff₀ hρ).mpr (by simpa using hρR)
      simp only [hm0, pow_zero]
      linarith
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hprev : (2 : ℝ) ^ (m - 1) * ρ < R :=
        lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))
      have he : m = (m - 1) + 1 := by omega
      apply le_of_lt
      rw [he, pow_succ, ← mul_div_assoc]
      apply (lt_div_iff₀ hρ).mpr
      nlinarith only [hprev]
  let s : ℕ → ℝ := fun j => min ((2 : ℝ) ^ j * ρ) R
  have hs (j : ℕ) : s j ∈ Icc ρ R := by
    have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact ⟨le_min (by nlinarith) hρR, min_le_right _ _⟩
  have hs0 : s 0 = ρ := by dsimp [s]; simp [min_eq_left hρR]
  have hsm : s m = R := min_eq_right hm
  have hsstep (j : ℕ) : s j ≤ s (j + 1) ∧ s (j + 1) ≤ 2 * s j := by
    have hp : (0 : ℝ) ≤ 2 ^ j * ρ := by positivity
    dsimp [s]
    rw [pow_succ]
    constructor
    · exact min_le_min (by nlinarith) le_rfl
    · by_cases hj : (2 : ℝ) ^ j * ρ ≤ R
      · rw [min_eq_left hj]
        exact (min_le_left _ _).trans_eq (by ring)
      · rw [min_eq_right (le_of_not_ge hj)]
        exact (min_le_right _ _).trans (by linarith [hρ.trans_le hρR])
  choose Q hQn hQs using fun j => hbranch (s j) (hs j)
  have hQ0 : Q 0 = A := relative_normalizer_unique (by simpa only [hs0] using hQn 0) hA
  have hQm : Q m = B := relative_normalizer_unique (by simpa only [hsm] using hQn m) hB
  have hQu (j : ℕ) : IsUnit (Q j) := by
    let := invertibleOfRightInverse (Q j)
      (averagedSplittingGram g K T η (s j) p y * (Q j).transpose)
      (by simpa only [Matrix.mul_assoc] using (hQn j).2.2)
    exact isUnit_of_invertible (Q j)
  have hchain := relative_matrix_chain Q hQu (Real.rpow_nonneg (by norm_num) η)
    (fun j => hstep (s j) (s (j + 1)) (hs j) (hs (j + 1))
      (hsstep j).1 (hsstep j).2 (Q j) (Q (j + 1))
      (hQn j) (hQn (j + 1)) (hQs j) (hQs (j + 1))) m
  have hpower : (Real.rpow 2 η) ^ m ≤ Real.rpow 2 η * Real.rpow (R / ρ) η := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * (R / ρ)) ^ η := Real.rpow_le_rpow (by positivity) hpowm hη.le
      _ = (2 : ℝ) ^ η * (R / ρ) ^ η :=
        Real.mul_rpow (by norm_num) (div_nonneg (hρ.le.trans hρR) hρ.le)
  rw [hQ0, hQm] at hchain
  change ‖A * B⁻¹‖ ≤ _ ∧ ‖B * A⁻¹‖ ≤ _
  exact ⟨hchain.1.trans hpower, hchain.2.trans hpower⟩

end Growth

/-- **Old-slice energy and Jacobian mass on a strong prefix branch** (the frozen child
`SplitPrefixBranchBoundsStatementGen` of the prefix Gram step), with mass constant
`2^{l+1}`. -/
theorem splitPrefixBranchBoundsGen {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n l : ℕ) :
    SplitPrefixBranchBoundsStatementGen.{u} E n l :=
  splitPrefixBranchBoundsGen_of_relativeGrowth branchBoundsRelativeGrowth.{uE, uE, u} n l

end RicciFlow.Bamler.Structure
