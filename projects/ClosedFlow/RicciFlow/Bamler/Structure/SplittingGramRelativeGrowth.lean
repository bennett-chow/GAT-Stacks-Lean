/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramNormalizerComparison
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp relative growth of canonical splitting Gram normalizers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_slow_poly_a,c`
and `eq_omega_p_nab_y_p_pol`. This proves the finite matrix iteration;
the analytic gradient and wedge estimates remain separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w
namespace RicciFlow.Bamler.Structure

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

/-- Both canonical endpoint ratios have sharp polynomial growth on a supplied
closed strong branch, uniformly in the geometry and including rank zero. -/
theorem positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch :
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
  ∀ ρ R : ℝ, 0 < ρ → ρ ≤ R → R ≤ r₀ →
  ∀ A B : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A →
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η R p y) B →
  (∀ r ∈ Icc ρ R, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) Q ∧
    IsStrongSplittingMap g K T η r p (splittingLinearAction Q y)) →
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A * B⁻¹)‖ ≤
      Real.rpow 2 η * Real.rpow (R / ρ) η ∧
  ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (B * A⁻¹)‖ ≤
      Real.rpow 2 η * Real.rpow (R / ρ) η := by
  classical
  intro n
  obtain ⟨C, θ, hC, hθ, hθsmall, hcap, hcompare⟩ :=
    positiveLowerSplittingGramNormalizer_comparable_radii.{u, v, w} n
  refine ⟨θ, hθ, hθsmall, ?_⟩
  intro η hη hηθ δ hδ hδη E H M _ _ _ _ I _ _ _ _ _ _
    g K a b T r₀ hK hg has hTb hr₀ p k hk y hy ρ R hρ hρR hRr₀ A B hA hB hbranch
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
    have herr := hcompare η hη hηθ δ hδ hδη E H M I g K a b T r₀
      hK hg has hTb hr₀ p k hk y hy r r' hrpos (hr.2.trans hRr₀)
      hr'pos (hr'.2.trans hRr₀) (by linarith) hhi P P' hP hP' hsP hsP'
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

end RicciFlow.Bamler.Structure
