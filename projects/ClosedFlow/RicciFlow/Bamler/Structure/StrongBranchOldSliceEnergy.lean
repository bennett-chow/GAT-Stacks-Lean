/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramRelativeGrowth
import RicciFlow.Bamler.Structure.StrongSplittingRelativeEnergy

/-!
# Physical-scale old-slice energy on a strong normalized branch

Bamler III, arXiv:2009.03243v2, transformation proof (rank-one assembly).
On a closed strong normalized branch over `[r, R]`, the coordinates normalized
at the bottom scale `r` have slice energy below `10 * ((T - s) / r ^ 2) ^ η`
at every time `s ∈ [T - R ^ 2, T - r ^ 2]`. The time `s` is the physical age
`r' ^ 2 = T - s` of the strong scale `r' = √(T - s)`; the relative matrix
`B * Q'⁻¹` is bounded by the sharp relative growth of the normalizers.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w
namespace RicciFlow.Bamler.Structure

private theorem oldSlice_start_le {T η r' R : ℝ} (hη : 0 < η) (hr' : 0 < r')
    (hr'R : r' ≤ R) : splittingStart T (η / 4) R ≤ splittingStart T η r' := by
  dsimp only [splittingStart]
  have hinv : (η / 4)⁻¹ = 4 * η⁻¹ := by rw [inv_div]; field_simp
  rw [hinv]
  have hi : 0 < η⁻¹ := inv_pos.mpr hη
  have hsq : r' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr'.le hr'R 2
  nlinarith [mul_le_mul_of_nonneg_left hsq hi.le, sq_nonneg R]

private theorem oldSlice_norm_sq {η x N : ℝ} (hη2 : η ≤ 1 / 2)
    (hx : 0 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ Real.rpow 2 η * Real.rpow x η) :
    N ^ 2 ≤ 2 * (x ^ 2) ^ η := by
  simp only [Real.rpow_eq_pow] at hN
  have h2 : (2 : ℝ) ^ η ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hη2
  have h2' : ((2 : ℝ) ^ η) ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  calc
    N ^ 2 ≤ ((2 : ℝ) ^ η * x ^ η) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    _ = ((2 : ℝ) ^ η) ^ 2 * (x ^ η) ^ 2 := mul_pow _ _ _
    _ ≤ 2 * (x ^ η) ^ 2 := by gcongr
    _ = 2 * (x ^ 2) ^ η := by rw [Real.rpow_pow_comm hx]

/-- On a closed strong normalized branch over `[r, R]`, every coordinate
normalized at the bottom scale `r` has old-slice energy strictly below
`10 * ((T - s) / r ^ 2) ^ η` at each time `T - R ^ 2 ≤ s ≤ T - r ^ 2`.
The exponent is the branch parameter `η ≤ η₀ ≤ 1 / 10`; the factor
`(2 ^ η) ^ 2 ≤ 2` from the relative growth is absorbed into the constant 10. -/
theorem strongBranch_old_slice_energy_lt :
∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 10 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J), IsSolutionOn S →
  ∀ (K : KernelFunction M) (a b T r R : ℝ),
  IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b →
  a ≤ splittingStart T (η / 4) R → T ≤ b → 0 < r → r ≤ R →
  Ioo (splittingStart T (η / 4) R) T ⊆ J.regular →
  Icc (splittingStart T (η / 4) R) T ⊆ J.carrier →
  ∀ (q : M) (k : ℕ), k ≤ 2 →
  ∀ z : Fin k → ℝ → M → ℝ,
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (z i)) (Icc (splittingStart T (η / 4) R) T ×ˢ univ)) →
  (∀ r' ∈ Icc r R, ∃ Q : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram S.base.metric K T η r' q z) Q ∧
    IsStrongSplittingMap S.base.metric K T η r' q (splittingLinearAction Q z)) →
  ∀ B : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram S.base.metric K T η r q z) B →
  ∀ s : ℝ, T - R ^ 2 ≤ s → s ≤ T - r ^ 2 → ∀ i : Fin k,
  letI : MeasurableSpace M := borel M
  (∫ x, normGradSqFun (S.base.metric s) (splittingLinearAction B z i s) x
      ∂conjugateKernelMeasure S.base.metric K T q s) <
    10 * ((T - s) / r ^ 2) ^ η := by
  classical
  obtain ⟨η₀, hη₀, hη₀small, hgrowth⟩ :=
    positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch.{u, v, w} 2
  refine ⟨η₀, hη₀, hη₀small, ?_⟩
  intro η hη hηη₀ E H M _ _ _ _ I _ _ _ _ _ _ J S hS K a b T r R hK hg ha hTb hr hrR
    hflow hcarrier q k hk z hz hbranch B hB s hsR hsr i
  let : MeasurableSpace M := borel M
  have hη10 : η ≤ 1 / 10 := hηη₀.trans hη₀small
  have hTs : r ^ 2 ≤ T - s := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  set r' := Real.sqrt (T - s) with hr'def
  have hr'sq : r' ^ 2 = T - s := Real.sq_sqrt (by linarith)
  have hrr' : r ≤ r' := Real.le_sqrt_of_sq_le hTs
  have hr'R : r' ≤ R := by
    rw [hr'def]
    exact Real.sqrt_le_iff.mpr ⟨hr.le.trans hrR, by linarith⟩
  have hr'pos : 0 < r' := hr.trans_le hrr'
  have hsr' : s = T - r' ^ 2 := by linarith
  obtain ⟨Q, hQn, hQs⟩ := hbranch r' ⟨hrr', hr'R⟩
  have hgr := hgrowth η hη hηη₀ (η / 4) (by positivity) le_rfl E H M I S.base.metric K
    a b T R hK hg ha hTb (hr.trans_le hrR) q k (hk) z hz r r' hr hrr' hr'R B Q hB hQn
    (fun t ht => hbranch t ⟨ht.1, ht.2.trans hr'R⟩)
  have hstart := oldSlice_start_le (T := T) hη hr'pos hr'R
  have hend : splittingEnd T η r' ≤ T := by
    dsimp only [splittingEnd]; nlinarith [sq_nonneg r']
  have hV : 0 < ((T - s) / r ^ 2) ^ η :=
    Real.rpow_pos_of_pos (div_pos (hr2.trans_le hTs) hr2) η
  have hA : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (B * Q⁻¹)‖ ^ 2 ≤
      2 * ((T - s) / r ^ 2) ^ η := by
    have h := oldSlice_norm_sq (by linarith) (div_nonneg hr'pos.le hr.le)
      (norm_nonneg _) hgr.1
    rwa [div_pow, hr'sq] at h
  have hen := hQs.relative_matrix_slice_energy_lt hS hK hg
    (ha.trans hstart) hTb
    (fun t ht => hflow ⟨hstart.trans_lt ht.1, ht.2.trans_le hend⟩)
    (fun t ht => hcarrier ⟨hstart.trans ht.1, ht.2.trans hend⟩)
    ⟨hη, hη10⟩ hr'pos hk (B * Q⁻¹) _ hV hA i
  let : Invertible Q := invertibleOfRightInverse Q
    (averagedSplittingGram S.base.metric K T η r' q z * Q.transpose)
    (by simpa only [Matrix.mul_assoc] using hQn.2.2)
  rw [← splittingLinearAction_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
    Matrix.mul_one, ← hsr'] at hen
  exact hen

end RicciFlow.Bamler.Structure
