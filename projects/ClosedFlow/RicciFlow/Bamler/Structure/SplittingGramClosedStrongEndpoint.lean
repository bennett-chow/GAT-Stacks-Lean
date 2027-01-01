/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramStoppingEndpoint
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat
import RicciFlow.Analysis.Heat.Evolving.ConservedMean
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.SplittingGramNormalizerNormReserve
import RicciFlow.Bamler.Structure.SplittingGramDiagonalReserve

/-! # Closed strong splitting branch at a numerical endpoint

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem`, `eq_ONB_y`
and `propty_y_p_2/3`. Absolute error stays nonstrict; this bounded endpoint
assembly gives no lower continuation or full Transformation theorem.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w

namespace RicciFlow.Bamler.Structure

/-- A numerical upper branch extends to its closed endpoint with native strong
splitting, derived rank, canonical normalizers and strict diagonal/norm reserves.
The absolute Gram error remains nonstrict at every radius. -/
theorem exists_closed_strong_normalizedSplittingGram_at_endpoint :
  ∀ n : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ η / 4 →
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  Module.finrank ℝ E = n →
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
  IsSolutionOn S →
  ∀ (K : KernelFunction M) (a b T r₁ r₀ : ℝ),
  IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b →
  a ≤ splittingStart T δ r₀ → T ≤ b → 0 < r₁ → r₁ ≤ r₀ →
  Ioo (splittingStart T δ r₀) T ⊆ J.regular →
  Icc (splittingStart T δ r₀) T ⊆ J.carrier →
  ∀ (p : M) (k : ℕ) (y : Fin k → ℝ → M → ℝ),
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) →
  (∀ i t, t ∈ Icc (splittingStart T δ r₀) T → ∀ x,
    HasDerivWithinAt (fun q => y i q x)
      (sliceLaplacian S.base.metric t (y i t) x)
      (Icc (splittingStart T δ r₀) T) t) →
  IsStrongSplittingMap S.base.metric K T δ r₀ p y →
  ∀ ρ : ℝ, ρ ∈ Ico r₁ r₀ →
  (∀ r ∈ Ioc ρ r₀, ∃ B : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer
      (averagedSplittingGram S.base.metric K T η r p y) B ∧
    (∀ i j, transformedSplittingGramError S.base.metric K T η r p y B i j ≤ η) ∧
    (∀ i, 1 - η ≤ B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ ≤
      10 * Real.rpow (r / r₀) (-η)) →
  k ≤ n ∧ ∃ A : Matrix (Fin k) (Fin k) ℝ,
    (averagedSplittingGram S.base.metric K T η ρ p y).PosDef ∧
    IsPositiveLowerGramNormalizer
      (averagedSplittingGram S.base.metric K T η ρ p y) A ∧
    IsStrongSplittingMap S.base.metric K T η ρ p (splittingLinearAction A y) ∧
    (∀ i j, transformedSplittingGramError S.base.metric K T η ρ p y A i j ≤ η) ∧
    (∀ i, 1 - η < A i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
      10 * Real.rpow (ρ / r₀) (-η) ∧
    (∀ r ∈ Icc ρ r₀, ∃ B : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer
        (averagedSplittingGram S.base.metric K T η r p y) B ∧
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction B y) ∧
      (∀ i j, transformedSplittingGramError S.base.metric K T η r p y B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ <
        10 * Real.rpow (r / r₀) (-η) ∧
      (r = ρ → B = A))
 := by
  classical
  intro n
  -- C0: choose every cutoff before geometry, rank or the branch.
  obtain ⟨θ, hθ, _hθcap, hnorm⟩ :=
    positiveLowerSplittingGramNormalizer_norm_lt_of_strong_branch.{u, v, w} n
  refine ⟨min θ (min (1 / 20) (weakSplittingDimensionThreshold n)),
    lt_min hθ (lt_min (by norm_num) (weakSplittingDimensionThreshold_spec n).1),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro η hη hηsmall δ hδ hδη4 E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS
    K a b T r₁ r₀ hK hg has hTb hr₁ hrr hflow hcarrier p k y hy hheat hstrong ρ hρ hupper
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hη76 : η ≤ θ := hηsmall.trans (min_le_left _ _)
  have hη20 : η ≤ 1 / 20 :=
    hηsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη10 : η < 1 / 10 := by linarith
  have hη1 : η < 1 := by linarith
  have hδη : δ ≤ η := by linarith
  have hδ1 : δ < 1 := hδη.trans_lt hη1
  have hr₀ : 0 < r₀ := hr₁.trans_le hrr
  have hρpos : 0 < ρ := hr₁.trans_le hρ.1
  have hρband : ρ ∈ Icc r₁ r₀ := ⟨hρ.1, hρ.2.le⟩
  -- C1: the original strong map supplies the signed dimension obstruction.
  have hdimsmall : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E) := by
    rw [hdim]
    exact hδη.trans (hηsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hw : IsWeaklySplit S.base.metric K T δ r₀ p (k : ℤ) := by
    simpa only [IsWeaklySplit, Int.toNat_natCast] using
      Exists.intro y (hstrong.isWeakSplittingMap hδ hδ1 hr₀)
  have hki := hw.dimension_le_of_small_epsilon hK hg has hTb hδ hr₀ hdimsmall
  have hk : k ≤ n := by rw [hdim] at hki; exact_mod_cast hki
  -- C2: propagate the ORIGINAL mean anchor on the full closed heat slab.
  have horder := splitting_time_order (T := T) hδ hδ1 hr₀
  have hsT : splittingStart T δ r₀ < T := horder.1.trans horder.2
  have hanchor (i : Fin k) :
      (∫ x, y i (splittingStart T δ r₀) x
        ∂conjugateKernelMeasure S.base.metric K T p (splittingStart T δ r₀)) = 0 :=
    hstrong.mean i _ ⟨le_rfl, horder.1.le⟩
  have hsol (i : Fin k) : IsHeatSolution S.base.metric (splittingStart T δ r₀) T
      (y i (splittingStart T δ r₀)) (y i) :=
    isHeatSolution_of_contMDiffOn S.base.metric _ T (y i) (hy i) (hheat i)
  have hmean (i : Fin k) (t : ℝ) (ht : t ∈ Icc (splittingStart T δ r₀) T) :
      (∫ x, y i t x ∂conjugateKernelMeasure S.base.metric K T p t) = 0 :=
    hK.integral_heat_solution_eq_zero_of_eq_zero has hsT le_rfl hTb (hsol i) p ht
      ⟨le_rfl, hsT.le⟩ (hanchor i)
  have hcont := splittingGram_band_continuity S.base.metric K a b T p δ η r₁ r₀ k y
    hK hg hδ hδη hη1 hr₁ hrr has hTb hy
  -- C3–C4: one fixed arbitrary matrix; no normalized mean or strong premise.
  have reconstruct (r : ℝ) (hr : r ∈ Icc r₁ r₀) (B : Matrix (Fin k) (Fin k) ℝ)
      (herr : ∀ i j, transformedSplittingGramError S.base.metric K T η r p y B i j ≤ η) :
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction B y) := by
    have hrpos : 0 < r := hr₁.trans_le hr.1
    have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hrpos.le hr.2 2
    have hprod : η⁻¹ * r ^ 2 ≤ δ⁻¹ * r₀ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hη.le)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r₀))
    have hstart : splittingStart T δ r₀ ≤ splittingStart T η r := sub_le_sub_left hprod T
    have hetaorder := splitting_time_order (T := T) hη hη1 hrpos
    have hsub : Icc (splittingStart T η r) (splittingEnd T η r) ⊆
        Icc (splittingStart T δ r₀) T := Icc_subset_Icc hstart hetaorder.2.le
    have hBy := splittingLinearAction_smooth_heatWithin S.base.metric
      (Icc (splittingStart T δ r₀) T) k y B hy hheat
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hBy.1 i).mono (prod_mono hsub Subset.rfl)
    · intro i t ht x
      exact (hBy.2 i t (hsub ht) x).mono hsub
    · intro i j
      rw [hcont.2.2.2.2 r hr B i j]
      exact ENNReal.ofReal_le_ofReal (herr i j)
    · intro i t ht
      let := hK.isProbabilityMeasure_conjugate (has.trans (hsub ht).1) (hsub ht).2 hTb p
      have hi (j : Fin k) : Integrable (y j t)
          (conjugateKernelMeasure S.base.metric K T p t) :=
        ((hsol j).continuous_slice (hsub ht)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ x, ∑ j, B i j * y j t x
        ∂conjugateKernelMeasure S.base.metric K T p t) = 0
      rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul (B i j))]
      apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul, hmean j t (hsub ht), mul_zero]
  -- C5–C6: numerical endpoint first; derive the whole closed strong branch.
  obtain ⟨A, hG, hA, herrA, _hdiagA, _hnormA⟩ :=
    exists_closed_normalizedSplittingGram_at_endpoint S.base.metric K a b T p δ η r₁ r₀ k y
      hK hg hδ hδη hη1 hr₁ hrr has hTb hy ρ hρ hupper
  have hstrongA := reconstruct ρ hρband A herrA
  have hclosed : ∀ r ∈ Icc ρ r₀, ∃ B : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram S.base.metric K T η r p y) B ∧
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction B y) ∧
      (∀ i j, transformedSplittingGramError S.base.metric K T η r p y B i j ≤ η) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with heq | hlt
    · subst r
      exact ⟨A, hA, hstrongA, herrA⟩
    · obtain ⟨B, hB, herrB, _hdiagB, _hnormB⟩ := hupper r ⟨hlt, hr.2⟩
      exact ⟨B, hB, reconstruct r ⟨hρ.1.trans hr.1, hr.2⟩ B herrB, herrB⟩
  -- C7: each SAME matrix uses the derived branch restricted to [r,r₀].
  have strictNorm (r : ℝ) (hr : r ∈ Icc ρ r₀) (B : Matrix (Fin k) (Fin k) ℝ)
      (hB : IsPositiveLowerGramNormalizer
        (averagedSplittingGram S.base.metric K T η r p y) B) :
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ <
        10 * Real.rpow (r / r₀) (-η) := by
    apply hnorm η hη hη76 δ hδ hδη4 E H M I S.base.metric K a b T r₀
      hK hg has hTb hr₀ p k hk y hy hstrong r (hρpos.trans_le hr.1) hr.2 B hB
    intro q hq
    obtain ⟨C, hC, hsC, _heC⟩ := hclosed q ⟨hr.1.trans hq.1, hq.2⟩
    exact ⟨C, hC, hsC⟩
  -- C8: genuine Ricci data and the OPEN eta face give strict diagonals.
  have strictDiag (r : ℝ) (hr : r ∈ Icc ρ r₀) (B : Matrix (Fin k) (Fin k) ℝ)
      (hB : IsPositiveLowerGramNormalizer
        (averagedSplittingGram S.base.metric K T η r p y) B) : ∀ i, 1 - η < B i i :=
    positiveLowerSplittingGramNormalizer_diagonal_strict η ⟨hη, hη10⟩ δ hδ hδη4
      E H M I S hS K a b T r₀ hK hg has hTb hr₀ hflow hcarrier p k y hy hheat hstrong
      r (hρpos.trans_le hr.1) hr.2 B hB
  -- C9: preserve the nonstrict absolute error and own-Gram canonical identity.
  refine ⟨hk, A, hG, hA, hstrongA, herrA, strictDiag ρ ⟨le_rfl, hρ.2.le⟩ A hA,
    strictNorm ρ ⟨le_rfl, hρ.2.le⟩ A hA, ?_⟩
  intro r hr
  obtain ⟨B, hB, hsB, heB⟩ := hclosed r hr
  refine ⟨B, hB, hsB, heB, strictDiag r hr B hB, strictNorm r hr B hB, ?_⟩
  intro heq
  subst r
  exact (existsUnique_positiveLowerGramNormalizer _ hG).unique hB hA

end RicciFlow.Bamler.Structure
