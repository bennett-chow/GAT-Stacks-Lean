/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramStrictContinuation
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-!
# Nearby canonical strong splitting maps

Bamler III, arXiv:2009.03243v2, `Def_strong_splitting_map`,
`Lem_prop_3_strong_splitting`, and the local continuity passage following
`eq_ONB_y` in `Prop_Transformation_Theorem`. The full closed heat slab is
given separately; the strict numerical base margin is retained.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w

namespace RicciFlow.Bamler.Structure

/-- Under the original full-through-pole heat data, a strict normalized
splitting Gram at rho extends to actual strong maps on a closed lower
radius interval, with the canonical normalizer at each radius. -/
theorem exists_strong_normalizedSplittingGram_below_scale :
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₁ r₀ : ℝ) (k : ℕ)
    (y : Fin k → ℝ → M → ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
  0 < δ → δ ≤ η → η < 1 → 0 < r₁ → r₁ ≤ r₀ →
  a ≤ splittingStart T δ r₀ → T ≤ b →
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) →
  (∀ i t, t ∈ Icc (splittingStart T δ r₀) T → ∀ x,
    HasDerivWithinAt (fun q => y i q x)
      (sliceLaplacian g t (y i t) x)
      (Icc (splittingStart T δ r₀) T) t) →
  IsStrongSplittingMap g K T δ r₀ p y →
  ∀ ρ : ℝ, ρ ∈ Ioc r₁ r₀ →
  ∀ A : Matrix (Fin k) (Fin k) ℝ,
  (IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A ∧
    (∀ i j, transformedSplittingGramError g K T η ρ p y A i j < η) ∧
    (∀ i, 1 - η < A i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
      10 * Real.rpow (ρ / r₀) (-η)) →
  ∃ σ : ℝ, σ ∈ Ico r₁ ρ ∧ ∀ r ∈ Icc σ ρ,
    ∃ B : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) B ∧
      IsStrongSplittingMap g K T η r p (splittingLinearAction B y) ∧
      (∀ i j, transformedSplittingGramError g K T η r p y B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ <
        10 * Real.rpow (r / r₀) (-η) ∧
      (r = ρ → B = A) := by
  classical
  intro E H M _ _ _ _ I _ _ _ _ _ _ g K a b T p δ η r₁ r₀ k y
    hK hg hδ hδη hη hr₁ hrr has hTb hy hheat hstrong ρ hρ A hA
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hη₀ : 0 < η := hδ.trans_le hδη
  have hr₀ : 0 < r₀ := hr₁.trans_le hrr
  have hδ₁ : δ < 1 := hδη.trans_lt hη
  have horder := splitting_time_order (T := T) hδ hδ₁ hr₀
  have hsT : splittingStart T δ r₀ < T := horder.1.trans horder.2
  -- Only the original mean at this one admitted time is needed.
  have hanchor (i : Fin k) :
      (∫ x, y i (splittingStart T δ r₀) x
        ∂conjugateKernelMeasure g K T p (splittingStart T δ r₀)) = 0 :=
    hstrong.mean i _ ⟨le_rfl, horder.1.le⟩
  have hsol (i : Fin k) :
      IsHeatSolution g (splittingStart T δ r₀) T (y i (splittingStart T δ r₀)) (y i) :=
    isHeatSolution_of_contMDiffOn g _ T (y i) (hy i) (hheat i)
  have hmean (i : Fin k) (t : ℝ) (ht : t ∈ Icc (splittingStart T δ r₀) T) :
      (∫ x, y i t x ∂conjugateKernelMeasure g K T p t) = 0 :=
    hK.integral_heat_solution_eq_zero_of_eq_zero has hsT le_rfl hTb (hsol i) p ht
      ⟨le_rfl, hsT.le⟩ (hanchor i)
  have hcont := splittingGram_band_continuity g K a b T p δ η r₁ r₀ k y
    hK hg hδ hδη hη hr₁ hrr has hTb hy
  obtain ⟨σ, hσ, hnear⟩ := exists_strict_normalizedSplittingGram_below_scale
    g K a b T p δ η r₁ r₀ k y hK hg hδ hδη hη hr₁ hrr has hTb hy ρ hρ A hA
  refine ⟨σ, hσ, ?_⟩
  intro r hr
  obtain ⟨B, hB, herr, hdiag, hnorm⟩ := hnear r hr
  have hrband : r ∈ Icc r₁ r₀ := ⟨hσ.1.trans hr.1, hr.2.trans hρ.2⟩
  have hrpos : 0 < r := hr₁.trans_le hrband.1
  -- The target band may pass the old delta end, but lies in the given full slab.
  have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hrpos.le hrband.2 2
  have hprod : η⁻¹ * r ^ 2 ≤ δ⁻¹ * r₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hη₀.le)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r₀))
  have hstart : splittingStart T δ r₀ ≤ splittingStart T η r := sub_le_sub_left hprod T
  have hetaorder := splitting_time_order (T := T) hη₀ hη hrpos
  have hsub : Icc (splittingStart T η r) (splittingEnd T η r) ⊆
      Icc (splittingStart T δ r₀) T := Icc_subset_Icc hstart hetaorder.2.le
  -- B is fixed in PDE time after this radius has been selected.
  have hBy := splittingLinearAction_smooth_heatWithin g
    (Icc (splittingStart T δ r₀) T) k y B hy hheat
  refine ⟨B, hB, ?_, herr, hdiag, hnorm, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hBy.1 i).mono (prod_mono hsub Subset.rfl)
    · intro i t ht x
      exact (hBy.2 i t (hsub ht) x).mono hsub
    · intro i j
      rw [hcont.2.2.2.2 r hrband B i j]
      exact ENNReal.ofReal_le_ofReal (herr i j).le
    · intro i t ht
      let := hK.isProbabilityMeasure_conjugate (has.trans (hsub ht).1) (hsub ht).2 hTb p
      have hi (j : Fin k) : Integrable (y j t) (conjugateKernelMeasure g K T p t) :=
        ((hsol j).continuous_slice (hsub ht)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change (∫ x, ∑ j, B i j * y j t x ∂conjugateKernelMeasure g K T p t) = 0
      rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul (B i j))]
      apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul, hmean j t (hsub ht), mul_zero]
  · intro heq
    subst r
    -- Derive positive definiteness from the actual base normalizing equation.
    have hpos : (averagedSplittingGram g K T η ρ p y).PosDef := by
      let := invertibleOfRightInverse A (averagedSplittingGram g K T η ρ p y * A.transpose)
        (by simpa only [Matrix.mul_assoc] using hA.1.2.2)
      apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible A)).mp
      change (A * averagedSplittingGram g K T η ρ p y * A.transpose).PosDef
      rw [hA.1.2.2]
      exact Matrix.PosDef.one
    exact (existsUnique_positiveLowerGramNormalizer _ hpos).unique hB hA.1

end RicciFlow.Bamler.Structure
