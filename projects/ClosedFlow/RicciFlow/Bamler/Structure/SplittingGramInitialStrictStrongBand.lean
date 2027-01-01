/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramInitialStrongness
import RicciFlow.Bamler.Structure.SplittingGramDiagonalReserve
import RicciFlow.Bamler.Structure.SplittingGramNormalizerNormReserve
import RicciFlow.Bamler.Structure.SplittingGramNearbyStrongness

/-! # Initial closed strict strong splitting band

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem`, `eq_ONB_y`
and its initial/minimal-radius branch passage. This is the small-tolerance
initializer from original data; the full Transformation theorem is separate.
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

/-- Primary original data initialize a closed strict strong band with the
canonical normalizer at each radius. Equal radii give the initial endpoint. -/
theorem exists_initial_strict_strong_normalizedSplittingGram_band :
  ∀ n : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ η / 4 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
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
  ∃ σ : ℝ, σ ∈ Icc r₁ r₀ ∧ (r₁ < r₀ → σ < r₀) ∧
    ∀ r ∈ Icc σ r₀, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer
        (averagedSplittingGram S.base.metric K T η r p y) A ∧
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction A y) ∧
      (∀ i j, transformedSplittingGramError S.base.metric K T η r p y A i j < η) ∧
      (∀ i, 1 - η < A i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
        10 * Real.rpow (r / r₀) (-η)
 := by
  classical
  intro n
  -- B0: only public cutoffs, all chosen before geometry and coordinate rank.
  obtain ⟨e₇₆, he₇₆, _he₇₆cap, hnorm⟩ :=
    positiveLowerSplittingGramNormalizer_norm_lt_of_strong_branch.{u, v, w} n
  refine ⟨min e₇₆ (1 / 20), lt_min he₇₆ (by norm_num), min_le_right _ _, ?_⟩
  intro η hη hηsmall
  have hη76 : η ≤ e₇₆ := hηsmall.trans (min_le_left _ _)
  have hη20 : η ≤ 1 / 20 := hηsmall.trans (min_le_right _ _)
  have hη10 : η < 1 / 10 := by linarith
  have hη1 : η < 1 := by linarith
  obtain ⟨d₈₄, hd₈₄, _hd₈₄cap, hinit⟩ :=
    positiveLowerSplittingGramNormalizer_initial_strong.{u, v, w} n η hη hη1
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := η⁻¹ - η
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := sub_pos.mpr (hη1.trans ((one_lt_inv₀ hη).mpr hη1))
  let δ₀ := min d₈₄ (min (weakSplittingDimensionThreshold n) (min (L / (2 * N)) (η / 4)))
  have hδ₀ : 0 < δ₀ := lt_min hd₈₄
    (lt_min (weakSplittingDimensionThreshold_spec n).1 (lt_min (by positivity) (by positivity)))
  refine ⟨δ₀, hδ₀, (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro δ hδ hsmall E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS K a b T r₁ r₀
    hK hg has hTb hr₁ hrr hflow hcarrier p k y hy hheat hstrong
  have hδ84 : δ ≤ d₈₄ := hsmall.trans (min_le_left _ _)
  have hdimsmall : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E) := by
    rw [hdim]
    exact hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδGram : δ ≤ L / (2 * N) :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδη4 : δ ≤ η / 4 :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδη : δ ≤ η := by linarith
  have hδ1 : δ < 1 := hδη.trans_lt hη1
  have hr₀ : 0 < r₀ := hr₁.trans_le hrr
  -- B1: rank is derived from the original strong map, including k = 0.
  have hweak := hstrong.isWeakSplittingMap hδ hδ1 hr₀
  have hw : IsWeaklySplit S.base.metric K T δ r₀ p (k : ℤ) := by
    simpa only [IsWeaklySplit, Int.toNat_natCast] using Exists.intro y hweak
  have hki := hw.dimension_le_of_small_epsilon hK hg has hTb hδ hr₀ hdimsmall
  have hk : k ≤ n := by rw [hdim] at hki; exact_mod_cast hki
  have hkN : (k : ℝ) ≤ N := by
    have hh : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    dsimp [N]
    linarith
  -- B2: the independent factor-two margin proves actual original-Gram positivity.
  have hmargin : (k : ℝ) * δ < L := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) hN)).mp hδGram
    have hm := mul_le_mul_of_nonneg_right hkN hδ.le
    nlinarith
  have hG := averagedSplittingGram_posDef_of_strong S.base.metric K a b T p δ η r₀ k y
    hK hg hδ hδη hη1 hr₀ has hTb hmargin hstrong
  obtain ⟨A₀, hA₀, _hunique⟩ := existsUnique_positiveLowerGramNormalizer _ hG
  -- B3: the exported public84 implication is used at this same canonical seed.
  obtain ⟨hstrong₀, herr₀⟩ := hinit δ hδ hδ84 E H M I hdim S.base.metric K a b T r₀
    hK hg has hTb hr₀ p k y hstrong A₀ hA₀
  -- B4: derive the complete closed singleton branch before invoking public76.
  have hbranch : ∀ r ∈ Icc r₀ r₀, ∃ B : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram S.base.metric K T η r p y) B ∧
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction B y) := by
    intro r hr
    have heq : r = r₀ := le_antisymm hr.2 hr.1
    subst r
    exact ⟨A₀, hA₀, hstrong₀⟩
  have hnorm₀ := hnorm η hη hη76 δ hδ hδη4 E H M I S.base.metric K a b T r₀
    hK hg has hTb hr₀ p k hk y hy hstrong r₀ hr₀ le_rfl A₀ hA₀ hbranch
  -- B5: genuine Ricci-flow and full closed heat data give the strict diagonal.
  have hdiag₀ := positiveLowerSplittingGramNormalizer_diagonal_strict η ⟨hη, hη10⟩
    δ hδ hδη4 E H M I S hS K a b T r₀ hK hg has hTb hr₀ hflow hcarrier
    p k y hy hheat hstrong r₀ hr₀ le_rfl A₀ hA₀
  by_cases hlt : r₁ < r₀
  · -- B6: public89 sees the complete, already derived strict seed conjunction.
    obtain ⟨σ, hσ, hnear⟩ := exists_strong_normalizedSplittingGram_below_scale
      E H M I S.base.metric K a b T p δ η r₁ r₀ k y hK hg hδ hδη hη1 hr₁ hrr
      has hTb hy hheat hstrong r₀ ⟨hlt, le_rfl⟩ A₀ ⟨hA₀, herr₀, hdiag₀, hnorm₀⟩
    refine ⟨σ, ⟨hσ.1, hσ.2.le⟩, fun _ => hσ.2, ?_⟩
    intro r hr
    obtain ⟨B, hB, hBs, hBe, hBd, hBn, _hEq⟩ := hnear r hr
    exact ⟨B, hB, hBs, hBe, hBd, hBn⟩
  · -- B7: equality gives the seed singleton directly; no empty-domain89 call.
    refine ⟨r₀, ⟨hrr, le_rfl⟩, fun h => (hlt h).elim, ?_⟩
    intro r hr
    have heq : r = r₀ := le_antisymm hr.2 hr.1
    subst r
    exact ⟨A₀, hA₀, hstrong₀, herr₀, hdiag₀, hnorm₀⟩

end RicciFlow.Bamler.Structure
