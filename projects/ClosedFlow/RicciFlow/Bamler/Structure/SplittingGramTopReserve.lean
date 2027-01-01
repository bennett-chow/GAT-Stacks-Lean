/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramInitialStrictStrongBand
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction

/-! # A whole fixed upper range is strictly normalized from original strong data

Bamler III, arXiv:2009.03243v2, `Cl_r_0_large`. Radius restriction and the
canonical initial normalizer give strictness at EVERY radius above r0/L.
All thresholds precede the model, source and coordinate count.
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

/-- The actual original strong map produces a canonical strict strong
normalization on the WHOLE fixed upper range. No residual or stopping
estimate is a premise. The original through-pole caloric coordinates are
retained, and all geometric types follow the tolerance choices. -/
theorem exists_strict_normalizedSplittingGram_on_upper_range :
  ∀ n : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧
  ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ L : ℝ, 1 ≤ L →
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
  ∀ (K : KernelFunction M) (a b T r₀ : ℝ),
  IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b →
  a ≤ splittingStart T δ r₀ → T ≤ b → 0 < r₀ →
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
  ∀ r ∈ Icc (r₀ / L) r₀,
    ∃ A : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer
        (averagedSplittingGram S.base.metric K T η r p y) A ∧
      IsStrongSplittingMap S.base.metric K T η r p (splittingLinearAction A y) ∧
      (∀ i j, transformedSplittingGramError S.base.metric K T η r p y A i j < η) ∧
      (∀ i, 1 - η < A i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
        10 * Real.rpow (r / r₀) (-η) := by
  intro n
  obtain ⟨η₀, hη₀, hη₀cap, hinit⟩ :=
    exists_initial_strict_strong_normalizedSplittingGram_band.{u, v, w} n
  refine ⟨η₀, hη₀, hη₀cap, ?_⟩
  intro η hη hηsmall L hL
  obtain ⟨d, hd, hdcap, hinit⟩ := hinit η hη hηsmall
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hLpos
  let δ₀ := min d (d / L ^ 2)
  have hδ₀ : 0 < δ₀ := lt_min hd (div_pos hd hL2)
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans hdcap, ?_⟩
  intro δ hδ hδsmall E H M _ _ _ _ I _ _ _ _ _ _ hdim J S hS K a b T r₀
    hK hg ha hTb hr₀ hflow hcarrier p k y hys hheat hy r hr
  have hδd : δ ≤ d := hδsmall.trans (min_le_left _ _)
  have hδL : δ * L ^ 2 ≤ d := (le_div_iff₀ hL2).mp
    (hδsmall.trans (min_le_right _ _))
  have hrpos : 0 < r := (div_pos hr₀ hLpos).trans_le hr.1
  have hrr2 : r ^ 2 ≤ r₀ ^ 2 := (sq_le_sq₀ hrpos.le hr₀.le).2 hr.2
  have hrL : r₀ ≤ r * L := (div_le_iff₀ hLpos).mp hr.1
  have hrL2 : r₀ ^ 2 ≤ (r * L) ^ 2 :=
    (sq_le_sq₀ hr₀.le (mul_nonneg hrpos.le hLpos.le)).2 hrL
  have hbudget : δ * r₀ ^ 2 ≤ d * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrL2 hδ.le
    have h2 := mul_le_mul_of_nonneg_right hδL (sq_nonneg r)
    nlinarith only [h1, h2]
  have hstart : splittingStart T δ r₀ ≤ splittingStart T d r :=
    sub_le_sub_left (mul_le_mul (inv_anti₀ hδ hδd) hrr2
      (sq_nonneg r) (inv_nonneg.mpr hδ.le)) T
  have hsub : Icc (splittingStart T d r) T ⊆ Icc (splittingStart T δ r₀) T :=
    Icc_subset_Icc hstart le_rfl
  have hys' (i : Fin k) := (hys i).mono (prod_mono hsub Subset.rfl)
  have hheat' (i : Fin k) (t : ℝ) (ht : t ∈ Icc (splittingStart T d r) T) (x : M) :=
    (hheat i t (hsub ht) x).mono hsub
  have hy' := hy.restrict_radius hδ hrpos hr.2 hbudget
  obtain ⟨σ, hσ, _hσstrict, hbranch⟩ := hinit d hd le_rfl E H M I hdim S hS
    K a b T r r hK hg (ha.trans hstart) hTb hrpos le_rfl
    ((Ioo_subset_Ioo hstart le_rfl).trans hflow) (hsub.trans hcarrier)
    p k y hys' hheat' hy'
  have hσeq : σ = r := le_antisymm hσ.2 hσ.1
  subst σ
  obtain ⟨A, hA, hstrong, herr, hdiag, hnorm⟩ := hbranch r ⟨le_rfl, le_rfl⟩
  have hnorm10 : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ < 10 := by
    simpa only [div_self hrpos.ne', Real.rpow_eq_pow, Real.one_rpow, mul_one] using hnorm
  have hratio : 1 ≤ Real.rpow (r / r₀) (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hrpos hr₀)
      ((div_le_one hr₀).mpr hr.2) (neg_nonpos.mpr hη.le)
  refine ⟨A, hA, hstrong, herr, hdiag, hnorm10.trans_le ?_⟩
  linarith only [hratio]
end RicciFlow.Bamler.Structure
