/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinProjectedTests
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Continuous coefficients of projected compact vector time tests

Finite-span synthesis admits a continuous linear right inverse even for dependent
or zero generators. The same chosen lift preserves the actual within-slab time derivative.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow.ProjectedVectorTests
namespace DifferentialGeometry.PDE.RicciFlow.ProjectedVectorTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Continuous redundant-generator coefficients chosen before every projected time path. -/
def TimeCoefficientFamily (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (_hH : ∀ n (v : vectorH1CountableSpan g U n),
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val) :
    Prop :=
  ∃ L : ∀ n, vectorH1CountableSpan g U n →L[ℝ] (Fin n → ℝ),
    (∀ n (v : vectorH1CountableSpan g U n),
      J n v = ∑ i : Fin n, (L n v) i • (U i).val) ∧
    (∀ m n (hmn : m ≤ n) (v : vectorH1CountableSpan g U m),
      J n (Submodule.inclusion (vectorH1CountableSpan_mono g U hmn) v) =
        ∑ i : Fin m, (L m v) i • (U i).val) ∧
    ∀ (a b : ℝ) (β β' : ℝ → TensorH1Compl g 1 0),
      ContinuousOn β (Icc a b) → ContinuousOn β' (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) →
      ∀ n,
        let c := fun t => L n (vectorH1TimeCoefficient g U n β t)
        let cp := fun t => L n (vectorH1TimeCoefficient g U n β' t)
        ContinuousOn c (Icc a b) ∧ ContinuousOn cp (Icc a b) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt c (cp t) (Icc a b) t) ∧
        (∀ t, rawTest g U J n β t = ∑ i : Fin n, c t i • (U i).val) ∧
        (∀ t, rawTest g U J n β' t = ∑ i : Fin n, cp t i • (U i).val) ∧
        (∀ t, tsupport (rawTest g U J n β t : ∀ x, TangentSpace I x) ⊆
          generatorSupport U n ∧
          tsupport (rawTest g U J n β' t : ∀ x, TangentSpace I x) ⊆
          generatorSupport U n) ∧
        (∀ t, β t = 0 → c t = 0) ∧
        (∀ t, β' t = 0 → cp t = 0)

/-- Actual finite realizations admit continuous linear coefficient lifts, with no
independence or positive-dimensionality hypothesis. -/
theorem exists_realizationCoefficients (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hH : ∀ n (v : vectorH1CountableSpan g U n),
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val) :
    ∃ L : ∀ n, vectorH1CountableSpan g U n →L[ℝ] (Fin n → ℝ),
      ∀ n (v : vectorH1CountableSpan g U n),
        J n v = ∑ i : Fin n, (L n v) i • (U i).val := by
  classical
  have h (n : ℕ) : ∃ L : vectorH1CountableSpan g U n →L[ℝ] (Fin n → ℝ),
      ∀ v, J n v = ∑ i : Fin n, (L v) i • (U i).val := by
    let e : Fin n → vectorH1CountableSpan g U n := fun i =>
      ⟨compactVectorToH1 g (U i), Submodule.subset_span ⟨i, rfl⟩⟩
    let F : (Fin n → ℝ) →L[ℝ] vectorH1CountableSpan g U n :=
      (Fintype.linearCombination ℝ e).toContinuousLinearMap
    have hF : F.range = ⊤ := by
      change (Fintype.linearCombination ℝ e).range = ⊤
      rw [Fintype.range_linearCombination]
      exact (Submodule.span_range_subtype_eq_top_iff (vectorH1CountableSpan g U n)
        (fun i : Fin n => Submodule.subset_span ⟨i, rfl⟩)).mpr rfl
    obtain ⟨L, hL⟩ := F.exists_rightInverse_of_surjective hF
    have he (i : Fin n) : J n (e i) = (U i).val := by
      have hk := smoothToTensorH1Compl_vectorCoreToTensorH1_injective g
        (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support Subtype.val_injective
      have hv : compactVectorToH1 g
          (⟨J n (e i), hJ n (e i)⟩ : compactlySupportedSmoothTangentSections I M) =
          compactVectorToH1 g (U i) := hH n (e i)
      exact congrArg Subtype.val (hk hv)
    refine ⟨L, fun v => ?_⟩
    have hv : ∑ i : Fin n, (L v) i • e i = v :=
      congrArg (fun f : vectorH1CountableSpan g U n →L[ℝ]
        vectorH1CountableSpan g U n => f v) hL
    calc
      J n v = J n (∑ i : Fin n, (L v) i • e i) := congrArg (J n) hv.symm
      _ = ∑ i : Fin n, (L v) i • (U i).val := by simp only [map_sum, map_smul, he]
  choose L hL using h
  exact ⟨L, hL⟩

/-- Every continuous linear coefficient lift preserves the literal closed-slab
continuity and derivative of the native projected path. -/
theorem timeCoefficients_regular (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (L : ∀ n, vectorH1CountableSpan g U n →L[ℝ] (Fin n → ℝ))
    (a b : ℝ) (β β' : ℝ → TensorH1Compl g 1 0)
    (hβ : ContinuousOn β (Icc a b)) (hβ' : ContinuousOn β' (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) (n : ℕ) :
    ContinuousOn (fun t => L n (vectorH1TimeCoefficient g U n β t)) (Icc a b) ∧
    ContinuousOn (fun t => L n (vectorH1TimeCoefficient g U n β' t)) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun s => L n (vectorH1TimeCoefficient g U n β s))
      (L n (vectorH1TimeCoefficient g U n β' t)) (Icc a b) t := by
  have h := vectorH1TimeProjection_regular g U a b β β' hβ hβ' hd n
  exact ⟨(L n).continuous.comp_continuousOn h.2.1,
    (L n).continuous.comp_continuousOn h.2.2.2.1,
    fun t ht => (L n).hasFDerivAt.comp_hasDerivWithinAt t ((h.2.2.2.2 t ht).2)⟩

/-- A single coefficient family realizes every raw projected time test and its
derivative, with higher-trial coherence, literal compact support and exact zeros. -/
theorem exists_timeCoefficientFamily (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hH : ∀ n (v : vectorH1CountableSpan g U n),
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val) :
    TimeCoefficientFamily g U J hJ hH := by
  obtain ⟨L, hL⟩ := exists_realizationCoefficients g U J hJ hH
  refine ⟨L, hL, ?_, ?_⟩
  · intro m n hmn v
    exact (realization_coherent g U J hJ hH hmn v).trans (hL m v)
  · intro a b β β' hβ hβ' hd n
    have hr := timeCoefficients_regular g U L a b β β' hβ hβ' hd n
    refine ⟨hr.1, hr.2.1, hr.2.2, fun t => hL n _, fun t => hL n _, ?_, ?_, ?_⟩
    · intro t
      exact ⟨(realization_support g U J hJ hH n).2 _,
        (realization_support g U J hJ hH n).2 _⟩
    · intro t ht
      simp only [vectorH1TimeCoefficient, ht, map_zero]
    · intro t ht
      simp only [vectorH1TimeCoefficient, ht, map_zero]

end DifferentialGeometry.PDE.RicciFlow.ProjectedVectorTests
