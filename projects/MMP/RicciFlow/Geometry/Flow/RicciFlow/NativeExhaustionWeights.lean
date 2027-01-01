/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDefectMeasurability

/-! # Recover both mixed weights on the original moving measures -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The limiting projection has the same action bound. Restriction to
the open sets before extension by zero can only decrease the cost. -/
def nativeExhaustionWeightsContract (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (O Ω : ℕ → Set M) (u : ℕ → ℝ → M → ℝ)
    (v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A V : ℝ),
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let H := fun t z => tensorSq (g t) (hermitianHessian (g t) z)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ t ∂ν, IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V ∧ Integrable (C t) (m t)) →
    Integrable (fun t => ∫ x, C t x ∂m t) ν →
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ (∀ᵐ x ∂m t, ∀ᶠ j in atTop, x ∈ Ω j) ∧
      (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j t) x) ∧
      nativeScalarTestLimit (g t) O (fun j => u j t) (v t)) →
    (∀ j, nativeActionBound ν (fun t => (m t).restrict (Ω j)) (fun t => H t (u j t)) A) →
    nativeActionBound ν m (fun t => H t (v t)) A ∧
      (∀ j, nativeActionBound ν m (fun t => (O j).indicator (H t (u j t))) A) ∧
      (∃ D, nativeActionBound ν m (fun _ _ => (Module.finrank ℝ E : ℝ)) D) ∧
      ∃ D, nativeActionBound ν m (fun t x => 4 * tensorSq (g t) (ricciBilinear (g t)) x) D

/-- The dimension and four times the Ricci square are admissible
weights on the same ambient space as the projected Hessians. -/
theorem native_exhaustion_weights (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeExhaustionWeightsContract g := by
  intro ν _ O Ω u v A V m H C hs hV hJ hg hu
  refine ⟨native_hermitian_limit g ν O Ω u v A hs hg hu, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨w, iw, hb, hw⟩ := hu j
    refine ⟨w, iw, hb, ?_⟩
    filter_upwards [hw] with t ht
    have hle : (m t).restrict (O j) ≤ (m t).restrict (Ω j) :=
      Measure.restrict_mono (hs j).2.2.1 le_rfl
    have hm := (hs j).1.measurableSet
    refine ⟨(integrable_indicator_iff hm).mpr (ht.1.mono_measure hle),
      ae_of_all _ fun _ => indicator_nonneg (fun x _ => tensorSq_nonneg (g t) _ x) _, ?_⟩
    rw [integral_indicator hm]
    exact (integral_mono_measure hle ht.2.1 ht.1).trans ht.2.2
  · let d : ℝ := Module.finrank ℝ E
    refine ⟨∫ _ : ℝ, V * d ∂ν, fun _ => V * d, integrable_const _, le_rfl, ?_⟩
    filter_upwards [hV] with t ht
    let _ := ht.1
    refine ⟨integrable_const _, ae_of_all _ fun _ => Nat.cast_nonneg _, ?_⟩
    rw [integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2.1 (Nat.cast_nonneg _)
  · let w := fun t => 4 * ∫ x, C t x ∂m t
    refine ⟨∫ t, w t ∂ν, w, hJ.const_mul 4, le_rfl, ?_⟩
    filter_upwards [hV] with t ht
    let S := tensorSq (g t) (ricciBilinear (g t))
    have hS : Continuous S := (tensorSq_ricci_smooth (g t)).continuous
    have hle (x) : S x ≤ C t x :=
      le_add_of_nonneg_left (div_nonneg (sq_nonneg _) zero_le_two)
    have hi : Integrable S (m t) := by
      refine ht.2.2.mono' hS.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ S x from tensorSq_nonneg _ _ _)]
      exact hle x
    refine ⟨hi.const_mul 4,
      ae_of_all _ fun x => mul_nonneg (by norm_num) (tensorSq_nonneg (g t) _ x), ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono hi ht.2.2 hle) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow
end
