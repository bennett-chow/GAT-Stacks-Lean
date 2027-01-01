/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ModelChangeNormal

/-! # Actual Euclidean normal-frame coordinates in an arbitrary original tangent model -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual tangent vector represented by Euclidean normal coefficients. -/
def originalNormalVector (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (p : ℝ × M) (v : F) : TangentSpace I p.2 := ∑ i, ⟪b i, v⟫_ℝ • f i p

/-- Actual metric evaluations recover the Euclidean frame coefficients. -/
def originalNormalCoordinates (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (v : TangentSpace I p.2) : F :=
  ∑ i, (g p.1).inner p.2 (f i p) v • b i

omit [FiniteDimensional ℝ F] in
/-- Orthonormality identifies the original metric square with the Euclidean one. -/
theorem originalNormalVector_inner
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (hf : ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0)
    (v w : F) :
    (g p.1).inner p.2 (originalNormalVector b f p v) (originalNormalVector b f p w) =
      ⟪v, w⟫_ℝ := by
  simp only [originalNormalVector, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [real_inner_comm v, mul_comm] using b.sum_inner_mul_inner v w

omit [FiniteDimensional ℝ F] in
/-- The actual coefficient map is a left inverse of the normal-frame map. -/
theorem originalNormalCoordinates_vector
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (hf : ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0) (v : F) :
    originalNormalCoordinates b f g p (originalNormalVector b f p v) = v := by
  simp only [originalNormalCoordinates, originalNormalVector, map_sum, map_smul,
    smul_eq_mul, hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact b.sum_repr' v

/-- In equal dimensions the actual coefficients reconstruct every original tangent vector. -/
theorem originalNormalVector_coordinates (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (hf : ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0)
    (w : TangentSpace I p.2) :
    originalNormalVector b f p (originalNormalCoordinates b f g p w) = w := by
  let L : F →L[ℝ] E := ∑ i, (innerSL ℝ (b i)).smulRight (show E from f i p)
  have hL (v : F) : L v = (originalNormalVector b f p v : E) := by
    simp only [L, sum_apply, originalNormalVector]
    rfl
  have hi : Function.Injective L := by
    intro v u hvu
    have h := congrArg (originalNormalCoordinates b f g p) hvu
    simpa only [hL, originalNormalCoordinates_vector b f g p hf] using h
  have hsur := LinearMap.surjective_of_injective
    (f := (e.toContinuousLinearMap.comp L).toLinearMap) (e.injective.comp hi)
  obtain ⟨v, hv⟩ := hsur (e (show E from w))
  have hvw : L v = (show E from w) := e.injective hv
  rw [hL] at hvw
  rw [← hvw, originalNormalCoordinates_vector b f g p hf]

end RicciFlow.Geometry.Exponential
