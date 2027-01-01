import IndexTheory.Analysis.SmoothAlternatingPotentialGreenIdentities

/-! # Orthogonality in the existing exterior-metric pairing

The tensor L² normalization is transported explicitly by the positive degree
factorial. Projection and Green therefore retain their canonical geometric
pairing laws in every degree.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)
variable (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
  (W : (tensorL2AlternatingProjection g k).range →L[ℝ]
    (tensorL2AlternatingProjection g k).range)
  (hQ : ∀ w : (tensorL2AlternatingProjection g k).range,
    homTensorRSFieldL2 g k k Q (w : TensorL2 0 k g) = (W w : TensorL2 0 k g))
  {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (hW : W.toLinearMap.IsSymmetric)

/-- The smooth projection is symmetric for the established exterior L² metric. -/
theorem smoothAlternatingPotentialProjection_pairing (α β : DifferentialForm I M k) :
    metricFormL2Inner g (smoothAlternatingPotentialProjection g k Q W hQ hc α) β =
      metricFormL2Inner g α (smoothAlternatingPotentialProjection g k Q W hQ hc β) := by
  have hfactor : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  apply mul_left_cancel₀ hfactor
  rw [← smoothFormToAlternatingL2_inner, ← smoothFormToAlternatingL2_inner,
    smoothAlternatingPotentialProjection_toL2, smoothAlternatingPotentialProjection_toL2]
  exact Submodule.inner_starProjection_left_eq_right _ _ _

/-- Smooth Green is symmetric for the established exterior L² metric. -/
theorem smoothAlternatingPotentialGreen_pairing (α β : DifferentialForm I M k) :
    metricFormL2Inner g (smoothAlternatingPotentialGreen g k Q W hQ hc hW α) β =
      metricFormL2Inner g α (smoothAlternatingPotentialGreen g k Q W hQ hc hW β) := by
  have hfactor : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  apply mul_left_cancel₀ hfactor
  rw [← smoothFormToAlternatingL2_inner, ← smoothFormToAlternatingL2_inner,
    smoothAlternatingPotentialGreen_toL2, smoothAlternatingPotentialGreen_toL2]
  exact (shiftedPotentialGreen_isSelfAdjoint (alternatingTensorInclusion g k)
    (alternatingTensorInclusion_isCompactOperator g k) W hW hc).isSymmetric _ _

variable (L : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k)
  (hL : ∀ α, shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
    (smoothFormToAlternatingL2 g k (L α + c • α)) = smoothFormToAlternatingL2 g k α)
include hL in
/-- The harmonic complement is orthogonal to every form in the actual kernel. -/
theorem smoothAlternatingPotentialProjection_complement_pairing
    (α η : DifferentialForm I M k) (hη : L η = 0) :
    metricFormL2Inner g (α - smoothAlternatingPotentialProjection g k Q W hQ hc α) η = 0 := by
  have hfactor : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hi := Submodule.starProjection_inner_eq_zero
    (K := eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap c⁻¹)
    (smoothFormToAlternatingL2 g k α) (smoothFormToAlternatingL2 g k η)
    ((smoothAlternatingPotential_mem_eigenspace_iff g k W hc L hL η).mpr hη)
  rw [← smoothAlternatingPotentialProjection_toL2 g k Q W hQ hc α, ← map_sub,
    smoothFormToAlternatingL2_inner] at hi
  exact (mul_eq_zero.mp hi).resolve_left hfactor

include hL in
/-- The smooth harmonic projection is characterized by its kernel value and
orthogonality of the error, using the actual exterior metric. -/
theorem smoothAlternatingPotentialProjection_unique
    (α β : DifferentialForm I M k) (hβ : L β = 0)
    (horth : ∀ η, L η = 0 → metricFormL2Inner g (α - β) η = 0) :
    β = smoothAlternatingPotentialProjection g k Q W hQ hc α := by
  let η := β - smoothAlternatingPotentialProjection g k Q W hQ hc α
  have hη : L η = 0 := by
    dsimp only [η]
    rw [map_sub, hβ, smoothAlternatingPotential_operator_projection g k Q W hQ hc L hL]
    exact sub_self 0
  have h₁ := horth η hη
  have h₂ := smoothAlternatingPotentialProjection_complement_pairing g k Q W hQ hc L hL α η hη
  have i₁ := smoothFormToAlternatingL2_inner g (α - β) η
  have i₂ := smoothFormToAlternatingL2_inner g
    (α - smoothAlternatingPotentialProjection g k Q W hQ hc α) η
  rw [h₁, mul_zero, map_sub, inner_sub_left] at i₁
  rw [h₂, mul_zero, map_sub, inner_sub_left] at i₂
  have hz : smoothFormToAlternatingL2 g k η = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (smoothFormToAlternatingL2 g k
      (β - smoothAlternatingPotentialProjection g k Q W hQ hc α))
      (smoothFormToAlternatingL2 g k η) = 0
    simp only [η, map_sub, inner_sub_left, inner_sub_right] at i₁ i₂ ⊢
    linarith
  apply sub_eq_zero.mp
  apply smoothFormToAlternatingL2_injective g k
  simpa only [map_zero] using hz

include hL in
/-- Green is the unique smooth solution with zero harmonic projection. -/
theorem smoothAlternatingPotentialGreen_unique
    (α β : DifferentialForm I M k)
    (hβ : L β = α - smoothAlternatingPotentialProjection g k Q W hQ hc α)
    (hPβ : smoothAlternatingPotentialProjection g k Q W hQ hc β = 0) :
    β = smoothAlternatingPotentialGreen g k Q W hQ hc hW α := by
  have h := smoothAlternatingPotential_green_operator g k Q W hQ hc hW L hL β
  rw [hβ, map_sub, smoothAlternatingPotentialGreen_projection, hPβ, sub_zero, sub_zero] at h
  exact h.symm

end IndexTheory.Analysis
