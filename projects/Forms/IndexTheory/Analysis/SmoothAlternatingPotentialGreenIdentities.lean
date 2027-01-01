import IndexTheory.Analysis.SmoothAlternatingPotentialGreen
import IndexTheory.Analysis.ShiftedPotentialGreenCore

/-! # Green identities for smooth operators identified by their actual resolvent

This analytic adapter requires the smooth-core tying equation for the particular
operator. The geometric Hodge theorem must prove that equation for its actual
differential Laplacian; the adapter does not assume a Hodge existence package.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff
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
  (L : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k)
  (hL : ∀ α, shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
    (smoothFormToAlternatingL2 g k (L α + c • α)) = smoothFormToAlternatingL2 g k α)

include hL
omit [NeZero (Module.finrank ℝ E)] in
/-- The reciprocal-shift eigenspace is precisely the realized smooth kernel. -/
theorem smoothAlternatingPotential_mem_eigenspace_iff (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k α ∈
      eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap c⁻¹ ↔
    L α = 0 := by
  have hcn : c ≠ 0 := by have := norm_nonneg W; linarith
  have he := hL α
  rw [map_add, map_smul, map_add, map_smul] at he
  constructor
  · intro h
    have hh := mem_eigenspace_iff.mp h
    change shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k α) = c⁻¹ • smoothFormToAlternatingL2 g k α at hh
    rw [hh, smul_smul, mul_inv_cancel₀ hcn, one_smul] at he
    have hz : shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
        (smoothFormToAlternatingL2 g k (L α)) = 0 := by
      have he' : shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
          (smoothFormToAlternatingL2 g k (L α)) + smoothFormToAlternatingL2 g k α =
          0 + smoothFormToAlternatingL2 g k α := by simpa only [zero_add] using he
      exact add_right_cancel he'
    apply smoothFormToAlternatingL2_injective g k
    apply shiftedPotentialResolvent_injective _ (alternatingTensorInclusion_denseRange g k) W hc
    simpa only [map_zero] using hz
  · intro hz
    apply mem_eigenspace_iff.mpr
    change shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k α) = c⁻¹ • smoothFormToAlternatingL2 g k α
    rw [hz, map_zero, map_zero, zero_add] at he
    have hh := congrArg (fun u => c⁻¹ • u) he
    simpa only [smul_smul, inv_mul_cancel₀ hcn, one_smul] using hh

/-- The smooth projection takes values in the kernel of the identified operator. -/
theorem smoothAlternatingPotential_operator_projection (α : DifferentialForm I M k) :
    L (smoothAlternatingPotentialProjection g k Q W hQ hc α) = 0 := by
  apply (smoothAlternatingPotential_mem_eigenspace_iff g k W hc L hL _).mp
  rw [smoothAlternatingPotentialProjection_toL2]
  exact Submodule.starProjection_apply_mem _ _

/-- The operator composed with smooth Green is the harmonic complement. -/
theorem smoothAlternatingPotential_operator_green (α : DifferentialForm I M k) :
    L (smoothAlternatingPotentialGreen g k Q W hQ hc hW α) =
      α - smoothAlternatingPotentialProjection g k Q W hQ hc α := by
  apply smoothFormToAlternatingL2_injective g k
  have he := hL (smoothAlternatingPotentialGreen g k Q W hQ hc hW α)
  rw [map_add, map_smul, smoothAlternatingPotentialGreen_toL2] at he
  have ha := congrArg (fun A => A (smoothFormToAlternatingL2 g k α))
    (shiftedPotentialGreen_resolvent (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc)
  have hi := shiftedPotentialResolvent_injective _
    (alternatingTensorInclusion_denseRange g k) W hc (he.trans ha)
  change smoothFormToAlternatingL2 g k
      (L (smoothAlternatingPotentialGreen g k Q W hQ hc hW α)) +
      c • shiftedPotentialGreen (alternatingTensorInclusion g k)
        (alternatingTensorInclusion_isCompactOperator g k) W hW hc
        (smoothFormToAlternatingL2 g k α) =
    (smoothFormToAlternatingL2 g k α -
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
        c⁻¹).starProjection (smoothFormToAlternatingL2 g k α)) +
      c • shiftedPotentialGreen (alternatingTensorInclusion g k)
        (alternatingTensorInclusion_isCompactOperator g k) W hW hc
        (smoothFormToAlternatingL2 g k α) at hi
  rw [map_sub, smoothAlternatingPotentialProjection_toL2]
  exact add_right_cancel hi

/-- Smooth Green composed with the identified operator is the harmonic complement. -/
theorem smoothAlternatingPotential_green_operator (α : DifferentialForm I M k) :
    smoothAlternatingPotentialGreen g k Q W hQ hc hW (L α) =
      α - smoothAlternatingPotentialProjection g k Q W hQ hc α := by
  apply smoothFormToAlternatingL2_injective g k
  rw [smoothAlternatingPotentialGreen_toL2, map_sub, smoothAlternatingPotentialProjection_toL2]
  apply shiftedPotentialGreen_eq_sub_projection_of_resolvent_eq
  simpa only [map_add, map_smul] using hL α

include hW in
/-- The kernel projection annihilates the range of the identified operator. -/
theorem smoothAlternatingPotential_projection_operator (α : DifferentialForm I M k) :
    smoothAlternatingPotentialProjection g k Q W hQ hc (L α) = 0 := by
  have h := congrArg L
    (smoothAlternatingPotential_green_operator g k Q W hQ hc hW L hL α)
  rw [smoothAlternatingPotential_operator_green g k Q W hQ hc hW L hL, map_sub,
    smoothAlternatingPotential_operator_projection g k Q W hQ hc L hL, sub_zero] at h
  have he : L α - smoothAlternatingPotentialProjection g k Q W hQ hc (L α) = L α - 0 := by
    simpa only [sub_zero] using h
  exact sub_right_inj.mp he

/-- The projection fixes exactly the kernel of the identified smooth operator. -/
theorem smoothAlternatingPotentialProjection_eq_self_iff (α : DifferentialForm I M k) :
    smoothAlternatingPotentialProjection g k Q W hQ hc α = α ↔ L α = 0 := by
  rw [← smoothAlternatingPotential_mem_eigenspace_iff g k W hc L hL α]
  constructor
  · intro h
    rw [← h, smoothAlternatingPotentialProjection_toL2]
    exact Submodule.starProjection_apply_mem _ _
  · intro h
    apply smoothFormToAlternatingL2_injective g k
    rw [smoothAlternatingPotentialProjection_toL2]
    exact Submodule.starProjection_eq_self_iff.mpr h

/-- Compactness gives finite dimension of the actual smooth kernel. -/
theorem finiteDimensional_smoothAlternatingPotential_ker : FiniteDimensional ℝ L.ker := by
  have hcn : c ≠ 0 := by have := norm_nonneg W; linarith
  let := ContinuousLinearMap.finite_dimensional_eigenspace
    (shiftedPotentialResolvent_isCompactOperator (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hc) c⁻¹ (inv_ne_zero hcn)
  let J : L.ker →ₗ[ℝ]
      eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap c⁻¹ :=
    { toFun := fun α => ⟨smoothFormToAlternatingL2 g k α,
        (smoothAlternatingPotential_mem_eigenspace_iff g k W hc L hL α).mpr α.property⟩
      map_add' := fun α β => Subtype.ext (map_add (smoothFormToAlternatingL2 g k) (α : DifferentialForm I M k) (β : DifferentialForm I M k))
      map_smul' := fun a α => Subtype.ext (map_smul (smoothFormToAlternatingL2 g k) a (α : DifferentialForm I M k)) }
  apply FiniteDimensional.of_injective J
  intro α β h
  apply Subtype.ext
  exact smoothFormToAlternatingL2_injective g k (congrArg Subtype.val h)

end IndexTheory.Analysis
