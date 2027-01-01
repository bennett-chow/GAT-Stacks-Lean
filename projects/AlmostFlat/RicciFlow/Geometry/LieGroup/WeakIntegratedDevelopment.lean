/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakCoefficientTransport
import RicciFlow.Geometry.LieGroup.WeakDevelopmentAt
import RicciFlow.Geometry.LieGroup.SolvableIntegration

/-! # Weak development into the specified actual integrating Lie group

The original coefficient core, its bracket, and the specified tangent Lie
equivalence are retained. The conclusion is j⁻¹ ∘ θ ∘ df = omega.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set Metric LieGroup
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Develop the continuous weak form into the same actual integrating group,
using its constructed coordinates and specified tangent identification. -/
theorem exists_C1_local_development_of_weak_at (s : OrderedIntegration L)
    {omega : P → P →L[ℝ] L} {U : Set P} (hU : IsOpen U) {x₀ : P} (hx₀ : x₀ ∈ U)
    (homega : ContinuousOn omega U) (hweak : HasWeakMaurerCartanEquationOn omega U μ) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ f : P → s.Group,
      ContMDiffOn 𝓘(ℝ, P) s.model 1 f (ball x₀ r) ∧ f x₀ = 1 ∧
      ∀ x ∈ ball x₀ r,
        s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (show P →L[ℝ] GroupLieAlgebra s.model s.Group from
            leftTrivializedDifferential (I := s.model) (J := 𝓘(ℝ, P)) f x) = omega x := by
  let e : L ≃L[ℝ] GroupLieAlgebra s.model s.Group :=
    s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv
  let eta : P → P →L[ℝ] s.Model := fun x => e.toContinuousLinearMap.comp (omega x)
  have heta : ContinuousOn eta U := continuousOn_const.clm_comp homega
  obtain ⟨r, hr, hrU, f, hf, hfzero, hdf⟩ :=
    LieGroup.exists_C1_local_development_of_weak_at s.coordinates.diffeomorph s.coordinates.zero
      hU hx₀ heta (hweak.comp_tangentEquiv s.tangentEquiv)
  refine ⟨r, hr, hrU, f, hf, hfzero, ?_⟩
  intro x hx
  change e.symm.toContinuousLinearMap.comp
    (show P →L[ℝ] s.Model from leftTrivializedDifferential
      (I := s.model) (J := 𝓘(ℝ, P)) f x) = omega x
  rw [hdf x hx]
  ext v
  exact e.symm_apply_apply (omega x v)

/-- A weak coframe in the original algebra develops into the specified group
as an actual C¹ local diffeomorphism, with the exact j⁻¹-valued pullback equation. -/
theorem exists_C1_local_development_of_weak_coframe_at (s : OrderedIntegration L)
    {omega : P → P →L[ℝ] L} {U : Set P} (hU : IsOpen U) {x₀ : P} (hx₀ : x₀ ∈ U)
    (homega : ContinuousOn omega U) (hweak : HasWeakMaurerCartanEquationOn omega U μ)
    (hcoframe : ∀ x ∈ U, Function.Bijective (omega x)) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ f : P → s.Group,
      ContMDiffOn 𝓘(ℝ, P) s.model 1 f (ball x₀ r) ∧ f x₀ = 1 ∧
      ∀ x ∈ ball x₀ r,
        s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (show P →L[ℝ] GroupLieAlgebra s.model s.Group from
            leftTrivializedDifferential (I := s.model) (J := 𝓘(ℝ, P)) f x) = omega x ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, P) s.model 1 f x := by
  let e : L ≃L[ℝ] GroupLieAlgebra s.model s.Group :=
    s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv
  let eta : P → P →L[ℝ] s.Model := fun x => e.toContinuousLinearMap.comp (omega x)
  have heta : ContinuousOn eta U := continuousOn_const.clm_comp homega
  have heco : ∀ x ∈ U, Function.Bijective (eta x) :=
    fun x hx => e.bijective.comp (hcoframe x hx)
  obtain ⟨r, hr, hrU, f, hf, hfzero, hdf⟩ :=
    LieGroup.exists_C1_local_development_of_weak_coframe_at
      s.coordinates.diffeomorph s.coordinates.zero hU hx₀ heta
      (hweak.comp_tangentEquiv s.tangentEquiv) heco
  refine ⟨r, hr, hrU, f, hf, hfzero, fun x hx => ⟨?_, (hdf x hx).2⟩⟩
  change e.symm.toContinuousLinearMap.comp
    (show P →L[ℝ] s.Model from leftTrivializedDifferential
      (I := s.model) (J := 𝓘(ℝ, P)) f x) = omega x
  rw [(hdf x hx).1]
  ext v
  exact e.symm_apply_apply (omega x v)

end LieAlgebra.OrderedIntegration
