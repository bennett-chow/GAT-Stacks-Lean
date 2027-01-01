import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothComparison4
import IndexTheory.Index.PrequantPrism
import Mathlib.Tactic.Linter

/-!
# Prequantization (S1, S2): an integral closed form and its integrality defect

For a compact Hausdorff boundaryless manifold `M` and `a ∈ H²(M; ℤ)`, there are a closed
two-form `Ω` with `deRhamHom [Ω] = integralRealSmoothMap (1 ⊗ a)` and a smooth singular
`1`-cochain `γ` such that `σ ↦ ∫_σ Ω - (δγ)(σ)` takes integer values on all smooth singular
`2`-simplices (`exists_closedForm_integral`).

Proof: `a` is the class of an integral singular cocycle `φ`; its image in smooth real cohomology
is the class of the restriction `ζ` of `φ` to smooth simplices (`integralRealSmoothMap_class`),
whose values are integers. The de Rham theorem (`deRhamTheorem`, bijective in every degree on a
compact manifold) and surjectivity of `closedFormToDeRham` give `Ω`, and equality of classes
gives `γ` with `δγ = ∫Ω - ζ`.
-/

noncomputable section
open Manifold DifferentialGeometry TensorProduct
open scoped Manifold ContDiff

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham IndexTheory.SpinCIndex.IntegralRealSmoothComparison4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- **S1/S2.** An integral class is represented by a closed form whose integrals over smooth
singular `2`-simplices are integers up to the coboundary of a real `1`-cochain. -/
theorem exists_closedForm_integral (a : IndexTheory.Donaldson.IntegralH2 M) :
    ∃ (Ω : DifferentialForm I M 2)
      (hΩ : Ω ∈ LinearMap.ker (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 2))
      (γ : SmoothCochain I M 1),
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2 ⟨Ω, hΩ⟩) =
          integralRealSmoothMap I ((1 : ℝ) ⊗ₜ[ℤ] a) ∧
        ∀ σ, deRhamCochainMap 2 Ω σ - smoothCoboundary 1 γ σ ∈ intReal := by
  obtain ⟨φ, rfl⟩ := DifferentialGeometry.Topology.moduleHomologyClass_surjective _ a
  rw [integralRealSmoothMap_class]
  set Z0 := singularToSmoothCocycle I M 2
    (IndexTheory.SpinCIndex.IntegralRealSingularComparison.realDualToSingularCocycle
      (IndexTheory.SpinCIndex.IntegralRealCochainMap.realCoefficientCocycleTwo φ)) with hZ0
  obtain ⟨x, hx⟩ := (deRhamTheorem I 2).2 (smoothCocycleClass 2 Z0)
  obtain ⟨⟨Ω, hΩ⟩, rfl⟩ := DifferentialForm.closedFormToDeRham_surjective 2 x
  have hdΩ : DifferentialForm.exteriorDerivative Ω = 0 := LinearMap.mem_ker.mp hΩ
  have hx' := hx
  rw [deRhamHom_mk 2 Ω hdΩ] at hx'
  obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff 1 _ _).1 hx'
  refine ⟨Ω, hΩ, γ, hx, fun σ => ?_⟩
  have h := congrFun hγ σ
  have hval : deRhamCochainMap 2 Ω σ - smoothCoboundary 1 γ σ =
      (Z0 : SmoothCochain I M 2) σ := by
    rw [h]
    simp
  rw [hval]
  exact ⟨_, rfl⟩

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
