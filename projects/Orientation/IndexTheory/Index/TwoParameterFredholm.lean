import IndexTheory.Index.FredholmRestrictedParameter
import IndexTheory.Index.CompactPerturbationFredholm
import IndexTheory.Index.FredholmRealification

/-!
# The two actual universal-parameter derivative operators

The curvature-only derivative is a bounded target isomorphism composed with the
parameter projection on the actual kernel of `U(e,a)=D e+B a`. Adding a compact
quadratic derivative preserves Fredholmness and the actual integer index.

For a complex Dirac operator, the real operators therefore both have index twice
its complex index. This module combines independently proved functional-analytic
producers; it does not assert geometric universal transversality, compactness of
the actual SW quadratic derivative, or a Sard–Smale theorem.
-/

noncomputable section
namespace IndexTheory.Index.TwoParameterFredholm

open RestrictedParameter

section General

variable {𝕜 E F K Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The actual curvature-only derivative after its bounded target
identification (geometrically, the Coulomb isomorphism `-d⁺`). -/
def parameterDerivative (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z) :
    (augmentedMap D B).ker →L[𝕜] Z :=
  L.toContinuousLinearMap.comp (parameterProjection D B)

@[simp] theorem parameterDerivative_apply (D : E →L[𝕜] F) (B : K →L[𝕜] F)
    (L : K ≃L[𝕜] Z) (x : (augmentedMap D B).ker) :
    parameterDerivative D B L x = L (x : E × K).2 := rfl

/-- The target isomorphism preserves the genuine Fredholm projection theorem. -/
theorem isFredholm_parameterDerivative [CompleteSpace E] [CompleteSpace K]
    (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z)
    (hD : D.IsFredholm) (hU : Function.Surjective (augmentedMap D B)) :
    (parameterDerivative D B L).IsFredholm :=
  ContinuousLinearMap.isFredholm_equiv_comp.mpr (isFredholm_parameterProjection D B hD hU)

/-- The curvature-only derivative has the actual index of the original slice
operator, without any numerical index formula or assigned kernel model. -/
theorem parameterDerivative_index [CompleteSpace E] [CompleteSpace K]
    (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z)
    (hD : D.IsFredholm) (hU : Function.Surjective (augmentedMap D B)) :
    (parameterDerivative D B L).toLinearMap.index = D.toLinearMap.index := by
  have hproj := isFredholm_parameterProjection D B hD hU
  have hL : L.toContinuousLinearMap.toLinearMap.index = 0 :=
    LinearMap.index_of_bijective L.bijective
  change (L.toContinuousLinearMap.comp (parameterProjection D B)).toLinearMap.index = _
  rw [L.isFredholm.index_comp hproj, hL, zero_add, parameterProjection_index D B hU]

/-- The quadratic-perturbed derivative is actually Fredholm once its added
operator is compact on the actual universal tangent kernel. -/
theorem isFredholm_parameterDerivative_add_compact
    [CompleteSpace E] [CompleteSpace K] [CompleteSpace Z]
    (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z)
    (Q : (augmentedMap D B).ker →L[𝕜] Z)
    (hD : D.IsFredholm) (hU : Function.Surjective (augmentedMap D B))
    (hQ : IsCompactOperator Q) : (parameterDerivative D B L + Q).IsFredholm :=
  isFredholm_add_compact _ Q (isFredholm_parameterDerivative D B L hD hU) hQ

/-- Both actual universal-parameter derivative indices agree. -/
theorem parameterDerivative_add_compact_index
    [CompleteSpace E] [CompleteSpace K] [CompleteSpace Z]
    (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z)
    (Q : (augmentedMap D B).ker →L[𝕜] Z)
    (hD : D.IsFredholm) (hU : Function.Surjective (augmentedMap D B))
    (hQ : IsCompactOperator Q) :
    (parameterDerivative D B L + Q).toLinearMap.index = D.toLinearMap.index := by
  rw [index_add_compact _ Q (isFredholm_parameterDerivative D B L hD hU) hQ,
    parameterDerivative_index D B L hD hU]

/-- Regularity of the curvature-only parameter derivative forces the original
slice operator to be onto, because its target identification is an isomorphism. -/
theorem surjective_of_regular_parameterDerivative
    (D : E →L[𝕜] F) (B : K →L[𝕜] F) (L : K ≃L[𝕜] Z)
    (hU : Function.Surjective (augmentedMap D B))
    (hregular : Function.Surjective (parameterDerivative D B L)) :
    Function.Surjective D := by
  apply surjective_of_parameterProjection_surjective D B hU
  intro a
  obtain ⟨x, hx⟩ := hregular (L a)
  exact ⟨x, L.injective hx⟩

end General

section ComplexReal

variable {E F K Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The real curvature-only derivative built from the SAME actual complex
operator and the actual real coupling, rather than an independent real model. -/
def realParameterDerivative (D : E →L[ℂ] F) (B : K →L[ℝ] F) (L : K ≃L[ℝ] Z) :
    (augmentedMap (D.restrictScalars ℝ) B).ker →L[ℝ] Z :=
  parameterDerivative (D.restrictScalars ℝ) B L

/-- Actual complex-to-real two-parameter derivative bridge: both maps are
Fredholm and both actual real indices equal twice the complex Dirac index. -/
theorem two_real_derivatives_fredholm_and_index
    [CompleteSpace E] [CompleteSpace K] [CompleteSpace Z]
    (D : E →L[ℂ] F) (B : K →L[ℝ] F) (L : K ≃L[ℝ] Z)
    (Q : (augmentedMap (D.restrictScalars ℝ) B).ker →L[ℝ] Z)
    (hD : D.IsFredholm)
    (hU : Function.Surjective (augmentedMap (D.restrictScalars ℝ) B))
    (hQ : IsCompactOperator Q) :
    (realParameterDerivative D B L).IsFredholm ∧
      (realParameterDerivative D B L + Q).IsFredholm ∧
      (realParameterDerivative D B L).toLinearMap.index = 2 * D.toLinearMap.index ∧
      (realParameterDerivative D B L + Q).toLinearMap.index = 2 * D.toLinearMap.index := by
  have hDr := isFredholm_realification D hD
  refine ⟨isFredholm_parameterDerivative _ B L hDr hU,
    isFredholm_parameterDerivative_add_compact _ B L Q hDr hU hQ, ?_, ?_⟩
  · exact (parameterDerivative_index _ B L hDr hU).trans (index_realification D)
  · exact (parameterDerivative_add_compact_index _ B L Q hDr hU hQ).trans
      (index_realification D)

/-- Regularity of F2 returns surjectivity of the ORIGINAL complex Dirac map.
No compactness or numerical characteristic-number formula is needed here. -/
theorem complex_surjective_of_regular_realParameterDerivative
    (D : E →L[ℂ] F) (B : K →L[ℝ] F) (L : K ≃L[ℝ] Z)
    (hU : Function.Surjective (augmentedMap (D.restrictScalars ℝ) B))
    (hregular : Function.Surjective (realParameterDerivative D B L)) :
    Function.Surjective D :=
  surjective_of_regular_parameterDerivative (D.restrictScalars ℝ) B L hU hregular

end ComplexReal

end IndexTheory.Index.TwoParameterFredholm
