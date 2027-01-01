import IndexTheory.DeRham.SingularToSmoothCohomology
import IndexTheory.DeRham.SmoothContinuousComparison

/-! # The signature theorem in ordinary singular cohomology

For a closed oriented Riemannian four-manifold, the signature of the cup-product pairing on
ordinary (continuous) singular `H²(M; ℝ)`, evaluated on the fundamental class, is one third of the
integral of the first Pontryagin form.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

universe u

/-! ### The continuous cup-product pairing and the transfer of the signature -/

section CupPairing

variable (X : SSet.{u}) in
/-- The cup-product pairing on real simplicial `H²` against a homology class `μ ∈ H₄`:
`(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def ssetCupPairing (μ : (ssetChains X).homology 4) :
    ssetCohomology X 2 →ₗ[ℝ] ssetCohomology X 2 →ₗ[ℝ] ℝ :=
  (ssetCohomologyCup X 2 2 4 rfl).compr₂ (LinearMap.applyₗ μ ∘ₗ ssetKroneckerPairing X 4)

theorem ssetCupPairing_apply {X : SSet.{u}} (μ : (ssetChains X).homology 4)
    (x y : ssetCohomology X 2) :
    ssetCupPairing X μ x y = ssetKroneckerPairing X 4 (ssetCohomologyCup X 2 2 4 rfl x y) μ :=
  rfl

/-- **The cup-product pairing of ordinary (continuous) singular cohomology** of a topological
space `M` with real coefficients, against a class `μ` of Mathlib's singular homology `H₄(M; ℝ)`:
`H²(M; ℝ) × H²(M; ℝ) → ℝ`, `(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def singularCupPairing {M : Type u} [TopologicalSpace M]
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) 4).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of M)) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2 →ₗ[ℝ]
      ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2 →ₗ[ℝ] ℝ :=
  ssetCupPairing (TopCat.toSSet.obj (TopCat.of M)) μ

end CupPairing

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- If forgetting smoothness is bijective on homology in degree `k`, then restriction is
bijective on cohomology in degree `k` (universal coefficients on both sides). -/
theorem singularToSmoothCohomology_bijective (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k)) :
    Function.Bijective (singularToSmoothCohomology I M k) := by
  let ι := LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) k) hι
  let A := ssetKroneckerPairingEquiv (TopCat.toSSet.obj (TopCat.of M)) k
  let B := kroneckerPairingEquiv I M k
  have h : ∀ x, singularToSmoothCohomology I M k x = B.symm (ι.dualMap (A x)) := by
    intro x
    rw [LinearEquiv.eq_symm_apply]
    refine LinearMap.ext fun hh => ?_
    change kroneckerPairing I M k (singularToSmoothCohomology I M k x) hh =
      ssetKroneckerPairing _ k x (smoothToSingularHomologyMap k hh)
    exact kroneckerPairing_singularToSmoothCohomology k x hh
  have hΦ : (singularToSmoothCohomology I M k : _ → _) = B.symm ∘ ι.dualMap ∘ A := funext h
  rw [hΦ]
  exact B.symm.bijective.comp (ι.dualMap.bijective.comp A.bijective)

/-- The restriction isomorphism from continuous to smooth singular cohomology, given that
forgetting smoothness is bijective on homology in that degree. -/
def singularToSmoothCohomologyEquiv (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k)) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective _ (singularToSmoothCohomology_bijective k hι)

theorem singularToSmoothCohomologyEquiv_apply (k : ℕ)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k))
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k) :
    singularToSmoothCohomologyEquiv k hι x = singularToSmoothCohomology I M k x :=
  rfl

/-- Restriction carries the continuous cup-product pairing against the image of a smooth class
`μ` to the smooth cup-product pairing against `μ`. -/
theorem singularCupPairing_smoothToSingularHomologyMap (μ : smoothSingularHomology I M 4)
    (x y : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) :
    singularCupPairing (smoothToSingularHomologyMap 4 μ) x y =
      cupPairing μ (singularToSmoothCohomology I M 2 x) (singularToSmoothCohomology I M 2 y) := by
  change ssetKroneckerPairing _ 4 (ssetCohomologyCup _ 2 2 4 rfl x y)
      (smoothToSingularHomologyMap 4 μ) =
    kroneckerPairing I M 4 (smoothCohomologyCup 2 2 4 rfl (singularToSmoothCohomology I M 2 x)
      (singularToSmoothCohomology I M 2 y)) μ
  rw [← kroneckerPairing_singularToSmoothCohomology, singularToSmoothCohomology_cup]

/-- **Signatures agree**: if forgetting smoothness is bijective on `H₂`, the continuous
cup-product pairing against the image of `μ` and the smooth one against `μ` have the same
signature. -/
theorem singularCupPairing_signature_eq_cupPairing (μ : smoothSingularHomology I M 4)
    (hι : Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) 2)) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (singularCupPairing (smoothToSingularHomologyMap 4 μ))) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap
          (singularCupPairing (smoothToSingularHomologyMap 4 μ))) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) :=
  sigPos_sub_sigNeg_eq_of_linearEquiv (singularToSmoothCohomologyEquiv 2 hι)
    fun a b => (singularCupPairing_smoothToSingularHomologyMap μ a b).symm

end Transfer

section Headline

open DifferentialGeometry IndexTheory.Analysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)

/-- **Hirzebruch signature theorem in ordinary singular cohomology** (closed oriented
Riemannian four-manifold), for the image in continuous singular homology of any smooth
fundamental class. -/
theorem singularCupPairing_signature_eq_third_integral_pontryaginForm_of_isSmoothFundamentalClass
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) (hμ : IsSmoothFundamentalClass o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (singularCupPairing (smoothToSingularHomologyMap 4 μ))) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap
          (singularCupPairing (smoothToSingularHomologyMap 4 μ))) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  (singularCupPairing_signature_eq_cupPairing μ
    (smoothToSingularHomologyMap_bijective_of_compactSpace 𝓘(ℝ, Euclidean4) 2)).trans
    (cupPairing_signature_eq_third_integral_pontryaginForm_of_isSmoothFundamentalClass g o μ hμ)

/-- **Hirzebruch signature theorem in ordinary singular cohomology**, on the continuous
fundamental class obtained from the constructed smooth fundamental class. -/
theorem singularCupPairing_deRhamTopFundamentalClass_signature :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (singularCupPairing (smoothToSingularHomologyMap 4 (deRhamTopFundamentalClass g o))))
          : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap
          (singularCupPairing (smoothToSingularHomologyMap 4 (deRhamTopFundamentalClass g o))))
            : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  singularCupPairing_signature_eq_third_integral_pontryaginForm_of_isSmoothFundamentalClass g o
    _ (isSmoothFundamentalClass_deRhamTopFundamentalClass g o)

end Headline

end IndexTheory.DeRham
