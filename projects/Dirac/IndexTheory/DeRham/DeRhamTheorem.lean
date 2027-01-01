import IndexTheory.DeRham.DeRhamDisjointUnionStep
import IndexTheory.DeRham.DeRhamMayerVietorisStep
import IndexTheory.DeRham.DeRhamMultiplicative
import IndexTheory.DeRham.SingularSignatureComparison

/-! # The de Rham theorem for compact manifolds

* `deRhamTheorem`: for a compact Hausdorff boundaryless manifold `M` modelled on a
  finite-dimensional real normed space, the de Rham homomorphism
  `deRhamHom k : H^k_dR(M) → H^k_smooth(M; ℝ)` (integration over smooth singular simplices) is
  bijective in every degree; `deRhamEquiv k` is the resulting linear isomorphism, and it is
  multiplicative: `deRhamEquiv (p + q) [α ∧ β] = deRhamEquiv p [α] ∪ deRhamEquiv q [β]`
  (`deRhamEquiv_wedge`).
* The signature theorem with the de Rham inputs discharged: on a closed oriented Riemannian
  four-manifold, the signature of the singular cup-product pairing `(x, y) ↦ ⟨x ∪ y, μ⟩` equals
  the de Rham signature, `∫ metricSignatureDensity4` and `(1/3) ∫ p₁`, for every class `μ`
  satisfying the analytic fundamental-class property (HF), in particular for
  `deRhamFundamentalClass` when `H⁴_dR` is finite-dimensional.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

/-! ### The de Rham theorem -/

section Theorem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- A compact manifold is de Rham. -/
theorem isDeRhamIso_of_compactSpace_of_finiteDimensional : IsDeRhamIso I M :=
  deRhamTheorem_of_compactSpace' I (mayerVietorisStep (I := 𝓘(ℝ, E)) (N := E))
    (mayerVietorisStep (I := I) (N := M))

/-- **The de Rham theorem.** For a compact Hausdorff boundaryless manifold modelled on a
finite-dimensional real normed space, integration over smooth singular simplices induces a
bijection `H^k_dR(M) → H^k_smooth(M; ℝ)` in every degree. -/
theorem deRhamTheorem (k : ℕ) : Function.Bijective (deRhamHom (I := I) (M := M) k) :=
  isDeRhamIso_of_compactSpace_of_finiteDimensional I k

/-- The de Rham isomorphism `H^k_dR(M) ≃ H^k_smooth(M; ℝ)`. -/
def deRhamEquiv (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective (deRhamHom k) (deRhamTheorem I k)

theorem deRhamEquiv_apply (k : ℕ) (c : deRhamCohomology (IM := I) (M := M) k) :
    deRhamEquiv I k c = deRhamHom k c := rfl

/-- The de Rham isomorphism is multiplicative: it carries the wedge product of closed forms to
the cup product. -/
theorem deRhamEquiv_wedge {p q : ℕ} (α : DifferentialForm I M p) (β : DifferentialForm I M q)
    (hα : exteriorDerivative α = 0) (hβ : exteriorDerivative β = 0) :
    deRhamEquiv I (p + q) (closedFormToDeRham (p + q)
        ⟨DifferentialForm.wedge α β,
          LinearMap.mem_ker.2 (exteriorDerivative_wedge_eq_zero hα hβ)⟩) =
      smoothCohomologyCup p q (p + q) rfl
        (deRhamEquiv I p (closedFormToDeRham p ⟨α, LinearMap.mem_ker.2 hα⟩))
        (deRhamEquiv I q (closedFormToDeRham q ⟨β, LinearMap.mem_ker.2 hβ⟩)) :=
  deRhamHom_wedge α β hα hβ

end Theorem

/-! ### Multiplicativity in degrees `2 + 2` -/

section Cup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- **(HM) proved**: the de Rham homomorphism is multiplicative in degrees `2 + 2`. -/
theorem deRhamCupCompatible : DeRhamCupCompatible I M := fun α β =>
  (deRhamHom_wedge_two_two (α : DifferentialForm I M 2) (β : DifferentialForm I M 2)
    (LinearMap.mem_ker.mp α.2) (LinearMap.mem_ker.mp β.2)).symm

end Cup

/-! ### The signature theorem with the de Rham inputs discharged -/

section Signature

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

/-- The signature of the singular cup-product pairing against any class `μ` with the analytic
fundamental-class property (HF) is the de Rham signature. -/
theorem cupPairing_signature_eq_deRhamTwoFormPairing_of_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) :=
  cupPairing_signature_eq_deRhamTwoFormPairing g o μ (deRhamTheorem 𝓘(ℝ, Euclidean4) 2)
    deRhamCupCompatible HF

/-- **Signature theorem for the singular cup-product pairing**: for any class `μ` with the
analytic fundamental-class property (HF), the signature of `(x, y) ↦ ⟨x ∪ y, μ⟩` is
`(1/3) ∫ p₁`. -/
theorem cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  cupPairing_signature_eq_third_integral_pontryaginForm g o μ (deRhamTheorem 𝓘(ℝ, Euclidean4) 2)
    deRhamCupCompatible HF

/-- The de Rham fundamental class, with `deRhamHom 4` bijective by the de Rham theorem. -/
def deRhamFundamentalClass' (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4 :=
  deRhamFundamentalClass g o (deRhamTheorem 𝓘(ℝ, Euclidean4) 4)

theorem isDeRhamFundamentalClass_deRhamFundamentalClass'
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    IsDeRhamFundamentalClass g o (deRhamFundamentalClass' g o) :=
  isDeRhamFundamentalClass_deRhamFundamentalClass g o _

/-- **Signature theorem on the de Rham fundamental class**, the only remaining hypothesis being
finite-dimensionality of `H⁴_dR(M)`: the signature of the singular cup-product pairing
`(x, y) ↦ ⟨x ∪ y, μ⟩` equals the de Rham signature and `(1/3) ∫ p₁`. -/
theorem cupPairing_deRhamFundamentalClass_signature
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    ((sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamFundamentalClass' g o))) :
        ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamFundamentalClass' g o))) :
          ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)) ∧
    ((sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamFundamentalClass' g o))) :
        ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamFundamentalClass' g o))) :
          ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o)) :=
  ⟨cupPairing_signature_eq_deRhamTwoFormPairing_of_isDeRhamFundamentalClass g o _
      (isDeRhamFundamentalClass_deRhamFundamentalClass' g o),
    cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass g o _
      (isDeRhamFundamentalClass_deRhamFundamentalClass' g o)⟩

end Signature

section Density

open MeasureTheory DifferentialGeometry.Integral.Measure

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

private local instance drtMeasurableSpace : MeasurableSpace M := borel M
private local instance drtBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The signature of the singular cup-product pairing against any class `μ` with property (HF)
is the integral of the signature curvature density. -/
theorem cupPairing_signature_eq_integral_metricSignatureDensity4_of_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      ∫ x, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
  cupPairing_signature_eq_integral_metricSignatureDensity4 g o μ
    (deRhamTheorem 𝓘(ℝ, Euclidean4) 2) deRhamCupCompatible HF

end Density

end IndexTheory.DeRham
