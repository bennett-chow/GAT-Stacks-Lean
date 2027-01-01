import IndexTheory.DeRham.SmoothFundamentalClass
import IndexTheory.DeRham.SmoothFundamentalClassUniqueness
import IndexTheory.DeRham.CupPairingNondegenerate

/-! # The signature of the smooth singular cup-product pairing

The fundamental-class input is its local orientation characterization. The
de Rham comparison, cup compatibility, integration identity and top-degree
finiteness are proved prerequisites. These statements concern smooth singular
cohomology; comparison with ordinary continuous singular cohomology is separate.
-/

noncomputable section
open Manifold DifferentialGeometry
open IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)

include g in
/-- The middle cup-product pairing against the local orientation class is nondegenerate. -/
theorem cupPairing_nondegenerate_of_isSmoothFundamentalClass
    {μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4}
    (hμ : IsSmoothFundamentalClass o μ) : (cupPairing μ).Nondegenerate :=
  cupPairing_nondegenerate g o ((isSmoothFundamentalClass_iff_isDeRhamFundamentalClass g o μ).mp hμ)

/-- The de Rham and smooth singular signatures agree on the local orientation class. -/
theorem cupPairing_signature_eq_deRhamTwoFormPairing_of_isSmoothFundamentalClass
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsSmoothFundamentalClass o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) :=
  cupPairing_signature_eq_deRhamTwoFormPairing_of_isDeRhamFundamentalClass g o μ
    ((isSmoothFundamentalClass_iff_isDeRhamFundamentalClass g o μ).mp hμ)

/-- The smooth singular signature of a closed oriented four-manifold is one
third of the first Pontryagin integral. -/
theorem cupPairing_signature_eq_third_integral_pontryaginForm_of_isSmoothFundamentalClass
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsSmoothFundamentalClass o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass g o μ
    ((isSmoothFundamentalClass_iff_isDeRhamFundamentalClass g o μ).mp hμ)

/-- The signature formula on the constructed fundamental class requires no
separate cohomology-finiteness or comparison assumptions. -/
theorem cupPairing_deRhamTopFundamentalClass_signature
    : ((sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass g o))) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass g o))) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)) ∧
    ((sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass g o))) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass g o))) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o)) :=
  ⟨cupPairing_signature_eq_deRhamTwoFormPairing_of_isSmoothFundamentalClass g o _
      (isSmoothFundamentalClass_deRhamTopFundamentalClass g o),
    cupPairing_signature_eq_third_integral_pontryaginForm_of_isSmoothFundamentalClass g o _
      (isSmoothFundamentalClass_deRhamTopFundamentalClass g o)⟩

end IndexTheory.DeRham
