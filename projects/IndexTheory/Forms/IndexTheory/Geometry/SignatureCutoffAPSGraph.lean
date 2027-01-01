import IndexTheory.Geometry.SignatureTupleCutoff
import IndexTheory.Geometry.CollarAPSCore

/-! # The squared-Dirac cutoff commutator in the actual APS graph core

For a cutoff vanishing near the boundary, the residual D²(ψΦ)−ψD²Φ
and its actual squared Dirac image give a graph element with the same chirality.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
variable (W : Whitney.Data Euclidean4 M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
  (hsource : ∀ z, (z, 0) ∈ c.source) (hboundary : ∀ z, c (z, 0) ∉ tsupport ψ)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
include hsource hboundary

/-- The cutoff commutator, with the heat-residual sign, belongs to the plus
squared APS graph; the second graph component is its actual D² image. -/
theorem squaredSignatureGraph_cutoff_commutator_mem_apsPlusCore
    (Φ : FormsM) (hΦ : Φ ∈ (signatureComplex4 g o).plus) :
    squaredSignatureGraph W K g o
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ Φ)) - signatureTupleCutoff ψ hψ
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ))) ∈
      apsPlusCore W K g o h oY c χ hχ := by
  rw [map_sub]
  apply Submodule.sub_mem
  · apply squaredSignatureGraph_mem_apsPlusCore_of_support W K g o h oY c χ hχ _
      ((signatureComplex4 g o).dirac_mem_plus ((signatureComplex4 g o).dirac_mem_minus
        (signatureTupleCutoff_mem_plus g o ψ hψ Φ hΦ)))
      (isClosed_tsupport ψ) _ hsource hboundary
    exact ((signatureTupleCutoff_vanishes ψ hψ Φ).dirac g o
      (isClosed_tsupport ψ).isOpen_compl).dirac g o (isClosed_tsupport ψ).isOpen_compl
  · exact squaredSignatureGraph_mem_apsPlusCore_of_support W K g o h oY c χ hχ _
      (signatureTupleCutoff_mem_plus g o ψ hψ _
        ((signatureComplex4 g o).dirac_mem_plus ((signatureComplex4 g o).dirac_mem_minus hΦ)))
      (isClosed_tsupport ψ) (signatureTupleCutoff_vanishes ψ hψ _) hsource hboundary

/-- The cutoff commutator, with the heat-residual sign, belongs to the minus
squared APS graph; the second graph component is its actual D² image. -/
theorem squaredSignatureGraph_cutoff_commutator_mem_apsMinusCore
    (Φ : FormsM) (hΦ : Φ ∈ (signatureComplex4 g o).minus) :
    squaredSignatureGraph W K g o
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ Φ)) - signatureTupleCutoff ψ hψ
          ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ))) ∈
      apsMinusCore W K g o h oY c χ hχ := by
  rw [map_sub]
  apply Submodule.sub_mem
  · apply squaredSignatureGraph_mem_apsMinusCore_of_support W K g o h oY c χ hχ _
      ((signatureComplex4 g o).dirac_mem_minus ((signatureComplex4 g o).dirac_mem_plus
        (signatureTupleCutoff_mem_minus g o ψ hψ Φ hΦ)))
      (isClosed_tsupport ψ) _ hsource hboundary
    exact ((signatureTupleCutoff_vanishes ψ hψ Φ).dirac g o
      (isClosed_tsupport ψ).isOpen_compl).dirac g o (isClosed_tsupport ψ).isOpen_compl
  · exact squaredSignatureGraph_mem_apsMinusCore_of_support W K g o h oY c χ hχ _
      (signatureTupleCutoff_mem_minus g o ψ hψ _
        ((signatureComplex4 g o).dirac_mem_minus ((signatureComplex4 g o).dirac_mem_plus hΦ)))
      (isClosed_tsupport ψ) (signatureTupleCutoff_vanishes ψ hψ _) hsource hboundary

end IndexTheory.Collar
