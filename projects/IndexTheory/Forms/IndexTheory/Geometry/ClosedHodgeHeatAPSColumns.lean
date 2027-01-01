import IndexTheory.Geometry.ClosedHodgeHeatColumns
import IndexTheory.Geometry.SignatureTupleCutoff
import IndexTheory.Geometry.CollarAPSCore

/-! # Interior-supported closed heat columns in the actual APS graph cores -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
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

/-- An interior-supported positive closed heat column belongs to the genuine
squared APS graph, with its actual squared Dirac operator as second component. -/
theorem squaredSignatureGraph_closedHodgeHeatColumn_mem_apsPlusCore
    (t : ℝ) (ht : 0 < t) (y : M) (Φ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).plus) :
    squaredSignatureGraph W K g o (signatureTupleCutoff ψ hψ
      (closedHodgeHeatColumn g o t ht y Φ)) ∈ Collar.apsPlusCore W K g o h oY c χ hχ := by
  apply Collar.squaredSignatureGraph_mem_apsPlusCore_of_support W K g o h oY c χ hχ
    _ (signatureTupleCutoff_mem_plus g o ψ hψ _ ?_) (isClosed_tsupport ψ)
    (signatureTupleCutoff_vanishes ψ hψ _) hsource hboundary
  rw [StarComplex4.Data.mem_plus] at hΦ ⊢
  rw [← closedHodgeHeatColumn_tau, hΦ]

/-- The adjoint version retains the negative cutoff, including its zero mode. -/
theorem squaredSignatureGraph_closedHodgeHeatColumn_mem_apsMinusCore
    (t : ℝ) (ht : 0 < t) (y : M) (Φ : FormsM)
    (hΦ : Φ ∈ (signatureComplex4 g o).minus) :
    squaredSignatureGraph W K g o (signatureTupleCutoff ψ hψ
      (closedHodgeHeatColumn g o t ht y Φ)) ∈ Collar.apsMinusCore W K g o h oY c χ hχ := by
  apply Collar.squaredSignatureGraph_mem_apsMinusCore_of_support W K g o h oY c χ hχ
    _ (signatureTupleCutoff_mem_minus g o ψ hψ _ ?_) (isClosed_tsupport ψ)
    (signatureTupleCutoff_vanishes ψ hψ _) hsource hboundary
  rw [StarComplex4.Data.mem_minus] at hΦ ⊢
  rw [← closedHodgeHeatColumn_tau, hΦ, map_neg]

end IndexTheory.A4Geom
