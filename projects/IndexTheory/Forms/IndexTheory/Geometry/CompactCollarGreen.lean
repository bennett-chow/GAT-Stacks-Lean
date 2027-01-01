import IndexTheory.Geometry.CompactDomainDiracGreen
import IndexTheory.Geometry.CollarBoundaryPullback
import IndexTheory.Geometry.ProductNeckDomain
import IndexTheory.Integration.TopFormChangeVariables

/-! # Green's identity in an isometric product collar on a compact domain -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory
open Collar
variable {M Y : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {K : Set M} (hK : IsCompact K)
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hK

/-- The actual compact-domain Green identity expressed on its oriented isometric collar.
The boundary diffeomorphism is constructed from the neck and its prescribed interior side. -/
theorem setIntegral_dirac_green_collar
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (α β : FormsM) :
    ∫ x in K, (tupleInnerAt g x ((signatureComplex4 g o).dirac α) β -
        tupleInnerAt g x α ((signatureComplex4 g o).dirac β))
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      integralTopForm h oY (slice 0 (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
        (collarPullT c χ hχ α) (collarPullT c χ hχ β))) := by
  obtain ⟨C, -⟩ := exists_smoothBoundaryAtlas_productNeckDomain c hε hsrc hK.isClosed hside hfr
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, h0⟩
  have hv (y : Y) : (y, (0 : ℝ)) ∈ V := hχV (subset_tsupport χ (by change χ (y, 0) ≠ 0; rw [hχ1]; exact one_ne_zero))
  obtain ⟨F, hF, hFo, -⟩ := exists_boundaryDiffeomorph_productNeckDomain
    c hε hsrc hK.isClosed hside hfr C g o h oY
    (fun y => hc.orient (y, 0) (hs y) (hv y))
    (fun y => hc.iso (y, 0) (hv y))
  rw [setIntegral_dirac_green_domain C hK g o]
  rw [← integralTopForm_pullback h (inducedMetric (C.inducedMetric g)) F oY
    (boundaryOrientation (C.inducedMetric g) (C.orientation o)) hFo]
  rw [← DifferentialForm.pullback_comp]
  have he : ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ 4) K) ∘ F =
      fun y => c (y, 0) := funext hF
  simpa only [he] using congrArg (integralTopForm h oY)
    (pullback_diracBoundaryForm_eq_slice c 0 hs h oY g o χ hχ hχ1 hc hχV α β)

end IndexTheory
