import IndexTheory.Geometry.ClosedHodgeHeatCutoffKernels
import IndexTheory.Geometry.SignatureSquareCompactGreen
import IndexTheory.Geometry.WhitneyKernelPairing
import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.InteriorHeatPackage

/-! # Green identities for the actual projected interior heat kernels -/
noncomputable section
open Set Filter MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] [CompactSpace M] in
private theorem tuple_pair_symm (A B : FormsM) (x : M) :
    tupleInnerAt g x A B = tupleInnerAt g x B A := by
  unfold tupleInnerAt
  rw [metricExteriorInnerAt_symm g x (A.1 x),
    metricExteriorInnerAt_symm g x (A.2.1 x),
    metricExteriorInnerAt_symm g x (A.2.2.1 x),
    metricExteriorInnerAt_symm g x (A.2.2.2.1 x),
    metricExteriorInnerAt_symm g x (A.2.2.2.2 x)]

private theorem weighted_green (K : Set M) {ψ ϕ : M → ℝ}
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (hψK : tsupport ψ ⊆ K)
    (A B : FormsM) {t : ℝ} (ht : 0 < t) (y : M) :
    (∫ x in K, fibrePair4 W g A x (ϕ y •
      closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x y (formVec4 W B y)) ∂μ) =
      ∫ x in K, fibrePair4 W g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac A)) x
        ((ψ x * ϕ y) • (closedHodgeHeatKernels W g o).block W t x y (formVec4 W B y)) ∂μ := by
  let Γ := signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y B)
  have H := setIntegral_dirac_sq_symmetric_of_compactSupport g o A Γ
    (isClosed_tsupport ψ).isCompact hψK (signatureTupleCutoff_vanishes ψ hψ _)
  simp_rw [tuple_pair_symm g ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac A)) Γ,
    tuple_pair_symm g A ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Γ))] at H
  calc
    _ = ϕ y * ∫ x in K, tupleInnerAt g x
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Γ)) A ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [map_smul, smul_eq_mul, closedHodgeHeatCutoffLaplacianKernel_apply_form W g o ψ hψ ht,
        fibrePair4_formVec4]
    _ = ϕ y * ∫ x in K, tupleInnerAt g x Γ
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac A)) ∂μ := by rw [H]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← fibrePair4_formVec4 W g Γ, formVec4_signatureTupleCutoff,
        formVec4_closedHodgeHeatColumn g o t ht y W B x,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring

section APS
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]

/-- Green symmetry identifies the actual interior Laplacian pairing with the
second component of the plus APS graph test. The same formula with the two
cutoffs exchanged supplies the transposed interior piece. -/
theorem colPair_interiorHeatCutoffLaplacian_plus
    {ψ ϕ : M → ℝ} (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψK : tsupport ψ ⊆ K)
    {p : (K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)}
    (hp : p ∈ apsPlusCore W K g o h oY c χ hχ) {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    Volterra.colPair (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (fun t (x z : K) => ϕ z • (closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x z).comp
        (projPlusW W g o z)) p.1 t y b =
    Volterra.colPair (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (B08.interiorKernel W (closedHodgeHeatKernels W g o) (projPlusW W g o) ψ ϕ K) p.2 t y b := by
  obtain ⟨A, hA, rfl⟩ := hp
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projPlusW W g o b
  let QL := fun t (x z : M) => ϕ z •
    (closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x z).comp (projPlusW W g o z)
  let Q := fun t (x z : M) => (ψ x * ϕ z) •
    ((closedHodgeHeatKernels W g o).block W t x z).comp (projPlusW W g o z)
  change Volterra.colPair _ _ (fun t (x z : K) => QL t x z)
      (W.formRestriction4 K A) t y b =
    Volterra.colPair _ _ (fun t (x z : K) => Q t x z)
      (W.formRestriction4 K ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac A))) t y b
  simp_rw [colPair_formRestriction4]
  have H := weighted_green W g o K (ϕ := ϕ) hψ hψK A B ht y
  simp_rw [hBy y] at H
  exact H

/-- Green symmetry identifies the actual interior Laplacian pairing with the
second component of the minus APS graph test. The same formula with the two
cutoffs exchanged supplies the transposed interior piece. -/
theorem colPair_interiorHeatCutoffLaplacian_minus
    {ψ ϕ : M → ℝ} (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψK : tsupport ψ ⊆ K)
    {p : (K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)}
    (hp : p ∈ apsMinusCore W K g o h oY c χ hχ) {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    Volterra.colPair (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (fun t (x z : K) => ϕ z • (closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x z).comp
        (projMinusW W g o z)) p.1 t y b =
    Volterra.colPair (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (B08.interiorKernel W (closedHodgeHeatKernels W g o) (projMinusW W g o) ψ ϕ K) p.2 t y b := by
  obtain ⟨A, hA, rfl⟩ := hp
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projMinusW W g o b
  let QL := fun t (x z : M) => ϕ z •
    (closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x z).comp (projMinusW W g o z)
  let Q := fun t (x z : M) => (ψ x * ϕ z) •
    ((closedHodgeHeatKernels W g o).block W t x z).comp (projMinusW W g o z)
  change Volterra.colPair _ _ (fun t (x z : K) => QL t x z)
      (W.formRestriction4 K A) t y b =
    Volterra.colPair _ _ (fun t (x z : K) => Q t x z)
      (W.formRestriction4 K ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac A))) t y b
  simp_rw [colPair_formRestriction4]
  have H := weighted_green W g o K (ϕ := ϕ) hψ hψK A B ht y
  simp_rw [hBy y] at H
  exact H

end APS
end IndexTheory.A4Geom
