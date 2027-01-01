import IndexTheory.Geometry.ClosedHodgeHeatInitial
import IndexTheory.Geometry.SignatureTupleCutoff
import IndexTheory.Geometry.InteriorHeatPackage
import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.WhitneyKernelPairing

/-! # Source-weighted initial values of the interior heat piece -/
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

omit [T2Space M] [CompactSpace M] in
private theorem tuple_pair_cutoff (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (A B : FormsM) (x : M) :
    tupleInnerAt g x (signatureTupleCutoff ψ hψ A) B = ψ x * tupleInnerAt g x A B := by
  simp only [tupleInnerAt, signatureTupleCutoff, Weyl.formCutoff_apply,
    metricExteriorInnerAt_smul_left]
  ring

/-- A smooth output cutoff supported in the integration domain gives the correct
source-weighted initial value whenever it equals one on the source weight. -/
theorem tendsto_setIntegral_weighted_closedHodgeHeatKernel (K : Set M)
    {ψ ϕ : M → ℝ} (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψK : tsupport ψ ⊆ K) (hψϕ : ∀ y, ϕ y ≠ 0 → ψ y = 1)
    (A B : FormsM) (y : M) :
    Tendsto (fun t => ∫ x in K, fibrePair4 W g A x
      ((ψ x * ϕ y) • ((closedHodgeHeatKernels W g o).block W t x y (formVec4 W B y))) ∂μ)
      (𝓝[>] 0) (𝓝 (ϕ y * fibrePair4 W g A y (formVec4 W B y))) := by
  have H := (tendsto_integral_tupleInnerAt_closedHodgeHeatColumn g o
    (signatureTupleCutoff ψ hψ A) B y).const_mul (ϕ y)
  have he : ϕ y * tupleInnerAt g y B (signatureTupleCutoff ψ hψ A) =
      ϕ y * fibrePair4 W g A y (formVec4 W B y) := by
    rw [tuple_pair_symm, tuple_pair_cutoff, fibrePair4_formVec4,
      tuple_pair_symm g A B]
    by_cases hz : ϕ y = 0
    · simp only [hz, zero_mul]
    · rw [hψϕ y hz, one_mul]
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht, ← integral_const_mul]
  symm
  calc
    _ = ∫ x in K, ϕ y * tupleInnerAt g x (signatureTupleCutoff ψ hψ A)
        (closedHodgeHeatColumn g o t ht y B) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← formVec4_closedHodgeHeatColumn g o t ht y W B x, map_smul, smul_eq_mul,
        fibrePair4_formVec4, tuple_pair_cutoff, tuple_pair_symm g A]
      ring
    _ = ∫ x, ϕ y * tupleInnerAt g x (signatureTupleCutoff ψ hψ A)
        (closedHodgeHeatColumn g o t ht y B) ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψK h))
      rw [tuple_pair_cutoff, hz, zero_mul, mul_zero]

section APS
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]

/-- The actual positive APS core sees the interior heat piece's prescribed source weight. -/
theorem tendsto_colPair_interiorHeatKernel_plus
    {ψ ϕ : M → ℝ} (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψK : tsupport ψ ⊆ K) (hψϕ : ∀ y, ϕ y ≠ 0 → ψ y = 1)
    {p : (K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)}
    (hp : p ∈ apsPlusCore W K g o h oY c χ hχ) (y : K) (b : Whitney.FormFibre4 W.n) :
    Tendsto (fun t => Volterra.colPair (Measure.comap (Subtype.val : K → M) μ)
      (fun x : K => augPair W g x)
      (B08.interiorKernel W (closedHodgeHeatKernels W g o) (projPlusW W g o) ψ ϕ K)
      p.1 t y b) (𝓝[>] 0) (𝓝 (ϕ y * augPair W g y b (p.1 y))) := by
  obtain ⟨A, ⟨hA, hAPS⟩, rfl⟩ := hp
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projPlusW W g o b
  have H := tendsto_setIntegral_weighted_closedHodgeHeatKernel W g o K hψ hψK hψϕ A B y
  simp_rw [hBy y] at H
  rw [fibrePair4_projPlusW W g o hA] at H
  let Q := fun t (x z : M) => (ψ x * ϕ z) •
    ((closedHodgeHeatKernels W g o).block W t x z).comp (projPlusW W g o z)
  change Tendsto (fun t => Volterra.colPair _ _ (fun t (x z : K) => Q t x z)
    (W.formRestriction4 K A) t y b) (𝓝[>] 0)
    (𝓝 (ϕ y * augPair W g y b (formVec4 W A y)))
  simp_rw [colPair_formRestriction4, augPair_formVec4]
  exact H

/-- The actual negative APS core sees the same interior source weight, with its
own complementary chirality projection. -/
theorem tendsto_colPair_interiorHeatKernel_minus
    {ψ ϕ : M → ℝ} (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψK : tsupport ψ ⊆ K) (hψϕ : ∀ y, ϕ y ≠ 0 → ψ y = 1)
    {p : (K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)}
    (hp : p ∈ apsMinusCore W K g o h oY c χ hχ) (y : K) (b : Whitney.FormFibre4 W.n) :
    Tendsto (fun t => Volterra.colPair (Measure.comap (Subtype.val : K → M) μ)
      (fun x : K => augPair W g x)
      (B08.interiorKernel W (closedHodgeHeatKernels W g o) (projMinusW W g o) ψ ϕ K)
      p.1 t y b) (𝓝[>] 0) (𝓝 (ϕ y * augPair W g y b (p.1 y))) := by
  obtain ⟨A, ⟨hA, hAPS⟩, rfl⟩ := hp
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projMinusW W g o b
  have H := tendsto_setIntegral_weighted_closedHodgeHeatKernel W g o K hψ hψK hψϕ A B y
  simp_rw [hBy y] at H
  rw [fibrePair4_projMinusW W g o hA] at H
  let Q := fun t (x z : M) => (ψ x * ϕ z) •
    ((closedHodgeHeatKernels W g o).block W t x z).comp (projMinusW W g o z)
  change Tendsto (fun t => Volterra.colPair _ _ (fun t (x z : K) => Q t x z)
    (W.formRestriction4 K A) t y b) (𝓝[>] 0)
    (𝓝 (ϕ y * augPair W g y b (formVec4 W A y)))
  simp_rw [colPair_formRestriction4, augPair_formVec4]
  exact H

end APS
end IndexTheory.A4Geom
