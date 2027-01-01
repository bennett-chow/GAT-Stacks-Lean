import IndexTheory.Geometry.ClosedHodgeHeatIntegralBound
import IndexTheory.Geometry.InteriorHeatPackage

/-! # Integral bounds after restricting and weighting the closed heat kernel -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom

private theorem norm_weighted_comp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H P : V →L[ℝ] V) {a b A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hP : ‖P‖ ≤ C) : ‖(a * b) • H.comp P‖ ≤ (A * B * C) * ‖H‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (A * B) * (‖H‖ * C) :=
      mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
        (norm_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))
    _ = _ := by ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev weightedTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [weightedTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

/-- Restriction to a compact domain, two continuous scalar weights and a continuous
source-fibre map preserve the uniform row and column bounds of the actual heat kernel. -/
theorem exists_interiorHeatKernel_row_column_bound (hEnorm : IsMetricNorm g)
    (K : Set M) [CompactSpace K] {ψ ϕ : M → ℝ} (hψ : Continuous ψ) (hϕ : Continuous ϕ)
    {Pr : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n} (hPr : Continuous Pr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      (∀ x : K, ∫ y : K, ‖B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ψ ϕ K t x y‖
        ∂(Measure.comap (Subtype.val : K → M) volM) ≤ C) ∧
      (∀ y : K, ∫ x : K, ‖B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ψ ϕ K t x y‖
        ∂(Measure.comap (Subtype.val : K → M) volM) ≤ C) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨A,hA,hrow,hcol⟩ := exists_closedHodgeHeatKernels_block_row_column_bound W g o hEnorm
  obtain ⟨Bψ,hBψ⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨Bϕ,hBϕ⟩ := hK.exists_bound_of_continuousOn hϕ.continuousOn
  obtain ⟨BP,hBP⟩ := hK.exists_bound_of_continuousOn hPr.continuousOn
  let C := max Bψ 0 * max Bϕ 0 * max BP 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hb (t : ℝ) (x : M) (hx : x ∈ K) (y : M) (hy : y ∈ K) :
      ‖(ψ x * ϕ y) • ((closedHodgeHeatKernels W g o).block W t x y).comp (Pr y)‖ ≤
        C * ‖(closedHodgeHeatKernels W g o).block W t x y‖ :=
    norm_weighted_comp_le _ _
      (by simpa only [Real.norm_eq_abs] using (hBψ x hx).trans (le_max_left _ _))
      (by simpa only [Real.norm_eq_abs] using (hBϕ y hy).trans (le_max_left _ _))
      ((hBP y hy).trans (le_max_left _ _))
  refine ⟨C * A,mul_nonneg hC hA,fun t ht => ⟨?_,?_⟩⟩
  · intro x
    have hi : Integrable (fun y : M => ‖(closedHodgeHeatKernels W g o).block W t x y‖) volM := by
      have hc := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
        (show Continuous (fun y : M => (t,(x : M),y)) from continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨ht.1,mem_univ _⟩ )
      exact (Continuous.norm (E := Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [B08.interiorKernel]
    rw [integral_subtype_comap (μ := volM) hK.measurableSet
      (fun y : M => ‖(ψ x * ϕ y) • ((closedHodgeHeatKernels W g o).block W t x y).comp (Pr y)‖)]
    calc
      _ ≤ ∫ y in K, C * ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.integrableOn.const_mul C)
          ((ae_restrict_mem hK.measurableSet).mono fun y hy => hb t x x.property y hy)
      _ = C * ∫ y in K, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM := integral_const_mul _ _
      _ ≤ C * ∫ y, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)) hC
      _ ≤ C * A := mul_le_mul_of_nonneg_left (hrow t ht x) hC
  · intro y
    have hi : Integrable (fun x : M => ‖(closedHodgeHeatKernels W g o).block W t x y‖) volM := by
      have hc := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
        (show Continuous (fun x : M => (t,x,(y : M))) from continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun _ => ⟨ht.1,mem_univ _⟩ )
      exact (Continuous.norm (E := Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n) hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [B08.interiorKernel]
    rw [integral_subtype_comap (μ := volM) hK.measurableSet
      (fun x : M => ‖(ψ x * ϕ y) • ((closedHodgeHeatKernels W g o).block W t x y).comp (Pr y)‖)]
    calc
      _ ≤ ∫ x in K, C * ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.integrableOn.const_mul C)
          ((ae_restrict_mem hK.measurableSet).mono fun x hx => hb t x hx y y.property)
      _ = C * ∫ x in K, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM := integral_const_mul _ _
      _ ≤ C * ∫ x, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂volM :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)) hC
      _ ≤ C * A := mul_le_mul_of_nonneg_left (hcol t ht y) hC

end IndexTheory.A4Geom
