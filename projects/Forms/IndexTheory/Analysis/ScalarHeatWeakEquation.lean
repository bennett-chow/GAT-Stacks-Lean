import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import IndexTheory.Geometry.ZeroFormLaplacianBridge

/-! # Weak evolution and initial values of the actual scalar heat kernel -/
noncomputable section
open Set Filter MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pairing the scalar heat kernel with a smooth function evolves by the scalar Laplacian
of that same test function. -/
theorem hasDerivAt_integral_scalarHeatKernel_mul
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, heatKernel g s x y * f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ x, heatKernel g t x y * laplacian (LeviCivita g) g f x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) t := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hk := contMDiffOn_heatKernel_left g y
  have hl : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => laplacian (LeviCivita g) g
        (fun x => heatKernel g q.1 x y) q.2) (Ioi 0 ×ˢ univ) :=
    contMDiffOn_laplacian_leviCivita_prod_of_isOpen
      (P := ℝ) (IP := 𝓘(ℝ)) (f := fun s x => heatKernel g s x y) g
      (isOpen_Ioi.prod isOpen_univ) hk
  have htest : Continuous (fun q : ℝ × M => f q.2) := hf.continuous.comp continuous_snd
  have hd := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    (μ := μ) (S := Ioi (0 : ℝ)) (K := (univ : Set M))
    (f := fun s x => heatKernel g s x y * f x)
    (f' := fun s x => laplacian (LeviCivita g) g (fun z => heatKernel g s z y) x * f x)
    isOpen_Ioi isCompact_univ (fun _ x _ hx => (hx (mem_univ x)).elim)
    (hk.continuousOn.mul htest.continuousOn) (hl.continuousOn.mul htest.continuousOn)
    (fun s hs x => (heatKernel_hasDerivAt g hs x y).mul_const (f x)) ht
  have hkt := heatKernel_left_contMDiff g ht y
  have hi₁ : Integrable (fun x => heatKernel g t x y * ΔG g ⟨f,hf⟩ x) μ :=
    (hkt.continuous.mul (Δ_g_contMDiff g ⟨f,hf⟩).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x => f x * ΔG g ⟨fun z => heatKernel g t z y,hkt⟩ x) μ :=
    (hf.continuous.mul (Δ_g_contMDiff g ⟨_,hkt⟩).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg := green_second_integral_smul_laplacian_sub_eq_zero g hkt hf
  rw [integral_sub hi₁ hi₂, sub_eq_zero] at hg
  apply hd.congr_deriv
  simp only [laplacian_levi_eq g hf, laplacian_levi_eq g hkt]
  calc
    (∫ x, ΔG g ⟨fun z => heatKernel g t z y,hkt⟩ x * f x ∂μ) =
        ∫ x, f x * ΔG g ⟨fun z => heatKernel g t z y,hkt⟩ x ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => mul_comm _ _)
    _ = _ := hg.symm

end IndexTheory.Analysis
end

noncomputable section
open Set Filter MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem scalarHeat_pairing_eq (g : SmoothRiemannianMetric 𝓘(ℝ,E) M)
    (o : ManifoldOrientation 𝓘(ℝ,E) M 4) (α : DifferentialForm 𝓘(ℝ,E) M 0)
    (y : M) (b : TangentSpace 𝓘(ℝ,E) y [⋀^Fin 0]→L[ℝ] ℝ) (t : ℝ) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    (∫ x, metricExteriorInnerAt g x (α x) (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (heatKernel g t x y * b ![]))
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g) =
    (∫ x, heatKernel g t x y * DifferentialForm.toFunction α x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g) * b ![]  := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num)]
  change α x ![] * (heatKernel g t x y * b ![]) =
    (heatKernel g t x y * α x 0) * b ![]
  have he : α x ![] = α x 0 := congrArg (α x) (Subsingleton.elim _ _)
  rw [he]
  ring

/-- The genuine scalar heat kernel, regarded as the zero-form kernel, has the evaluation
initial value in the canonical exterior pairing. -/
theorem tendsto_integral_metricExteriorInnerAt_scalarHeatKernel
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (o : ManifoldOrientation 𝓘(ℝ,E) M 4)
    (α : DifferentialForm 𝓘(ℝ,E) M 0) (y : M) (b : TangentSpace 𝓘(ℝ,E) y [⋀^Fin 0]→L[ℝ] ℝ) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    Tendsto (fun t => ∫ x, metricExteriorInnerAt g x (α x) (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (heatKernel g t x y * b ![]))
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y b (α y))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have h := (tendsto_integral_heatKernel_mul_of_continuous g
    (DifferentialForm.contMDiff_toFunction α).continuous y).mul_const (b ![])
  simp_rw [heatKernel_symm g _ y] at h
  have he : DifferentialForm.toFunction α y * b ![] = metricExteriorInnerAt g y b (α y) := by
    rw [metricExteriorInnerAt_zeroForm g o (by norm_num)]
    change α y 0 * b ![] = b ![] * α y ![]
    rw [show α y ![] = α y 0 from congrArg (α y) (Subsingleton.elim _ _),mul_comm]
  rw [he] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun t => (scalarHeat_pairing_eq g o α y b t).symm)

/-- The true scalar heat kernel satisfies the weak heat equation for the actual zero-form
Hodge Laplacian, with its nonnegative sign convention. -/
theorem hasDerivAt_integral_metricExteriorInnerAt_scalarHeatKernel
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (o : ManifoldOrientation 𝓘(ℝ,E) M 4)
    (α : DifferentialForm 𝓘(ℝ,E) M 0) (y : M) (b : TangentSpace 𝓘(ℝ,E) y [⋀^Fin 0]→L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    HasDerivAt (fun s => ∫ x, metricExteriorInnerAt g x (α x) (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (heatKernel g s x y * b ![]))
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g)
      (-(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianZeroForm g o α) x)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (heatKernel g t x y * b ![]))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g)) t := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have ha := DifferentialForm.contMDiff_toFunction α
  have hd := (hasDerivAt_integral_scalarHeatKernel_mul g ha y ht).mul_const (b ![])
  have hΔ : DifferentialForm.toFunction (metricHodgeLaplacianZeroForm g o α) =
      fun x => -laplacian (LeviCivita g) g (DifferentialForm.toFunction α) x := by
    have h := metricHodgeLaplacianZeroForm_eq_ofFunction_neg_laplacian g o
      (DifferentialForm.toFunction α) ha
    rwa [DifferentialForm.ofFunction_toFunction] at h
  have he : (∫ x, heatKernel g t x y *
      laplacian (LeviCivita g) g (DifferentialForm.toFunction α) x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g) * b ![] =
      -(∫ x, metricExteriorInnerAt g x ((metricHodgeLaplacianZeroForm g o α) x)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (heatKernel g t x y * b ![]))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := M) g) := by
    rw [scalarHeat_pairing_eq g o, hΔ]
    simp only [mul_neg,integral_neg,neg_mul,neg_neg]
  rw [he] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => scalarHeat_pairing_eq g o α y b s))

end IndexTheory.Analysis
end
