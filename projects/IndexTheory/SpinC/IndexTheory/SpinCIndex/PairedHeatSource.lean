import IndexTheory.SpinCIndex.ComplexScalarHeatSource
import IndexTheory.SpinCIndex.ScalarColumnProduct

/-! The actual first sources of two complex bundle heat recursions, with one
chart, density and tangent frame. The trace formula is derived from the actual
geometric Laplacians; only the field and potential trace identities are inputs. -/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {Fp : Type*} [NormedAddCommGroup Fp] [InnerProductSpace ℂ Fp] [FiniteDimensional ℂ Fp]
  {Vp : M → Type*} [TopologicalSpace (TotalSpace Fp Vp)]
  [∀ x, NormedAddCommGroup (Vp x)] [∀ x, InnerProductSpace ℂ (Vp x)]
  [FiberBundle Fp Vp] [VectorBundle ℝ Fp Vp] [VectorBundle ℂ Fp Vp]
  [ContMDiffVectorBundle ∞ Fp Vp I]
private local instance : InnerProductSpace ℝ Fp := InnerProductSpace.rclikeToReal ℂ Fp
private local instance : ∀ x, InnerProductSpace ℝ (Vp x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (Vp x)
private local instance : FiniteDimensional ℝ Fp := FiniteDimensional.trans ℝ ℂ Fp
variable [IsContMDiffRiemannianBundle I 1 Fp Vp]
variable {Fm : Type*} [NormedAddCommGroup Fm] [InnerProductSpace ℂ Fm] [FiniteDimensional ℂ Fm]
  {Vm : M → Type*} [TopologicalSpace (TotalSpace Fm Vm)]
  [∀ x, NormedAddCommGroup (Vm x)] [∀ x, InnerProductSpace ℂ (Vm x)]
  [FiberBundle Fm Vm] [VectorBundle ℝ Fm Vm] [VectorBundle ℂ Fm Vm]
  [ContMDiffVectorBundle ∞ Fm Vm I]
private local instance : InnerProductSpace ℝ Fm := InnerProductSpace.rclikeToReal ℂ Fm
private local instance : ∀ x, InnerProductSpace ℝ (Vm x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (Vm x)
private local instance : FiniteDimensional ℝ Fm := FiniteDimensional.trans ℝ ℂ Fm
variable [IsContMDiffRiemannianBundle I 1 Fm Vm]
variable (covp : CovariantDerivative I Fp Vp)
  (hcomplexp : ∀ (c : ℂ) (σ : ∀ y, Vp y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fp))
      (fun z => (⟨z, σ z⟩ : TotalSpace Fp Vp)) y → covp (c • σ) y = c • covp σ y)
variable (covm : CovariantDerivative I Fm Vm)
  (hcomplexm : ∀ (c : ℂ) (σ : ∀ y, Vm y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fm))
      (fun z => (⟨z, σ z⟩ : TotalSpace Fm Vm)) y → covm (c • σ) y = c • covm σ y)
variable (τ : ((Fp →L[ℂ] Fp) × (Fm →L[ℂ] Fm)) →L[ℝ] ℝ)
  (hτone : τ (1 : (Fp →L[ℂ] Fp) × (Fm →L[ℂ] Fm)) = 0)

include hτone in
/-- The paired ORIGINAL first sources have the quadratic connection trace.
Neighborhood field-trace vanishing and the SAME potential conjugates are retained. -/
theorem trace_complexHeatCoefficientSourceInChartModel_zero_pair
    (g : SmoothRiemannianMetric I M)
    (hcp : CovariantDerivative.ContMDiffCovariantDerivative covp ∞)
    (hcm : CovariantDerivative.ContMDiffCovariantDerivative covm ∞)
    (Kp : ∀ y, Vp y →L[ℂ] Vp y)
    (hKp : ContMDiff I (I.prod 𝓘(ℝ, Fp →L[ℝ] Fp)) ∞
      (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (Fp →L[ℝ] Fp)
        (fun y => Vp y →L[ℝ] Vp y))))
    (Km : ∀ y, Vm y →L[ℂ] Vm y)
    (hKm : ContMDiff I (I.prod 𝓘(ℝ, Fm →L[ℝ] Fm)) ∞
      (fun y => (⟨y, (Km y).restrictScalars ℝ⟩ : TotalSpace (Fm →L[ℝ] Fm)
        (fun y => Vm y →L[ℝ] Vm y))))
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hstar : StarConvex ℝ 0 Φ.source)
    {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
    (hJpos : ∀ v ∈ Φ.source, 0 < J v)
    (qp : ∀ y, Vp y ≃ₗᵢ[ℂ] Fp)
    (hqp : ContMDiffOn (I.prod 𝓘(ℝ, Fp)) (I.prod 𝓘(ℝ, Fp)) ∞
      (fun z : TotalSpace Fp Vp => (z.proj, qp z.proj z.snd))
      (TotalSpace.proj ⁻¹' Φ.target))
    (hqip : ContMDiffOn (I.prod 𝓘(ℝ, Fp)) (I.prod 𝓘(ℝ, Fp)) ∞
      (fun z : M × Fp => (⟨z.1, (qp z.1).symm z.2⟩ : TotalSpace Fp Vp))
      (Φ.target ×ˢ univ))
    (qm : ∀ y, Vm y ≃ₗᵢ[ℂ] Fm)
    (hqm : ContMDiffOn (I.prod 𝓘(ℝ, Fm)) (I.prod 𝓘(ℝ, Fm)) ∞
      (fun z : TotalSpace Fm Vm => (z.proj, qm z.proj z.snd))
      (TotalSpace.proj ⁻¹' Φ.target))
    (hqim : ContMDiffOn (I.prod 𝓘(ℝ, Fm)) (I.prod 𝓘(ℝ, Fm)) ∞
      (fun z : M × Fm => (⟨z.1, (qm z.1).symm z.2⟩ : TotalSpace Fm Vm))
      (Φ.target ×ˢ univ))
    {x : M} (hx : x ∈ Φ.target)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (e i)) x)
    (htrace : ∀ᶠ y in 𝓝 x, ∀ X : TangentSpace I y,
      τ (complexChartColumnConnectionForm covp Φ qp hqip hcomplexp y X,
        complexChartColumnConnectionForm covm Φ qm hqim hcomplexm y X) = 0)
    (hKtrace : τ ((qp x).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp x),
      (qm x).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km x)) = 0) :
    τ
      (complexHeatCoefficientSourceInChartModel g covp hcp Kp hKp
        Φ hstar hJ hJpos (fun y => (qp y).toContinuousLinearEquiv) hqp hqip
        hcomplexp 0 x,
       complexHeatCoefficientSourceInChartModel g covm hcm Km hKm
        Φ hstar hJ hJpos (fun y => (qm y).toContinuousLinearEquiv) hqm hqim
        hcomplexm 0 x) =
      (Real.sqrt (J (Φ.symm x)))⁻¹ * ∑ i,
        τ
          (complexChartColumnConnectionForm covp Φ qp hqip hcomplexp x (e i x) *
            complexChartColumnConnectionForm covp Φ qp hqip hcomplexp x (e i x),
           complexChartColumnConnectionForm covm Φ qm hqim hcomplexm x (e i x) *
            complexChartColumnConnectionForm covm Φ qm hqim hcomplexm x (e i x)) := by
  let ρ := fun y => (Real.sqrt (J (Φ.symm y)))⁻¹
  let Cp := complexChartColumnConnectionForm covp Φ qp hqip hcomplexp
  let Cm := complexChartColumnConnectionForm covm Φ qm hqim hcomplexm
  have hp (i) : MDifferentiableAt I 𝓘(ℝ, Fp →L[ℂ] Fp)
      (fun y => Cp y (e i y)) x :=
    (contMDiffAt_complexChartColumnConnectionForm_vectorField covp hcp Φ qp hqip hcomplexp hx (e i) (heDiff i)).mdifferentiableAt (by norm_num)
  have hm (i) : MDifferentiableAt I 𝓘(ℝ, Fm →L[ℂ] Fm)
      (fun y => Cm y (e i y)) x :=
    (contMDiffAt_complexChartColumnConnectionForm_vectorField covm hcm Φ qm hqim hcomplexm hx (e i) (heDiff i)).mdifferentiableAt (by norm_num)
  have hsp := complexHeatCoefficientSourceInChartModel_zero_scalar g covp hcp Kp hKp Φ hstar hJ hJpos
    qp hqp hqip hcomplexp hx e he heDiff
  have hsm := complexHeatCoefficientSourceInChartModel_zero_scalar g covm hcm Km hKm Φ hstar hJ hJpos
    qm hqm hqim hcomplexm hx e he heDiff
  rw [hsp, hsm]
  apply trace_scalarColumnExpression_prod_sub_potential I τ ρ e
    (fun i y => Cp y (e i y)) (fun i y => Cm y (e i y)) x
    (fun i => LeviCivita g (e i) x (e i x))
    (fun i => Cp x (LeviCivita g (e i) x (e i x)))
    (fun i => Cm x (LeviCivita g (e i) x (e i x)))
    ((qp x).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp x))
    ((qm x).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km x)) hp hm
    hτone _ _ hKtrace
  · intro i
    exact htrace.mono (fun y hy => hy (e i y))
  · intro i
    exact htrace.self_of_nhds (LeviCivita g (e i) x (e i x))

end IndexTheory.SpinCIndex
