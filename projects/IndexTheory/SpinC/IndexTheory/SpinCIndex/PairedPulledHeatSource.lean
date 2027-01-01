import IndexTheory.SpinCIndex.ComplexScalarHeatSource
import IndexTheory.SpinCIndex.PairedPulledTarget
import IndexTheory.SpinCIndex.PairedHeatSource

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
/-- The SAME actual first sources have the moving-direction quadratic trace.
Only a germ of paired pulled-field trace cancellation is required. The original
K and both actual heat recursions are retained, with the SAME chart and density.
The C1 column witnesses hp and hm are the witnesses used to package the actual
pulled fields; joint inverse-frame smoothness supplies such witnesses. -/
theorem trace_complexHeatCoefficientSourceInChartModel_zero_pulled_pair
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
    (hp : ∀ z ∈ Φ.source, ∀ ξ : Fp, ContMDiffAt I (I.prod 𝓘(ℝ, Fp)) 1
      (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace Fp Vp)) (Φ z))
    (hm : ∀ z ∈ Φ.source, ∀ ξ : Fm, ContMDiffAt I (I.prod 𝓘(ℝ, Fm)) 1
      (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace Fm Vm)) (Φ z))
    {z : E} (hz : z ∈ Φ.source)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner (Φ z) (e i (Φ z)) (e j (Φ z)) = if i = j then 1 else 0)
    (heDiff : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (e i)) (Φ z))
    (htrace : ∀ᶠ w in 𝓝 z, ∀ v,
      τ (complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp w v,
        complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm w v) = 0)
    (hKtrace : τ ((qp (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ z)),
      (qm (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ z))) = 0) :
    τ
      (complexHeatCoefficientSourceInChartModel g covp hcp Kp hKp
        Φ hstar hJ hJpos (fun y => (qp y).toContinuousLinearEquiv) hqp hqip
        hcomplexp 0 (Φ z),
       complexHeatCoefficientSourceInChartModel g covm hcm Km hKm
        Φ hstar hJ hJpos (fun y => (qm y).toContinuousLinearEquiv) hqm hqim
        hcomplexm 0 (Φ z)) =
      (Real.sqrt (J z))⁻¹ * ∑ i,
        τ
          (complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp z
              (pulledTangentDirection Φ (e i) z) *
            complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp z
              (pulledTangentDirection Φ (e i) z),
           complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm z
              (pulledTangentDirection Φ (e i) z) *
            complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm z
              (pulledTangentDirection Φ (e i) z)) := by
  have ht := eventually_trace_chartColumn_pair_eq_zero_of_pulled covp hcomplexp covm hcomplexm
    Φ qp hp hqip qm hm hqim τ hz htrace
  have hs := trace_complexHeatCoefficientSourceInChartModel_zero_pair
    covp hcomplexp covm hcomplexm τ hτone g hcp hcm Kp hKp Km hKm
    Φ hstar hJ hJpos qp hqp hqip qm hqm hqim (Φ.map_source hz) e he heDiff ht hKtrace
  have hleft : Φ.symm (Φ z) = z := Φ.left_inv hz
  rw [hleft] at hs
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [complexPulledColumnConnectionFormOn_pulledTangentDirection covp hcomplexp qp Φ hp hqip (e i) hz,
    complexPulledColumnConnectionFormOn_pulledTangentDirection covm hcomplexm qm Φ hm hqim (e i) hz]

end IndexTheory.SpinCIndex
