import IndexTheory.SpinCIndex.ComplexHeatCenter
import IndexTheory.SpinCIndex.PairedRadialTransport
import IndexTheory.SpinCIndex.PairedPulledTarget
import IndexTheory.SpinCIndex.PairedPulledHeatSource

/-! The second coefficient of the SAME two original complex heat recursions.
Local field and curvature producers remain explicit, but the source identity,
all required regularity and the coefficient recursions are derived. -/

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
/-- The graded second coefficient of the two ACTUAL heat recursions. The
retained neighborhood, actual pulled one-form, original center Laplacians,
half-curvature jets and original field-trace identities are explicit inputs.
Neither a first-source equality nor a heat-coefficient polynomial is assumed. -/
theorem trace_complexHeatCoefficientInChartModel_two_pair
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

    (h₀ : (0 : E) ∈ Φ.source) (hJ₀ : J 0 = 1)
    (e : Fin (Module.finrank ℝ E) → E)
    (Y : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    {U : Set E} (hU : IsOpen U) (hUstar : StarConvex ℝ 0 U)
    (hU₀ : (0 : E) ∈ U) (hUΦ : U ⊆ Φ.source)
    (hY : ∀ z ∈ U, ∀ i j, g.inner (Φ z) (Y i (Φ z)) (Y j (Φ z)) = if i = j then 1 else 0)
    (hYdiff : ∀ z ∈ U, ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (Y i)) (Φ z))
    (hβ : ∀ i, ContDiffOn ℝ 2 (pulledTangentDirection Φ (Y i)) U)
    (hβ₀ : ∀ i, pulledTangentDirection Φ (Y i) 0 = e i)
    (hlapp : ∀ (σ : ∀ y, Vp y), ContMDiffAt I (I.prod 𝓘(ℝ, Fp)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace Fp Vp)) (Φ 0) →
      qp (Φ 0) (rawBundleConnLap g covp σ (Φ 0)) =
        ∑ i, fderiv ℝ (fderiv ℝ (fun w => qp (Φ w) (σ (Φ w)))) 0 (e i) (e i))
    (hlapm : ∀ (σ : ∀ y, Vm y), ContMDiffAt I (I.prod 𝓘(ℝ, Fm)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace Fm Vm)) (Φ 0) →
      qm (Φ 0) (rawBundleConnLap g covm σ (Φ 0)) =
        ∑ i, fderiv ℝ (fderiv ℝ (fun w => qm (Φ w) (σ (Φ w)))) 0 (e i) (e i))
    (Ω : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      (Fp →L[ℂ] Fp) × (Fm →L[ℂ] Fm)) :
    let ap := complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp
    let am := complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm
    let a := fun z => (ap z).prod (am z)
    ContDiffOn ℝ 2 a U → a 0 = 0 →
    (∀ k i, fderiv ℝ a 0 (e k) (e i) = (1 / 2 : ℝ) • Ω k i) →
    (∀ z ∈ U, ∀ v, τ (a z v) = 0) →
    (∀ z ∈ U, τ ((qp (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ z)),
      (qm (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ z))) = 0) →
    τ
      (complexHeatCoefficientInChartModel g covp hcp Kp hKp
        Φ hstar hJ hJpos (fun y => (qp y).toContinuousLinearEquiv) hqp hqip hcomplexp 2 (Φ 0),
       complexHeatCoefficientInChartModel g covm hcm Km hKm
        Φ hstar hJ hJpos (fun y => (qm y).toContinuousLinearEquiv) hqm hqim hcomplexm 2 (Φ 0)) =
      (1 / 2 : ℝ) * τ
        (((qp (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ 0))) *
          ((qp (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ 0))),
         ((qm (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ 0))) *
          ((qm (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ 0)))) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, τ (Ω k i * Ω k i) := by
  dsimp only
  intro ha ha0 hjet htrace hKtrace
  let ap := complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp
  let am := complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm
  let a := fun z => (ap z).prod (am z)
  let ρ := fun z => (Real.sqrt (J z))⁻¹
  let Qp := fun y => (qp y).toContinuousLinearEquiv
  let Qm := fun y => (qm y).toContinuousLinearEquiv
  let Up := fun k z => complexHeatCoefficientInChartModel g covp hcp Kp hKp
    Φ hstar hJ hJpos Qp hqp hqip hcomplexp k (Φ z)
  let Um := fun k z => complexHeatCoefficientInChartModel g covm hcm Km hKm
    Φ hstar hJ hJpos Qm hqm hqim hcomplexm k (Φ z)
  let Sp := fun z => complexHeatCoefficientSourceInChartModel g covp hcp Kp hKp
    Φ hstar hJ hJpos Qp hqp hqip hcomplexp 0 (Φ z)
  let Sm := fun z => complexHeatCoefficientSourceInChartModel g covm hcm Km hKm
    Φ hstar hJ hJpos Qm hqm hqim hcomplexm 0 (Φ z)
  let Vp0 := -(Qp (Φ 0)).conjContinuousAlgEquiv (Kp (Φ 0))
  let Vm0 := -(Qm (Φ 0)).conjContinuousAlgEquiv (Km (Φ 0))
  have hρ : ContDiffAt ℝ 2 ρ 0 := by
    have hj : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J 0 :=
      hJ.contMDiffAt (Φ.open_source.mem_nhds h₀)
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => Real.sqrt (J z)) 0 :=
      (Real.contDiffAt_sqrt (hJpos 0 h₀).ne').contMDiffAt.comp 0 hj
    exact contMDiffAt_iff_contDiffAt.mp ((hs.inv₀ (Real.sqrt_pos.mpr (hJpos 0 h₀)).ne').of_le (by simp))
  have hρnz (z) (hz : z ∈ U) : ρ z ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (hJpos z (hUΦ hz))).ne'
  have hρ0 : ρ 0 = 1 := by simp only [ρ, hJ₀, Real.sqrt_one, inv_one]
  have hτV : τ (Vp0, Vm0) = 0 := by
    change τ (-((Qp (Φ 0)).conjContinuousAlgEquiv (Kp (Φ 0)),
      (Qm (Φ 0)).conjContinuousAlgEquiv (Km (Φ 0)))) = 0
    rw [map_neg, hKtrace 0 hU₀, neg_zero]
  have hUp : ContDiffAt ℝ 2 (Up 1) 0 :=
    (contDiffAt_complexHeatCoefficientInChartModel_pullback g covp hcp Kp hKp
      Φ hstar hJ hJpos Qp hqp hqip hcomplexp 1 h₀).of_le (by simp)
  have hUm : ContDiffAt ℝ 2 (Um 1) 0 :=
    (contDiffAt_complexHeatCoefficientInChartModel_pullback g covm hcm Km hKm
      Φ hstar hJ hJpos Qm hqm hqim hcomplexm 1 h₀).of_le (by simp)
  have hSp : ContinuousOn (fun z => (ρ z)⁻¹ • Sp z) U := by
    simpa only [ρ, inv_inv] using
      (contDiffOn_complexHeatCoefficient_weightedSource g covp hcp Kp hKp Φ hstar
        hJ hJpos Qp hqp hqip hcomplexp 0).continuousOn.mono hUΦ
  have hSm : ContinuousOn (fun z => (ρ z)⁻¹ • Sm z) U := by
    simpa only [ρ, inv_inv] using
      (contDiffOn_complexHeatCoefficient_weightedSource g covm hcm Km hKm Φ hstar
        hJ hJpos Qm hqm hqim hcomplexm 0).continuousOn.mono hUΦ
  have hsourceTrace (z) (hz : z ∈ U) : τ (Sp z, Sm z) =
      ρ z * ∑ i, τ (a z (pulledTangentDirection Φ (Y i) z) * a z (pulledTangentDirection Φ (Y i) z)) := by
    have ht : ∀ᶠ w in 𝓝 z, ∀ v, τ (ap w v, am w v) = 0 := by
      filter_upwards [hU.mem_nhds hz] with w hw v
      exact htrace w hw v
    have hs := trace_complexHeatCoefficientSourceInChartModel_zero_pulled_pair
      covp hcomplexp covm hcomplexm τ hτone g hcp hcm Kp hKp Km hKm
      Φ hstar hJ hJpos qp hqp hqip qm hqm hqim hp hm (hUΦ hz) Y (hY z hz)
      (hYdiff z hz) ht (hKtrace z hz)
    exact hs
  have hs0p : Sp 0 =
      (∑ i, fderiv ℝ (fderiv ℝ (fun z => ρ z • (1 : Fp →L[ℂ] Fp))) 0 (e i) (e i)) +
      Vp0 * (ρ 0 • 1) := by
    have hs := complexHeatCoefficientSourceInChartModel_zero_center g covp hcp Kp hKp
      Φ hstar hJ hJpos Qp hqp hqip hcomplexp e h₀ hlapp
    exact hs.trans (by simp only [Vp0, neg_mul, sub_eq_add_neg]; rfl)
  have hs0m : Sm 0 =
      (∑ i, fderiv ℝ (fderiv ℝ (fun z => ρ z • (1 : Fm →L[ℂ] Fm))) 0 (e i) (e i)) +
      Vm0 * (ρ 0 • 1) := by
    have hs := complexHeatCoefficientSourceInChartModel_zero_center g covm hcm Km hKm
      Φ hstar hJ hJpos Qm hqm hqim hcomplexm e h₀ hlapm
    exact hs.trans (by simp only [Vm0, neg_mul, sub_eq_add_neg]; rfl)
  have hrecp (z) (hz : z ∈ U) : Up 1 z =
      ρ z • radialIntegral 0 (fun w => (ρ w)⁻¹ • Sp w) z :=
    complexHeatCoefficientInChartModel_one g covp hcp Kp hKp Φ hstar
      hJ hJpos Qp hqp hqip hcomplexp (hUΦ hz)
  have hrecm (z) (hz : z ∈ U) : Um 1 z =
      ρ z • radialIntegral 0 (fun w => (ρ w)⁻¹ • Sm w) z :=
    complexHeatCoefficientInChartModel_one g covm hcm Km hKm Φ hstar
      hJ hJpos Qm hqm hqim hcomplexm (hUΦ hz)
  have htwop := complexHeatCoefficientInChartModel_two_center_operator g covp hcp Kp hKp
    Φ hstar hJ hJpos Qp hqp hqip hcomplexp e h₀ hJ₀ hlapp
  have htwom := complexHeatCoefficientInChartModel_two_center_operator g covm hcm Km hKm
    Φ hstar hJ hJpos Qm hqm hqim hcomplexm e h₀ hJ₀ hlapm
  have ht := trace_second_transport_of_paired_moving_sources τ a
    (fun i => pulledTangentDirection Φ (Y i)) e Ω ρ Vp0 Vm0 Sp (Up 1) Sm (Um 1)
    (Up 2 0) (Um 2 0) hU hUstar hU₀ ha hβ ha0 hβ₀ hjet hρ hρnz hρ0 hτV
    hUp hUm hSp hSm hsourceTrace hs0p hs0m hrecp hrecm htwop htwom
  simpa only [Vp0, Vm0, neg_mul_neg] using ht

end IndexTheory.SpinCIndex
