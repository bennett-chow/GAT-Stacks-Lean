import SpinCIndex.evidence.ProChiralAlgebraConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.ComplexScalarHeatSource
import IndexTheory.SpinCIndex.ScalarColumnProduct
import SpinCIndex.evidence.ProComplexConnectionFieldConsumer
import IndexTheory.SpinCIndex.PairedLocalCoefficient
import IndexTheory.SpinCIndex.PairedHeatSource

/-! The actual original paired connection field and the second coefficient of
BOTH original chiral heat recursions. The transparent statement below is proved
from the production actual-recursion theorem; it is never assumed as input.
Original curvature, potential and center-geometry producers remain explicit. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
namespace IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
private local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
private local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
private local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
private local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
private local instance : NormedSpace ℝ positiveSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedSpace ℝ negativeSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (positiveSpinors →L[ℂ] positiveSpinors) :=
  (inferInstance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (negativeSpinors →L[ℂ] negativeSpinors) :=
  (inferInstance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric
private local instance : IsContMDiffRiemannianBundle I 1 positiveSpinors C.positiveCore.Fiber := by
  infer_instance
private local instance : IsContMDiffRiemannianBundle I 1 negativeSpinors C.negativeCore.Fiber := by
  infer_instance

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem positiveComplexLaw :
    ∀ (c : ℂ) (σ : ∀ y, C.positiveCore.Fiber y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
        (fun z => (⟨z, σ z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y →
      A.positiveCovariantDerivative (c • σ) y = c • A.positiveCovariantDerivative σ y :=
  fun c σ _ h => ProComplexConnectionConsumer.originalPositiveConnection_complex_smul A c σ h

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem negativeComplexLaw :
    ∀ (c : ℂ) (σ : ∀ y, C.negativeCore.Fiber y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
        (fun z => (⟨z, σ z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y →
      A.negativeCovariantDerivative (c • σ) y = c • A.negativeCovariantDerivative σ y :=
  fun c σ _ h => ProComplexConnectionConsumer.originalNegativeConnection_complex_smul A c σ h

section OriginalPair
variable (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hp : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
  (hm : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)

/-- The actual original two one-forms paired with their unchanged values. -/
def originalPairedComplexColumnField (z : Model4) : Model4 →L[ℝ] OriginalChiralEndPair :=
  (originalPositiveComplexColumnField A qp Φ hp z).prod
    (originalNegativeComplexColumnField A qm Φ hm z)

omit [I.Boundaryless] in
/-- Pairing the original fields preserves their actual real smoothness. -/
theorem originalPairedComplexColumnField_contDiffAt
    [hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    [hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    {z : Model4} (hz : z ∈ Φ.source) :
    ContDiffAt ℝ ∞ (originalPairedComplexColumnField A qp qm Φ hp hm) z := by
  let T := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Model4)
    (F := positiveSpinors →L[ℂ] positiveSpinors) (G := negativeSpinors →L[ℂ] negativeSpinors) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact T.contDiff.comp_contDiffAt z
    ((originalPositiveComplexColumnField_contDiffAt A qp Φ hp hz).prodMk
      (originalNegativeComplexColumnField_contDiffAt A qm Φ hm hz))

omit [I.Boundaryless] in
/-- The original radial gauge gives the zero value of the SAME paired field. -/
theorem originalPairedComplexColumnField_zero
    [hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    [hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hradp : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) Φ z z = 0)
    (hradm : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) Φ z z = 0) :
    originalPairedComplexColumnField A qp qm Φ hp hm 0 = 0 := by
  unfold originalPairedComplexColumnField
  rw [originalPositiveComplexColumnField_zero A qp Φ hp h₀ hradp,
    originalNegativeComplexColumnField_zero A qm Φ hm h₀ hradm]
  rfl
end OriginalPair

section CoefficientData
variable
    (g : SmoothRiemannianMetric I M)
  (hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
  (hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
  (Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y)
  (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
    (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
      (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
  (Km : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y)
  (hKm : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
    (fun y => (⟨y, (Km y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
      (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hstar : StarConvex ℝ 0 Φ.source)
  {J : Model4 → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, Model4) 𝓘(ℝ, ℝ) ∞ J Φ.source)
  (hJpos : ∀ v ∈ Φ.source, 0 < J v)
  (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (hqp : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun z : TotalSpace positiveSpinors C.positiveCore.Fiber => (z.proj, qp z.proj z.snd))
    (TotalSpace.proj ⁻¹' Φ.target))
  (hqip : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun z : M × positiveSpinors => (⟨z.1, (qp z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
    (Φ.target ×ˢ univ))
  (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
  (hqm : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun z : TotalSpace negativeSpinors C.negativeCore.Fiber => (z.proj, qm z.proj z.snd))
    (TotalSpace.proj ⁻¹' Φ.target))
  (hqim : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun z : M × negativeSpinors => (⟨z.1, (qm z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
    (Φ.target ×ˢ univ))
  (hp : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
  (hm : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)
  (h₀ : (0 : Model4) ∈ Φ.source) (hJ₀ : J 0 = 1)
  (e : Fin (Module.finrank ℝ Model4) → Model4)
  (Y : Fin (Module.finrank ℝ Model4) → ∀ y, TangentSpace I y)
  {U : Set Model4} (hU : IsOpen U) (hUstar : StarConvex ℝ 0 U)
  (hU₀ : (0 : Model4) ∈ U) (hUΦ : U ⊆ Φ.source)
  (hY : ∀ z ∈ U, ∀ i j, g.inner (Φ z) (Y i (Φ z)) (Y j (Φ z)) = if i = j then 1 else 0)
  (hYdiff : ∀ z ∈ U, ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, Model4)) 1 (T% (Y i)) (Φ z))
  (hβ : ∀ i, ContDiffOn ℝ 2 (pulledTangentDirection Φ (Y i)) U)
  (hβ₀ : ∀ i, pulledTangentDirection Φ (Y i) 0 = e i)
  (hlapp : ∀ (σ : ∀ y, C.positiveCore.Fiber y), ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
    (fun y => (⟨y, σ y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ 0) →
    qp (Φ 0) (rawBundleConnLap g A.positiveCovariantDerivative σ (Φ 0)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun w => qp (Φ w) (σ (Φ w)))) 0 (e i) (e i))
  (hlapm : ∀ (σ : ∀ y, C.negativeCore.Fiber y), ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
    (fun y => (⟨y, σ y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ 0) →
    qm (Φ 0) (rawBundleConnLap g A.negativeCovariantDerivative σ (Φ 0)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun w => qm (Φ w) (σ (Φ w)))) 0 (e i) (e i))
  (Ω : Fin (Module.finrank ℝ Model4) → Fin (Module.finrank ℝ Model4) →
    (positiveSpinors →L[ℂ] positiveSpinors) × (negativeSpinors →L[ℂ] negativeSpinors))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The explicit original-carrier local coefficient statement. This transparent
proposition keeps the actual operator coefficients and original field visible;
it is a statement to prove, not an input structure containing the answer. -/
def OriginalPairedSecondHeatCoefficientStatement : Prop :=
    let a := originalPairedComplexColumnField A qp qm Φ hp hm
    ContDiffOn ℝ 2 a U → a 0 = 0 →
    (∀ k i, fderiv ℝ a 0 (e k) (e i) = (1 / 2 : ℝ) • Ω k i) →
    (∀ z ∈ U, ∀ v, chiralRealTrace (a z v) = 0) →
    (∀ z ∈ U, chiralRealTrace ((qp (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ z)),
      (qm (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ z))) = 0) →
    chiralRealTrace
      (complexHeatCoefficientInChartModel g A.positiveCovariantDerivative hcp Kp hKp
        Φ hstar hJ hJpos (fun y => (qp y).toContinuousLinearEquiv) hqp hqip (positiveComplexLaw A) 2 (Φ 0),
       complexHeatCoefficientInChartModel g A.negativeCovariantDerivative hcm Km hKm
        Φ hstar hJ hJpos (fun y => (qm y).toContinuousLinearEquiv) hqm hqim (negativeComplexLaw A) 2 (Φ 0)) =
      (1 / 2 : ℝ) * chiralRealTrace
        (((qp (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ 0))) *
          ((qp (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ 0))),
         ((qm (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ 0))) *
          ((qm (Φ 0)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ 0)))) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, chiralRealTrace (Ω k i * Ω k i)

include hJ₀ hU hUstar hUΦ h₀ hU₀ hY hYdiff hβ hβ₀ hlapp hlapm in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Prove the displayed original-carrier statement from the actual production
recursion theorem. The statement definition is unfolded here, not assumed. -/
theorem originalPairedSecondHeatCoefficient :
    OriginalPairedSecondHeatCoefficientStatement A g hcp hcm Kp hKp Km hKm
      Φ hstar hJ hJpos qp hqp hqip qm hqm hqim hp hm e (U := U) Ω := by
  unfold OriginalPairedSecondHeatCoefficientStatement
  dsimp only
  intro ha ha0 hjet htrace hKtrace
  let hpc := fun (z : Model4) (hz : z ∈ Φ.source) (ξ : positiveSpinors) =>
    ((hp ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  let hmc := fun (z : Model4) (hz : z ∈ Φ.source) (ξ : negativeSpinors) =>
    ((hm ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have ht := trace_complexHeatCoefficientInChartModel_two_pair
    (I := I) (Fp := positiveSpinors) (Fm := negativeSpinors)
    (Vp := C.positiveCore.Fiber) (Vm := C.negativeCore.Fiber)
    (covp := A.positiveCovariantDerivative) (hcomplexp := positiveComplexLaw A)
    (covm := A.negativeCovariantDerivative) (hcomplexm := negativeComplexLaw A)
    (τ := chiralRealTrace) (hτone := originalChiralPairTrace_one)
    g hcp hcm Kp hKp Km hKm Φ hstar hJ hJpos qp hqp hqip qm hqm hqim
    hpc hmc h₀ hJ₀ e Y hU hUstar hU₀ hUΦ hY hYdiff hβ hβ₀ hlapp hlapm Ω
  exact ht ha ha0 hjet htrace hKtrace

#check @originalPairedComplexColumnField
#print axioms originalPairedComplexColumnField
#check @originalPairedComplexColumnField_contDiffAt
#print axioms originalPairedComplexColumnField_contDiffAt
#check @originalPairedComplexColumnField_zero
#print axioms originalPairedComplexColumnField_zero
#check @OriginalPairedSecondHeatCoefficientStatement
#print OriginalPairedSecondHeatCoefficientStatement
#print axioms OriginalPairedSecondHeatCoefficientStatement
#check @originalPairedSecondHeatCoefficient
#print axioms originalPairedSecondHeatCoefficient
end CoefficientData
end IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
