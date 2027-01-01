import SpinCIndex.evidence.ProPairedCoefficientConsumer
import SpinCIndex.evidence.ProHermitianTraceConsumer
import SpinCIndex.evidence.ProPairedCurvatureConsumer

/-! Compose the ACTUAL local coefficient with the finite original normalization.
The source identity, trace cancellations and U2 polynomial are derived, not
assumed. Actual center jets, center Laplacians, potential and curvature matches
remain geometric producer outputs. This is not a heat-kernel or index theorem. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
namespace IndexTheory.SpinCIndex.ProActualDensityConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  Tensor0SBundle.tangentSpaceNormedAddCommGroup (I := I) x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  Tensor0SBundle.tangentSpaceNormedSpace (I := I) x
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

omit [IsManifold I ∞ M] [T2Space M] in
private theorem positiveComplexLaw :
    ∀ (c : ℂ) (σ : ∀ y, C.positiveCore.Fiber y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
        (fun z => (⟨z, σ z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y →
      A.positiveCovariantDerivative (c • σ) y = c • A.positiveCovariantDerivative σ y :=
  fun c σ _ h => ProComplexConnectionConsumer.originalPositiveConnection_complex_smul A c σ h

omit [IsManifold I ∞ M] [T2Space M] in
private theorem negativeComplexLaw :
    ∀ (c : ℂ) (σ : ∀ y, C.negativeCore.Fiber y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
        (fun z => (⟨z, σ z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y →
      A.negativeCovariantDerivative (c • σ) y = c • A.negativeCovariantDerivative σ y :=
  fun c σ _ h => ProComplexConnectionConsumer.originalNegativeConnection_complex_smul A c σ h

open IndexTheory.Index
open IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
open IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
open IndexTheory.SpinCIndex.ProPairedCurvatureConsumer
open IndexTheory.SpinCIndex.ProHermitianTraceConsumer
open IndexTheory.SpinCIndex.ProGradedFrameConsumer

omit [IsManifold I ∞ M] [T2Space M] in
/-- A full match of the SAME negative heat potential derives its linear trace.
This is an operator comparison, not a hypothesis asserting the trace answer. -/
theorem originalPairPotentialTrace
    (K : OriginalChiralEndPair) (s : ℝ) (F : Fin 6 → ℂ)
    (h : originalChiralAlgebraBlock (-K) =
      (diracPotential s F).toEuclideanLin.toContinuousLinearMap) :
    chiralRealTrace K = 0 := by
  have ht : chiralRealTrace (-K) = 0 := by
    rw [originalChiralPairTrace_eq_full, h, originalFiberRealSupertrace_matrix,
      supertrace_diracPotential, Complex.zero_re]
  exact neg_eq_zero.mp ((chiralRealTrace.map_neg K).symm.trans ht)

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


  (r : Fin 4 ≃ Fin (Module.finrank ℝ Model4))
  (b : Module.Basis (Fin 4) ℝ (TangentSpace I (Φ 0)))
  (hbY : ∀ i, b i = Y (r i) (Φ 0))
  (F : TangentSpace I (Φ 0) [⋀^Fin 2]→L[ℝ] ℂ)
  (scalar : Model4 → ℝ) (Fcoordinates : Model4 → Fin 6 → ℂ)
  (hF₀ : Fcoordinates 0 = TwoFormWedge4.coordinates F b)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A transparent statement of the normalized ACTUAL recursively defined
coefficient. The geometric matches use the SAME potential and center frame. -/
def OriginalActualDensityStatement : Prop :=
    let a := originalPairedComplexColumnField A qp qm Φ hp hm
    let Kq := fun z =>
      ((qp (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ z)),
       (qm (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ z)))
    a 0 = 0 →
    (∀ k i, fderiv ℝ a 0 (e k) (e i) = (1 / 2 : ℝ) • Ω k i) →
    (∀ z ∈ U, originalChiralAlgebraBlock (-Kq z) =
      (diracPotential (scalar z) (Fcoordinates z)).toEuclideanLin.toContinuousLinearMap) →
    (∀ i j, originalChiralAlgebraBlock (Ω (r i) (r j)) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        (fun k l => F ![b k, b l]) i j).toEuclideanLin.toContinuousLinearMap) →
    ((4 * Real.pi) ^ 2)⁻¹ * chiralRealTrace
      (complexHeatCoefficientInChartModel g A.positiveCovariantDerivative hcp Kp hKp
        Φ hstar hJ hJpos (fun y => (qp y).toContinuousLinearEquiv) hqp hqip (positiveComplexLaw A) 2 (Φ 0),
       complexHeatCoefficientInChartModel g A.negativeCovariantDerivative hcm Km hKm
        Φ hstar hJ hJpos (fun y => (qm y).toContinuousLinearEquiv) hqm hqim (negativeComplexLaw A) 2 (Φ 0)) =
      -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi ^ 2) - metricPontryaginFourForm g (Φ 0) b / 24

include hJ₀ hU hUstar hUΦ h₀ hU₀ hY hYdiff hβ hβ₀ hlapp hlapm hbY hF₀ in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Derive the normalized local expression from the SAME actual two recursions.
No field-trace or U2-formula premise occurs. This constructs no missing geometry. -/
theorem originalActualDensity :
    OriginalActualDensityStatement A g hcp hcm Kp hKp Km hKm
      Φ hstar hJ hJpos qp hqp hqip qm hqm hqim hp hm e (U := U) Ω r b F scalar Fcoordinates := by
  unfold OriginalActualDensityStatement
  dsimp only
  intro ha0 hjet hKmatch hΩmatch
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcp
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcm
  have ha : ContDiffOn ℝ 2 (originalPairedComplexColumnField A qp qm Φ hp hm) U :=
    fun z hz => ((originalPairedComplexColumnField_contDiffAt A qp qm Φ hp hm (hUΦ hz)).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffWithinAt
  have htrace (z) (hz : z ∈ U) (v) :
      chiralRealTrace (originalPairedComplexColumnField A qp qm Φ hp hm z v) = 0 :=
    originalPairedComplexColumnField_chiralRealTrace A qp qm Φ hp hm (hUΦ hz) v
  have hKtrace (z) (hz : z ∈ U) : chiralRealTrace
      ((qp (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Kp (Φ z)),
       (qm (Φ z)).toContinuousLinearEquiv.conjContinuousAlgEquiv (Km (Φ z))) = 0 :=
    originalPairPotentialTrace _ (scalar z) (Fcoordinates z) (hKmatch z hz)
  have hu := originalPairedSecondHeatCoefficient A g hcp hcm Kp hKp Km hKm
    Φ hstar hJ hJpos qp hqp hqip qm hqm hqim hp hm h₀ hJ₀ e Y hU hUstar hU₀ hUΦ
    hY hYdiff hβ hβ₀ hlapp hlapm Ω
  unfold OriginalPairedSecondHeatCoefficientStatement at hu
  dsimp only at hu
  have hu2 := hu ha ha0 hjet htrace hKtrace
  have hb (i j : Fin 4) : g.inner (Φ 0) (b i) (b j) = if i = j then 1 else 0 := by
    rw [hbY i, hbY j, hY 0 hU₀]
    simp only [r.injective.eq_iff]
  have hk0 := hKmatch 0 hU₀
  rw [hF₀] at hk0
  have hsum : (∑ k, ∑ i, chiralRealTrace (Ω k i * Ω k i)) =
      ∑ k : Fin 4, ∑ i : Fin 4, chiralRealTrace (Ω (r k) (r i) * Ω (r k) (r i)) := by
    rw [← r.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    exact (r.sum_comp _).symm
  rw [hsum] at hu2
  exact normalizedOriginalPairCoefficient g (Φ 0) b hb (scalar 0) F _ _
    (fun i j => Ω (r i) (r j)) hk0 hΩmatch hu2

#check @originalPairPotentialTrace
#print axioms originalPairPotentialTrace
#check @OriginalActualDensityStatement
#print OriginalActualDensityStatement
#print axioms OriginalActualDensityStatement
#check @originalActualDensity
#print axioms originalActualDensity
end CoefficientData
end IndexTheory.SpinCIndex.ProActualDensityConsumer
