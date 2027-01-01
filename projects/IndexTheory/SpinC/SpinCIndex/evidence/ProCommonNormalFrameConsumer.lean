import SpinCIndex.evidence.ProNormalFrameConsumer
import SpinCIndex.evidence.ProRadialFrameConsumer

/-! A single prescribed original-metric normal chart supports BOTH actual
chiral radial coframes. The same center, chart, tangent frame and original
connection are retained. This fixed-center construction does not assert a
smooth moving-center family or a finite spin-curvature comparison. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProCommonNormalFrameConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

private local instance : NormedAddCommGroup (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private local instance : NormedAddCommGroup (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)


/-- One prescribed normal chart supports both actual chiral radial-frame
factories. Each accepts every prescribed unitary frame at the same center.
The returned chart is fixed before either chiral frame is chosen. -/
theorem originalCommonNormalRadialFrames_exists
    (g : SmoothRiemannianMetric I M) (p : M) (qt : Index.MetricTangentCoframe g p)
    (hpCov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hmCov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞,
      Φ.source = Metric.ball 0 r ∧ Φ 0 = p ∧
      (∀ v : Model4, HEq (mfderiv 𝓘(ℝ, Model4) I Φ 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) 0).symm v))
        ((qt.toContinuousLinearEquiv g).symm v)) ∧
      (∀ v w : Model4, g.inner (Φ 0) (coordinateVectorField Φ v (Φ 0))
        (coordinateVectorField Φ w (Φ 0)) = inner ℝ v w) ∧
      (∀ v : Model4, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
        (coordinateVectorField Φ v (Φ 0)) = (0 : Model4)) ∧
      (∀ qp₀ : C.positiveCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] positiveSpinors,
    ∃ qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × positiveSpinors =>
          (⟨z.1, (qp z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber => (v.proj, qp v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : positiveSpinors, (qp (Φ 0)).symm ξ = qp₀.symm ξ) ∧
      (∀ z ∈ Φ.source, pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) Φ z z = 0) ∧
      (∀ z ∈ Φ.source, ContDiffAt ℝ ∞
        (pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) Φ) z) ∧
      columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) (Φ 0) = 0 ∧
      (∀ v w : Model4, ∀ ξ : positiveSpinors,
        let X := coordinateVectorField Φ v
        let Y := coordinateVectorField Φ w
        fderiv ℝ (pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) Φ) 0 v w ξ =
          (1 / 2 : ℝ) • qp (Φ 0)
            (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (qp z).symm ξ) y (Y y))
              (Φ 0) (X (Φ 0)) -
             A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (qp z).symm ξ) y (X y))
              (Φ 0) (Y (Φ 0))))) ∧
      (∀ qm₀ : C.negativeCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] negativeSpinors,
    ∃ qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × negativeSpinors =>
          (⟨z.1, (qm z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ.target ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber => (v.proj, qm v.proj v.2))
        (TotalSpace.proj ⁻¹' Φ.target) ∧
      (∀ ξ : negativeSpinors, (qm (Φ 0)).symm ξ = qm₀.symm ξ) ∧
      (∀ z ∈ Φ.source, pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) Φ z z = 0) ∧
      (∀ z ∈ Φ.source, ContDiffAt ℝ ∞
        (pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) Φ) z) ∧
      columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) (Φ 0) = 0 ∧
      (∀ v w : Model4, ∀ ξ : negativeSpinors,
        let X := coordinateVectorField Φ v
        let Y := coordinateVectorField Φ w
        fderiv ℝ (pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) Φ) 0 v w ξ =
          (1 / 2 : ℝ) • qm (Φ 0)
            (A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (qm z).symm ξ) y (Y y))
              (Φ 0) (X (Φ 0)) -
             A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (qm z).symm ξ) y (X y))
              (Φ 0) (Y (Φ 0))))) := by
  obtain ⟨r, hr, Φ, hsource, hcenter, hd, hinner, hLC⟩ :=
    ProNormalFrameConsumer.originalMetricCoframe_normal_chart g p qt
  have h₀ : (0 : Model4) ∈ Φ.source := by rw [hsource]; exact Metric.mem_ball_self hr
  have hstar : StarConvex ℝ (0 : Model4) Φ.source := by
    rw [hsource]
    exact (convex_ball 0 r).starConvex (Metric.mem_ball_self hr)
  exact ⟨r, hr, Φ, hsource, hcenter, hd, hinner, hLC,
    fun qp₀ => ProRadialFrameConsumer.originalPositiveRadialFrame_exists A hpCov Φ h₀ hstar qp₀,
    fun qm₀ => ProRadialFrameConsumer.originalNegativeRadialFrame_exists A hmCov Φ h₀ hstar qm₀⟩

#check @originalCommonNormalRadialFrames_exists
#print axioms originalCommonNormalRadialFrames_exists

end IndexTheory.SpinCIndex.ProCommonNormalFrameConsumer
