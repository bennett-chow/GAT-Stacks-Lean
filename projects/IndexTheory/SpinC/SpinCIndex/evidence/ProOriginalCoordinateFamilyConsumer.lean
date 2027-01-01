import SpinCIndex.evidence.ProOriginalCoherentFamilyConsumer
import SpinCIndex.evidence.ProJointFrameSliceConsumer
import SpinCIndex.evidence.ProOriginalJointFrameConsumer
import SpinCIndex.evidence.ProJointRadialCoherenceConsumer
import SpinCIndex.evidence.ProJointFrameParallelConsumer
import SpinCIndex.evidence.ProJointFrameCenterConsumer
import SpinCIndex.evidence.ProOriginalCenterTransportConsumer
import SpinCIndex.evidence.ProCocycleFamilyConsumer
import SpinCIndex.evidence.ProJointOutputFrameConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer

/-! Concrete original chiral composition: retain the constructed joint frame,
its diagonal normalization, whole-segment parallelism and actual radial gauge.
This is a local conditional family, not compact cover/cutoff/heat estimates. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProOriginalCenterTransportConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProCocycleFamilyConsumer
open IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
open scoped Manifold ContDiff
open IndexTheory.SpinCIndex.ProOriginalJointFrameConsumer
open IndexTheory.SpinCIndex.ProJointRadialCoherenceConsumer
open IndexTheory.SpinCIndex.ProJointFrameParallelConsumer
open IndexTheory.SpinCIndex.ProJointFrameCenterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoherentFamilyConsumer
open IndexTheory.SpinCIndex.ProJointFrameSliceConsumer
namespace IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : NormedSpace ℝ positiveSpinors :=
  NormedSpace.restrictScalars ℝ ℂ positiveSpinors
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.positiveCore.Fiber x)
private local instance : NormedSpace ℝ negativeSpinors :=
  NormedSpace.restrictScalars ℝ ℂ negativeSpinors
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric


private local instance : NormedAddCommGroup (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private local instance : NormedAddCommGroup (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)


/-- The SAME constructed joint coframe, now with actual retained-slice connection jets. -/
def OriginalPositiveCoordinateFamilyStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M)
    (χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (i : ι) (O : TopologicalSpace.Opens (M × M)) : Prop :=
    ∃ q : M → ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × (M × positiveSpinors) =>
          (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {z | (z.1, z.2.1) ∈ O} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber =>
          (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O} ∧
      (∀ p : S, q p p = positiveChartCoframe C i p) ∧
      (∀ (p : S) (v : U) (ξ : positiveSpinors) (t : ℝ), t ∈ Icc 0 1 →
        A.positiveCovariantDerivative.derivAlongWithin
          (fun s : ℝ => Φ p (s • (v : Model4)))
          (fun s => (q p (Φ p (s • (v : Model4)))).symm ξ) (Icc 0 1) t = 0) ∧
      (∀ (p : S) (v : U), pulledColumnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (q p)) (Φ p) (v : Model4) (v : Model4) = 0) ∧
      (∀ p : S,
        (∀ x ∈ (χ p).source, ContDiffAt ℝ ∞
          (pulledColumnConnectionForm A.positiveCovariantDerivative
            (realUnitaryCoframe (q p)) (χ p)) x) ∧
        columnConnectionForm A.positiveCovariantDerivative
          (realUnitaryCoframe (q p)) (χ p 0) = 0 ∧
        ∀ (v w : Model4) (ξ : positiveSpinors),
          let X := coordinateVectorField (χ p) v
          let Y := coordinateVectorField (χ p) w
          fderiv ℝ (pulledColumnConnectionForm A.positiveCovariantDerivative
            (realUnitaryCoframe (q p)) (χ p)) 0 v w ξ =
            (1 / 2 : ℝ) • q p (χ p 0)
              (A.positiveCovariantDerivative
                (fun y => A.positiveCovariantDerivative (fun z => (q p z).symm ξ) y (Y y))
                (χ p 0) (X (χ p 0)) -
               A.positiveCovariantDerivative
                (fun y => A.positiveCovariantDerivative (fun z => (q p z).symm ξ) y (X y))
                (χ p 0) (Y (χ p 0))))

#check @OriginalPositiveCoordinateFamilyStatement
#print OriginalPositiveCoordinateFamilyStatement
#print axioms OriginalPositiveCoordinateFamilyStatement

/-- Derive all jets for the retained family; no fixed-center coframe is reselected. -/
theorem originalPositiveCoordinateFamily_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (h₀ : (0 : Model4) ∈ U)
    (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (O : TopologicalSpace.Opens (M × M)) (Ψ : O → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : O, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : O, ((Ψ z).1 : M) = (z : M × M).1)
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a)
    (χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (hχsource : ∀ p : S, (χ p).source = (U : Set Model4))
    (hχmap : ∀ p : S, (χ p : Model4 → M) = Φ p) :
    OriginalPositiveCoordinateFamilyStatement A S U Φ χ i O := by
  let : TopologicalSpace (TotalSpace positiveSpinors C.positiveCore.Fiber) :=
    C.positiveCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle positiveSpinors C.positiveCore.Fiber :=
    C.positiveCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ positiveSpinors C.positiveCore.Fiber := C.positiveRealVectorBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  obtain ⟨q, hqi, hqf, hdiag, hparallel, hgauge⟩ :=
    originalPositiveCoherentFamily_exists A hcov S U hU h₀ Φ hΦ hzero i hSi O Ψ hΨ hout hcenter hleft
  refine ⟨q, hqi, hqf, hdiag, hparallel, hgauge, ?_⟩
  intro p
  have htarget (y : M) (hy : y ∈ (χ p).target) : ((p : M), y) ∈ O := by
    have hv : (χ p).symm y ∈ (U : Set Model4) := by
      rw [← hχsource p]
      exact (χ p).map_target hy
    obtain ⟨hz, _⟩ := hleft (p, ⟨(χ p).symm y, hv⟩)
    have he : Φ p ((χ p).symm y) = y := by
      rw [← hχmap p]
      exact (χ p).right_inv hy
    simpa only [he] using hz
  have hzero' : (0 : Model4) ∈ (χ p).source := by
    rw [hχsource p]
    exact h₀
  have hrad : ∀ z ∈ (χ p).source,
      pulledColumnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (q p)) (χ p) z z = 0 := by
    intro z hz
    rw [hχsource p] at hz
    rw [hχmap p]
    exact hgauge p ⟨z, hz⟩
  exact joint_radialFrame_slice_jets (I := I) (F := positiveSpinors)
    (V := C.positiveCore.Fiber) A.positiveCovariantDerivative
    (fun p => realUnitaryCoframe (q p)) hqi p (χ p) htarget hzero' hrad

#check @originalPositiveCoordinateFamily_exists
#print axioms originalPositiveCoordinateFamily_exists

/-- The SAME constructed joint coframe, now with actual retained-slice connection jets. -/
def OriginalNegativeCoordinateFamilyStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M)
    (χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (i : ι) (O : TopologicalSpace.Opens (M × M)) : Prop :=
    ∃ q : M → ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × (M × negativeSpinors) =>
          (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {z | (z.1, z.2.1) ∈ O} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber =>
          (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ O} ∧
      (∀ p : S, q p p = negativeChartCoframe C i p) ∧
      (∀ (p : S) (v : U) (ξ : negativeSpinors) (t : ℝ), t ∈ Icc 0 1 →
        A.negativeCovariantDerivative.derivAlongWithin
          (fun s : ℝ => Φ p (s • (v : Model4)))
          (fun s => (q p (Φ p (s • (v : Model4)))).symm ξ) (Icc 0 1) t = 0) ∧
      (∀ (p : S) (v : U), pulledColumnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (q p)) (Φ p) (v : Model4) (v : Model4) = 0) ∧
      (∀ p : S,
        (∀ x ∈ (χ p).source, ContDiffAt ℝ ∞
          (pulledColumnConnectionForm A.negativeCovariantDerivative
            (realUnitaryCoframe (q p)) (χ p)) x) ∧
        columnConnectionForm A.negativeCovariantDerivative
          (realUnitaryCoframe (q p)) (χ p 0) = 0 ∧
        ∀ (v w : Model4) (ξ : negativeSpinors),
          let X := coordinateVectorField (χ p) v
          let Y := coordinateVectorField (χ p) w
          fderiv ℝ (pulledColumnConnectionForm A.negativeCovariantDerivative
            (realUnitaryCoframe (q p)) (χ p)) 0 v w ξ =
            (1 / 2 : ℝ) • q p (χ p 0)
              (A.negativeCovariantDerivative
                (fun y => A.negativeCovariantDerivative (fun z => (q p z).symm ξ) y (Y y))
                (χ p 0) (X (χ p 0)) -
               A.negativeCovariantDerivative
                (fun y => A.negativeCovariantDerivative (fun z => (q p z).symm ξ) y (X y))
                (χ p 0) (Y (χ p 0))))

#check @OriginalNegativeCoordinateFamilyStatement
#print OriginalNegativeCoordinateFamilyStatement
#print axioms OriginalNegativeCoordinateFamilyStatement

/-- Derive all jets for the retained family; no fixed-center coframe is reselected. -/
theorem originalNegativeCoordinateFamily_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (h₀ : (0 : Model4) ∈ U)
    (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (O : TopologicalSpace.Opens (M × M)) (Ψ : O → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : O, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : O, ((Ψ z).1 : M) = (z : M × M).1)
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a)
    (χ : M → PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (hχsource : ∀ p : S, (χ p).source = (U : Set Model4))
    (hχmap : ∀ p : S, (χ p : Model4 → M) = Φ p) :
    OriginalNegativeCoordinateFamilyStatement A S U Φ χ i O := by
  let : TopologicalSpace (TotalSpace negativeSpinors C.negativeCore.Fiber) :=
    C.negativeCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle negativeSpinors C.negativeCore.Fiber :=
    C.negativeCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ negativeSpinors C.negativeCore.Fiber := C.negativeRealVectorBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  obtain ⟨q, hqi, hqf, hdiag, hparallel, hgauge⟩ :=
    originalNegativeCoherentFamily_exists A hcov S U hU h₀ Φ hΦ hzero i hSi O Ψ hΨ hout hcenter hleft
  refine ⟨q, hqi, hqf, hdiag, hparallel, hgauge, ?_⟩
  intro p
  have htarget (y : M) (hy : y ∈ (χ p).target) : ((p : M), y) ∈ O := by
    have hv : (χ p).symm y ∈ (U : Set Model4) := by
      rw [← hχsource p]
      exact (χ p).map_target hy
    obtain ⟨hz, _⟩ := hleft (p, ⟨(χ p).symm y, hv⟩)
    have he : Φ p ((χ p).symm y) = y := by
      rw [← hχmap p]
      exact (χ p).right_inv hy
    simpa only [he] using hz
  have hzero' : (0 : Model4) ∈ (χ p).source := by
    rw [hχsource p]
    exact h₀
  have hrad : ∀ z ∈ (χ p).source,
      pulledColumnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (q p)) (χ p) z z = 0 := by
    intro z hz
    rw [hχsource p] at hz
    rw [hχmap p]
    exact hgauge p ⟨z, hz⟩
  exact joint_radialFrame_slice_jets (I := I) (F := negativeSpinors)
    (V := C.negativeCore.Fiber) A.negativeCovariantDerivative
    (fun p => realUnitaryCoframe (q p)) hqi p (χ p) htarget hzero' hrad

#check @originalNegativeCoordinateFamily_exists
#print axioms originalNegativeCoordinateFamily_exists

end IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
