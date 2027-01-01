import IndexTheory.Index.GeometricKernelBound4
import IndexTheory.Index.HermitianConditionalZeroPropagation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ConditionalKernelGlobalZero4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
open WeakDirac4 WeakLocalization4 H1Dirac4 H1ChartDerivatives4
open ChartCoefficientExtension4 ChartCoefficients4 CompletedH1Chart4
open BundleDiracComposition4 MetricComplexCotangent MetricCotangentH4Real
open SpinorVariationH3Bound4 MixedFrameCutoffVariation4 MixedFrameSmoothness4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


variable {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance positiveH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
private local instance negativeH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

open CutoffReciprocal4

open CutoffSymbolChart4
open KernelGeometricBound4 CoordinateCometricBounds4
open HermitianSectionLocalL2 HermitianChartZeroConverse HermitianConditionalZeroPropagation
open DifferentialGeometry.Analysis.Sobolev.Chart

/-- The explicitly OPEN ordinary scalar-principal local analytic UCP contract.
The principal matrix acts by real scalars on a finite-dimensional target; this
is not a general elliptic-system UCP statement. -/
def ScalarPrincipalLocalUCP (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ (x : EuStd) (r : ℝ), 0 < r →
  ∀ (G : EuStd → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → ℝ)
    (K : ℝ), 0 ≤ K → ∀ (ell : ℝ), 0 < ell → ∀ (upper : ℝ), 0 < upper →
    (∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (Metric.ball x r)) →
    (∀ y ∈ Metric.ball x r, ∀ i j, G y i j = G y j i) →
    (∀ y ∈ Metric.ball x r, ∀ ξ : EuStd,
      ell * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, ξ i * ξ j * G y i j) ∧
      (∑ i, ∑ j, ξ i * ξ j * G y i j) ≤ upper * ‖ξ‖ ^ 2) →
    ∀ w : EuStd → F, ContDiffOn ℝ 2 w (Metric.ball x r) →
    (∀ y ∈ Metric.ball x r,
      ‖∑ i, ∑ j, G y i j • fderiv ℝ (fun z => fderiv ℝ w z
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)‖ ≤
          K * (‖fderiv ℝ w y‖ + ‖w y‖)) →
    ∀ T : Set EuStd, IsOpen T → T.Nonempty → T ⊆ Metric.ball x r →
      EqOn w 0 T → EqOn w 0 (Metric.ball x r)

/-- ONE ordinary analytic premise, usable for both actual chiral finite targets.
No manifold, completion, representative, lift or globalization occurs in it. -/
def OrdinaryScalarPrincipalUCP4 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    ScalarPrincipalLocalUCP F


/-- Conditional actual positive original-H1 zero propagation. Only the ordinary local analytic UCP contract is assumed. -/
theorem positive_kernel_eq_zero_of_local_UCP
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] [PreconnectedSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0)
    (hUCP : OrdinaryScalarPrincipalUCP4)
    (bzero : M) {Szero : Set M} (hSzero : IsOpen Szero) (hne : Szero.Nonempty)
    (hbase : Szero ⊆ C.baseSet (C.indexAt bzero))
    (hzero : (localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g) bzero
      (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb u) : M → positiveSpinors)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict Szero] 0) : u = 0 := by
  apply HermitianSectionH1.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb
  rw [map_zero]
  apply eq_zero_of_chart_continuation (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g _ bzero hSzero hne hbase hzero
  intro p
  have hlocal := exists_positive_weak_kernel_system_neighborhood
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu
  obtain ⟨j,ξ,η,hgeo,hdata⟩ := hlocal
  obtain ⟨v,hv,_,f,α,s,o,hraw,U,hU,hT,_,_,_,hbound⟩ := hdata.2
  obtain ⟨K,hK,r,hr,ell,hell,upper,hupper,_,hsub,hgram,hineq⟩ := hbound
  let x : EuStd := toEuclidean (extChartAt I (a j) p)
  let Ω : Set EuStd := Metric.ball x r
  let w : EuStd → positiveSpinors := fun y =>
    (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y
  have hΩd : Ω ⊆ nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j) :=
    fun _ hy => hsub (Metric.ball_subset_closedBall hy)
  have hΩtarget : Ω ⊆ chartTargetEuclid (I := I) (a j) := by
    intro y hy
    rcases (hΩd hy).1 with ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  have hp : p ∈ inverseChartImage I (a j) Ω := by
    have hpa := hgeo.2.2.2.2.2.2.1 (subset_tsupport _ hgeo.2.2.2.2.2.1)
    refine ⟨x,Metric.mem_ball_self hr,?_⟩
    change (extChartAt I (a j)).symm (toEuclidean.symm (toEuclidean (extChartAt I (a j) p))) = p
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I (a j)).left_inv
      (by simpa only [extChartAt_source_eq_chartAt_source] using hpa)
  have hchartbase : inverseChartImage I (a j) Ω ⊆ C.baseSet (C.indexAt (b j)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((mem_chartCoefficientDomain (C := C) (a j) (b j) y).mp (hΩd hy).1).2
  have hw : ContDiffOn ℝ 2 w Ω := hT.2.2.1.mono hΩd
  have hfaithful : HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb v = HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb u := by
    exact congrArg (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) hv
  have hwAE : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
      w y = localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I (riemannianVolumeMeasure I M g) (b j)
        (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb u) ((extChartAt I (a j)).symm (toEuclidean.symm y)) := by
    filter_upwards [hT.2.2.2.1] with y hy
    intro hyΩ
    exact (hy (hΩd hyΩ)).trans (congrArg (fun z => localL2
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g)
      (b j) z (chartInverse (I := I) (a j) y)) hfaithful)
  refine ⟨a j,b j,Ω,w,Metric.isOpen_ball,hp,hΩtarget,hchartbase,hw.continuousOn,hwAE,?_⟩
  apply hUCP positiveSpinors x r hr (coordinateGram (C := C) g q (a j) (b j))
    K hK ell hell upper hupper
  · intro i k y hy
    exact (contDiffAt_coordinateGram g q (geometricForms (C := C) g q hm hq)
      (geometricForms_regularity (C := C) g q hm hq) (a j) (b j) (hΩd hy).1 i k).contDiffWithinAt
  · intro y _ i k
    exact coordinateGram_symmetric g q (a j) (b j) y i k
  · intro y hy
    exact hgram y (Metric.ball_subset_closedBall hy)
  · exact hw
  · intro y hy
    exact hineq y (Metric.ball_subset_closedBall hy)

/-- Conditional actual negative original-H1 zero propagation. Only the ordinary local analytic UCP contract is assumed. -/
theorem negative_kernel_eq_zero_of_local_UCP
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [CompactSpace M] [PreconnectedSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0)
    (hUCP : OrdinaryScalarPrincipalUCP4)
    (bzero : M) {Szero : Set M} (hSzero : IsOpen Szero) (hne : Szero.Nonempty)
    (hbase : Szero ⊆ C.baseSet (C.indexAt bzero))
    (hzero : (localL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (riemannianVolumeMeasure I M g) bzero
      (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb u) : M → negativeSpinors)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict Szero] 0) : u = 0 := by
  apply HermitianSectionH1.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g ρ a b ha hb
  rw [map_zero]
  apply eq_zero_of_chart_continuation (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I g _ bzero hSzero hne hbase hzero
  intro p
  have hlocal := exists_negative_weak_kernel_system_neighborhood
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu
  obtain ⟨j,ξ,η,hgeo,hdata⟩ := hlocal
  obtain ⟨v,hv,_,f,α,s,o,hraw,U,hU,hT,_,_,_,hbound⟩ := hdata.2
  obtain ⟨K,hK,r,hr,ell,hell,upper,hupper,_,hsub,hgram,hineq⟩ := hbound
  let x : EuStd := toEuclidean (extChartAt I (a j) p)
  let Ω : Set EuStd := Metric.ball x r
  let w : EuStd → negativeSpinors := fun y =>
    (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y
  have hΩd : Ω ⊆ nonzeroCutoffDomain (C := C) (χ := ((ξ * ρ j) : M → ℝ)) (a j) (b j) :=
    fun _ hy => hsub (Metric.ball_subset_closedBall hy)
  have hΩtarget : Ω ⊆ chartTargetEuclid (I := I) (a j) := by
    intro y hy
    rcases (hΩd hy).1 with ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  have hp : p ∈ inverseChartImage I (a j) Ω := by
    have hpa := hgeo.2.2.2.2.2.2.1 (subset_tsupport _ hgeo.2.2.2.2.2.1)
    refine ⟨x,Metric.mem_ball_self hr,?_⟩
    change (extChartAt I (a j)).symm (toEuclidean.symm (toEuclidean (extChartAt I (a j) p))) = p
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I (a j)).left_inv
      (by simpa only [extChartAt_source_eq_chartAt_source] using hpa)
  have hchartbase : inverseChartImage I (a j) Ω ⊆ C.baseSet (C.indexAt (b j)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((mem_chartCoefficientDomain (C := C) (a j) (b j) y).mp (hΩd hy).1).2
  have hw : ContDiffOn ℝ 2 w Ω := hT.2.2.1.mono hΩd
  have hfaithful : HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb v = HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb u := by
    exact congrArg (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) hv
  have hwAE : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
      w y = localL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g) (b j)
        (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb u) ((extChartAt I (a j)).symm (toEuclidean.symm y)) := by
    filter_upwards [hT.2.2.2.1] with y hy
    intro hyΩ
    exact (hy (hΩd hyΩ)).trans (congrArg (fun z => localL2
      (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g)
      (b j) z (chartInverse (I := I) (a j) y)) hfaithful)
  refine ⟨a j,b j,Ω,w,Metric.isOpen_ball,hp,hΩtarget,hchartbase,hw.continuousOn,hwAE,?_⟩
  apply hUCP negativeSpinors x r hr (coordinateGram (C := C) g q (a j) (b j))
    K hK ell hell upper hupper
  · intro i k y hy
    exact (contDiffAt_coordinateGram g q (geometricForms (C := C) g q hm hq)
      (geometricForms_regularity (C := C) g q hm hq) (a j) (b j) (hΩd hy).1 i k).contDiffWithinAt
  · intro y _ i k
    exact coordinateGram_symmetric g q (a j) (b j) y i k
  · intro y hy
    exact hgram y (Metric.ball_subset_closedBall hy)
  · exact hw
  · intro y hy
    exact hineq y (Metric.ball_subset_closedBall hy)

end IndexTheory.Index.Spin4.ConditionalKernelGlobalZero4
