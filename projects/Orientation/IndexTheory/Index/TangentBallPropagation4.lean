import IndexTheory.Index.SpinorReal4GlobalZero4
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.TangentBallPropagation
open Set Filter Metric
open scoped Topology

/-- Genuine propagation of zero neighborhoods in a proper metric domain.
Only tangent-ball continuation is assumed; relative closedness of the zero
neighborhood set is proved by a nearest-complement-point argument. -/
theorem eqOn_zero_of_tangent_ball_continuation
    {E F : Type*} [MetricSpace E] [ProperSpace E] [Zero F]
    {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (w : E → F)
    (hlocal : ∀ z p : E, z ≠ p → closedBall z (dist p z) ⊆ Ω →
      EqOn w 0 (ball z (dist p z)) → ∃ δ > 0, EqOn w 0 (ball p δ))
    {T : Set E} (hT : IsOpen T) (hne : T.Nonempty) (hTΩ : T ⊆ Ω)
    (hzero : EqOn w 0 T) : EqOn w 0 Ω := by
  let Z : Set E := {x | ∀ᶠ y in 𝓝 x, w y = 0}
  have hZ : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hseed : (Ω ∩ Z).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    refine ⟨x,hTΩ hx,?_⟩
    change ∀ᶠ y in 𝓝 x, w y = 0
    filter_upwards [hT.mem_nhds hx] with y hy
    exact hzero hy
  have hclosed : closure Z ∩ Ω ⊆ Z := by
    intro p hp
    by_contra hpZ
    obtain ⟨δ,hδ,hδΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp.2)
    obtain ⟨z,hz,hpz⟩ := Metric.mem_closure_iff.mp hp.1 (δ/4) (by linarith)
    obtain ⟨q,hq,hmin⟩ := hZ.isClosed_compl.exists_infDist_eq_dist ⟨p,hpZ⟩ z
    have hzq : z ≠ q := by
      intro he
      exact hq (he ▸ hz)
    have hdist : dist q z ≤ dist p z := by
      rw [dist_comm q z, ← hmin, dist_comm p z]
      exact infDist_le_dist_of_mem (x := z) (s := Zᶜ) (y := p) hpZ
    have hball : closedBall z (dist q z) ⊆ Ω := by
      intro y hy
      apply hδΩ
      change dist y p < δ
      have hyz : dist y z ≤ dist q z := hy
      have hzpd : dist z p < δ/4 := by simpa only [dist_comm] using hpz
      have htri := dist_triangle y z p
      have hdpz : dist p z = dist z p := dist_comm _ _
      linarith
    have hzball : EqOn w 0 (ball z (dist q z)) := by
      intro y hy
      have hyZ : y ∈ Z := by
        by_contra hny
        have hle := infDist_le_dist_of_mem (x := z) (s := Zᶜ) hny
        rw [hmin] at hle
        have hlt : dist z y < dist z q := by
          simpa only [Metric.mem_ball, dist_comm] using hy
        exact (not_lt_of_ge hle) hlt
      exact hyZ.self_of_nhds
    obtain ⟨ε,hε,hεzero⟩ := hlocal z q hzq hball hzball
    apply hq
    change ∀ᶠ y in 𝓝 q, w y = 0
    filter_upwards [Metric.ball_mem_nhds q hε] with y hy
    exact hεzero hy
  have hall := hconn.subset_of_closure_inter_subset hZ hseed hclosed
  intro x hx
  exact (hall hx).self_of_nhds

end IndexTheory.Index.TangentBallPropagation

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.TangentBallKernel4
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


open Real4ConditionalGlobalZero4

/-- Explicitly OPEN ordinary real-four scalar-principal tangent-ball analytic contract.
No manifold representative, original kernel, global propagation or UCP proof is assumed here. -/
def Real4TangentBallContinuation : Prop :=
  ∀ (x : EuStd) (r : ℝ), 0 < r →
  ∀ (G : EuStd → Fin (Module.finrank ℝ E4) → Fin (Module.finrank ℝ E4) → ℝ)
    (K : ℝ), 0 ≤ K → ∀ (ell : ℝ), 0 < ell → ∀ (upper : ℝ), 0 < upper →
    (∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (Metric.ball x r)) →
    (∀ y ∈ Metric.ball x r, ∀ i j, G y i j = G y j i) →
    (∀ y ∈ Metric.ball x r, ∀ ξ : EuStd,
      ell * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, ξ i * ξ j * G y i j) ∧
      (∑ i, ∑ j, ξ i * ξ j * G y i j) ≤ upper * ‖ξ‖ ^ 2) →
    ∀ w : EuStd → E4, ContDiffOn ℝ 2 w (Metric.ball x r) →
    (∀ y ∈ Metric.ball x r,
      ‖∑ i, ∑ j, G y i j • fderiv ℝ (fun z => fderiv ℝ w z
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)‖ ≤
          K * (‖fderiv ℝ w y‖ + ‖w y‖)) →
    ∀ z p : EuStd, z ≠ p → Metric.closedBall z (dist p z) ⊆ Metric.ball x r →
      EqOn w 0 (Metric.ball z (dist p z)) → ∃ δ > 0, EqOn w 0 (Metric.ball p δ)

/-- Tangent-ball continuation gives the existing full local UCP contract by
proved Euclidean topology. The analytic tangent-ball assertion remains a premise. -/
theorem real4_localUCP_of_tangent_ball (hTangent : Real4TangentBallContinuation) :
    Real4ScalarPrincipalLocalUCP := by
  intro x r hr G K hK ell hell upper hupper hG hsym hellip w hw hineq T hT hne hsub hz
  exact TangentBallPropagation.eqOn_zero_of_tangent_ball_continuation
    Metric.isOpen_ball (convex_ball x r).isPreconnected w
    (hTangent x r hr G K hK ell hell upper hupper hG hsym hellip w hw hineq)
    hT hne hsub hz

/-- Actual original-H1 kernel propagation with the sole ordinary tangent-ball analytic premise. -/
abbrev positive_kernel_eq_zero_of_tangent_ball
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
    (hTangent : Real4TangentBallContinuation)
    (bzero : M) {Szero : Set M} (hSzero : IsOpen Szero) (hne : Szero.Nonempty)
    (hbase : Szero ⊆ C.baseSet (C.indexAt bzero))
    (hzero : (localL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g) bzero
      (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb u) : M → positiveSpinors)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict Szero] 0) :=

  Real4ConditionalGlobalZero4.positive_kernel_eq_zero_of_real4_UCP
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ β u hu
    (real4_localUCP_of_tangent_ball hTangent) bzero hSzero hne hbase hzero

/-- Actual original-H1 kernel propagation with the sole ordinary tangent-ball analytic premise. -/
abbrev negative_kernel_eq_zero_of_tangent_ball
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
    (hTangent : Real4TangentBallContinuation)
    (bzero : M) {Szero : Set M} (hSzero : IsOpen Szero) (hne : Szero.Nonempty)
    (hbase : Szero ⊆ C.baseSet (C.indexAt bzero))
    (hzero : (localL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I (riemannianVolumeMeasure I M g) bzero
      (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb u) : M → negativeSpinors)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict Szero] 0) :=

  Real4ConditionalGlobalZero4.negative_kernel_eq_zero_of_real4_UCP
    g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ β u hu
    (real4_localUCP_of_tangent_ball hTangent) bzero hSzero hne hbase hzero

end IndexTheory.Index.Spin4.TangentBallKernel4
#lint- only unusedArguments simpNF synTaut
