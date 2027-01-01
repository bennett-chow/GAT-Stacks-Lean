import IndexTheory.Index.GeometricKernelSquare4
import IndexTheory.Index.FirstOrderRemainderBound
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.GeometricKernelBound4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4 BundleDiracComposition4 MetricComplexCotangent
open MixedFrameCutoffVariation4 MixedFrameSmoothness4
open CliffordCoordinateAlgebra4 CoordinateCliffordEllipticity4 CoordinateCometricBounds4
open CliffordSecondOrderReduction4 FirstOrderGraphMollification
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology BigOperators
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
  [I.Boundaryless]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  {κ : Type*} (Q : MetricCoframeCover g κ)

open GeometricKernelSquare4

/-- Genuine actual coefficients choose one compact coordinate ball and constants
before every C2 solution. The SAME ball carries two-sided variable Gram bounds
and the scalar second-order inequality derived from the unextended kernel. -/
theorem positive_system_bound (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (a b e : M) (α : EuStd → C4) (hα : Continuous α)
    {U : Set EuStd} (hU : IsOpen U)
    (hUM : U ⊆ mixedFrameDomain (C := C) g Q a b e)
    (hb : ContDiffOn ℝ 1 (positiveZeroth g q Q A a b e α) U)
    {x : EuStd} (hx : x ∈ U) :
    ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      IsCompact (Metric.closedBall x r) ∧ Metric.closedBall x r ⊆ U ∧
      (∀ y ∈ Metric.closedBall x r, ∀ ξ : EuStd,
        ell * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b y i j) ∧
        (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b y i j) ≤ upper * ‖ξ‖ ^ 2) ∧
      ∀ w : EuStd → positiveSpinors, ContDiffOn ℝ 2 w U →
        EqOn (fun y => WeakChartTranspose4.positiveChartExpression A g q a b
          (w ∘ toEuclidean) (toEuclidean.symm y) +
          (Complex.I / 2 : ℂ) • chiralSymbolPlus
            (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0 U →
        ∀ y ∈ Metric.closedBall x r,
          ‖∑ i, ∑ j, coordinateGram (C := C) g q a b y i j •
            fderiv ℝ (fun z => fderiv ℝ w z (EuclideanSpace.single j 1)) y
              (EuclideanSpace.single i 1)‖ ≤ k * (‖fderiv ℝ w y‖ + ‖w y‖) := by
  have hUΩ : U ⊆ chartCoefficientDomain (C := C) a b := by
    intro y hy
    have hm := (mem_mixedFrameDomain (C := C) g Q a b e y).mp (hUM hy)
    exact (mem_chartCoefficientDomain (C := C) a b y).mpr ⟨hm.1,hm.2.1⟩
  have hchart := (isOpen_chartCoefficientDomain (C := C) a b).mem_nhds (hUΩ hx)
  have hmixed := (isOpen_mixedFrameDomain (C := C) g Q a b e).mem_nhds (hUM hx)
  have hB : ContinuousAt (negativeZeroth g q Q A a b e α) x := by
    exact ((contDiffOn_negativeZerothCoefficient A g q R a b).contDiffAt hchart).continuousAt.add
      (((contDiffOn_negativeMixedField g Q q hq a b e).contDiffAt hmixed).continuousAt.clm_apply
        hα.continuousAt)
  obtain ⟨k,hk,r₁,hr₁,_,hsub₁,hbound⟩ := FirstOrderRemainderBound.exists_closedBall_bound
    (negativePrincipalCoefficient (C := C) g q a b) (negativeZeroth g q Q A a b e α)
    (positivePrincipalCoefficient (C := C) g q a b) (positiveZeroth g q Q A a b e α)
    (fun j => EuclideanSpace.single j 1)
    (fun j => ((contDiffOn_negativePrincipalCoefficient A g q R a b j).contDiffAt hchart).continuousAt)
    hB
    (fun j => ((contDiffOn_positivePrincipalCoefficient A g q R a b j).contDiffAt hchart).of_le (by simp))
    (hb.contDiffAt (hU.mem_nhds hx)) hU hx
  obtain ⟨r₂,ell,upper,hr₂,hell,hupper,_,_,hgram⟩ :=
    exists_closedBall_gram_bounds g q A R a b (hUΩ hx)
  let r := min r₁ r₂
  have h₁ : Metric.closedBall x r ⊆ Metric.closedBall x r₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : Metric.closedBall x r ⊆ Metric.closedBall x r₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨k,hk,r,lt_min hr₁ hr₂,ell,hell,upper,hupper,isCompact_closedBall x r,
    h₁.trans hsub₁,fun y hy => hgram y (h₂ hy),?_⟩
  intro w hw hker y hy
  rw [positive_kernel_square g q Q A R a b e α hU hUΩ hb hw hker y (hsub₁ (h₁ hy))]
  exact hbound y (h₁ hy) w

/-- Genuine actual coefficients choose one compact coordinate ball and constants
before every C2 solution. The SAME ball carries two-sided variable Gram bounds
and the scalar second-order inequality derived from the unextended kernel. -/
theorem negative_system_bound (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (a b e : M) (α : EuStd → C4) (hα : Continuous α)
    {U : Set EuStd} (hU : IsOpen U)
    (hUM : U ⊆ mixedFrameDomain (C := C) g Q a b e)
    (hb : ContDiffOn ℝ 1 (negativeZeroth g q Q A a b e α) U)
    {x : EuStd} (hx : x ∈ U) :
    ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      IsCompact (Metric.closedBall x r) ∧ Metric.closedBall x r ⊆ U ∧
      (∀ y ∈ Metric.closedBall x r, ∀ ξ : EuStd,
        ell * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b y i j) ∧
        (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b y i j) ≤ upper * ‖ξ‖ ^ 2) ∧
      ∀ w : EuStd → negativeSpinors, ContDiffOn ℝ 2 w U →
        EqOn (fun y => WeakChartTranspose4.negativeChartExpression A g q a b
          (w ∘ toEuclidean) (toEuclidean.symm y) +
          (Complex.I / 2 : ℂ) • chiralSymbolMinus
            (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0 U →
        ∀ y ∈ Metric.closedBall x r,
          ‖∑ i, ∑ j, coordinateGram (C := C) g q a b y i j •
            fderiv ℝ (fun z => fderiv ℝ w z (EuclideanSpace.single j 1)) y
              (EuclideanSpace.single i 1)‖ ≤ k * (‖fderiv ℝ w y‖ + ‖w y‖) := by
  have hUΩ : U ⊆ chartCoefficientDomain (C := C) a b := by
    intro y hy
    have hm := (mem_mixedFrameDomain (C := C) g Q a b e y).mp (hUM hy)
    exact (mem_chartCoefficientDomain (C := C) a b y).mpr ⟨hm.1,hm.2.1⟩
  have hchart := (isOpen_chartCoefficientDomain (C := C) a b).mem_nhds (hUΩ hx)
  have hmixed := (isOpen_mixedFrameDomain (C := C) g Q a b e).mem_nhds (hUM hx)
  have hB : ContinuousAt (positiveZeroth g q Q A a b e α) x := by
    exact ((contDiffOn_positiveZerothCoefficient A g q R a b).contDiffAt hchart).continuousAt.add
      (((contDiffOn_positiveMixedField g Q q hq a b e).contDiffAt hmixed).continuousAt.clm_apply
        hα.continuousAt)
  obtain ⟨k,hk,r₁,hr₁,_,hsub₁,hbound⟩ := FirstOrderRemainderBound.exists_closedBall_bound
    (positivePrincipalCoefficient (C := C) g q a b) (positiveZeroth g q Q A a b e α)
    (negativePrincipalCoefficient (C := C) g q a b) (negativeZeroth g q Q A a b e α)
    (fun j => EuclideanSpace.single j 1)
    (fun j => ((contDiffOn_positivePrincipalCoefficient A g q R a b j).contDiffAt hchart).continuousAt)
    hB
    (fun j => ((contDiffOn_negativePrincipalCoefficient A g q R a b j).contDiffAt hchart).of_le (by simp))
    (hb.contDiffAt (hU.mem_nhds hx)) hU hx
  obtain ⟨r₂,ell,upper,hr₂,hell,hupper,_,_,hgram⟩ :=
    exists_closedBall_gram_bounds g q A R a b (hUΩ hx)
  let r := min r₁ r₂
  have h₁ : Metric.closedBall x r ⊆ Metric.closedBall x r₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : Metric.closedBall x r ⊆ Metric.closedBall x r₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨k,hk,r,lt_min hr₁ hr₂,ell,hell,upper,hupper,isCompact_closedBall x r,
    h₁.trans hsub₁,fun y hy => hgram y (h₂ hy),?_⟩
  intro w hw hker y hy
  rw [negative_kernel_square g q Q A R a b e α hU hUΩ hb hw hker y (hsub₁ (h₁ hy))]
  exact hbound y (h₁ hy) w

end IndexTheory.Index.Spin4.GeometricKernelBound4

set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelGeometricBound4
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

open CutoffReciprocal4 CutoffSymbolChart4 GeometricKernelSquare4
open DifferentialGeometry.Analysis.Sobolev.Chart

open GeometricKernelBound4
private theorem map_cutoffs {J X Y : Type*} {P : J → X → Y → Prop}
    {T T' : ∀ j x y, P j x y → Prop}
    (h : ∃ j x y, ∃ hp : P j x y, T j x y hp)
    (ht : ∀ j x y (hp : P j x y), T j x y hp → T' j x y hp) :
    ∃ j x y, ∃ hp : P j x y, T' j x y hp := by
  obtain ⟨j,x,y,hp,hT⟩ := h
  exact ⟨j,x,y,hp,ht j x y hp hT⟩

private theorem specialize_bound {W : Type*}
    {P1 P2 : ℝ → Prop} {P3 : ℝ → ℝ → ℝ → Prop}
    {R S : W → Prop} {T : ℝ → ℝ → W → Prop}
    (h : ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ ∀ w, R w → S w → T k r w)
    (w : W) (hr : R w) (hs : S w) :
    ∃ k ≥ 0, ∃ r > 0, ∃ ell > 0, ∃ upper > 0,
      P1 r ∧ P2 r ∧ P3 r ell upper ∧ T k r w := by
  obtain ⟨k,hk,r,hr',ell,hell,upper,hu,h1,h2,h3,hb⟩ := h
  exact ⟨k,hk,r,hr',ell,hell,upper,hu,h1,h2,h3,hb w hr hs⟩

private theorem enrich_kernel {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop} {Z Z' : A → Prop}
    {Square Bound : F → A → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U,
      L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a ∧ Square f a)
    (hs : ∀ v f a s o, R v f a s o → ∀ U,
      L v f a s o U → T v f a s o U → Z a → Z' a → Square f a → Bound f a) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U,
      L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a ∧ Square f a ∧ Bound f a := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz',hsq⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz',hsq,hs v f a s o hr U hU ht hz hz' hsq⟩

/-- The original-H1 kernel constructs its SAME faithful H5 lift and entire
uncut C1/C2/AE witness tuple, now with one compact coordinate ball carrying both
uniform variable Gram bounds and the derived scalar-system inequality for the
SAME reciprocal spinor. Constants may depend on this chosen coefficient witness;
no uniformity across separately chosen kernel witnesses is asserted. -/
abbrev exists_positive_weak_kernel_system_neighborhood
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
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
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.positiveH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  map_cutoffs
    (KernelGeometricSquare4.exists_positive_weak_kernel_square_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η hgeo hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f α _ _ hall U hU hT hZ _ _ => by
        let hχQ := hgeo.2.2.2.2.2.2.2.2.1
        let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
        let hχK := hcompact.choose_spec.2.2
        have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q
          (a j) (b j) p hχQ hχK hU.2.1
        have hbound := positive_system_bound g q Q
          (geometricForms (C := C) g q hm hq)
          (geometricForms_regularity (C := C) g q hm hq) hq
          (a j) (b j) p α hall.1.2.1 hT.1 (fun _ hy => (hsub hy).2)
          ((show ContDiffOn ℝ 1 (positiveZeroth g q Q
            (geometricForms (C := C) g q hm hq) (a j) (b j) p α)
            (mixedFrameDomain (C := C) g Q (a j) (b j) p) from hZ.2.2.2.2).mono
              (fun _ hy => (hsub hy).2))
          (mem_of_mem_nhds hdata.1)
        exact specialize_bound hbound
          (fun y => (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y)
          hT.2.2.1 hT.2.2.2.2))

/-- The original-H1 kernel constructs its SAME faithful H5 lift and entire
uncut C1/C2/AE witness tuple, now with one compact coordinate ball carrying both
uniform variable Gram bounds and the derived scalar-system inequality for the
SAME reciprocal spinor. Constants may depend on this chosen coefficient witness;
no uniformity across separately chosen kernel witnesses is asserted. -/
abbrev exists_negative_weak_kernel_system_neighborhood
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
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
    {κ : Type*} (Q : MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (θ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (θ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (θ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (p : M)
    (β : realH4Subspace Q θ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : RoughH1DiracFamily4.negativeH1Dirac Q θ a₀ b₀ ha₀ hb₀
      q hm hq ρ a b ha hb (realToH3 Q θ a₀ b₀ ha₀ hb₀ β) u = 0) :=
  map_cutoffs
    (KernelGeometricSquare4.exists_negative_weak_kernel_square_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η hgeo hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f α _ _ hall U hU hT hZ _ _ => by
        let hχQ := hgeo.2.2.2.2.2.2.2.2.1
        let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
        let hχK := hcompact.choose_spec.2.2
        have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q
          (a j) (b j) p hχQ hχK hU.2.1
        have hbound := negative_system_bound g q Q
          (geometricForms (C := C) g q hm hq)
          (geometricForms_regularity (C := C) g q hm hq) hq
          (a j) (b j) p α hall.1.2.1 hT.1 (fun _ hy => (hsub hy).2)
          ((show ContDiffOn ℝ 1 (negativeZeroth g q Q
            (geometricForms (C := C) g q hm hq) (a j) (b j) p α)
            (mixedFrameDomain (C := C) g Q (a j) (b j) p) from hZ.2.2.2.2).mono
              (fun _ hy => (hsub hy).2))
          (mem_of_mem_nhds hdata.1)
        exact specialize_bound hbound
          (fun y => (((ξ * ρ j) : M → ℝ) (chartInverse (I := I) (a j) y))⁻¹ • f y)
          hT.2.2.1 hT.2.2.2.2))

end IndexTheory.Index.Spin4.KernelGeometricBound4
#lint- only unusedArguments simpNF synTaut
