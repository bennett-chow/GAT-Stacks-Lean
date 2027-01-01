import IndexTheory.Index.KernelUncutC1Neighborhood4
import IndexTheory.Index.CoordinateCometricBounds4
import IndexTheory.Index.CliffordSecondOrderReduction4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.GeometricKernelSquare4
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

/-- The original positive reference zeroth coefficient plus the literal i/2
mixed-frame determinant potential of the SAME coefficient chart. -/
def positiveZeroth (A : SpinCConnectionForms4 C) (a b e : M) (α : EuStd → C4)
    (y : EuStd) : positiveSpinors →L[ℝ] negativeSpinors :=
  positiveZerothCoefficient A g q a b y + positiveMixedField (C := C) g Q q a b e y (α y)

/-- The original negative reference zeroth coefficient plus the literal i/2
mixed-frame determinant potential of the SAME coefficient chart. -/
def negativeZeroth (A : SpinCConnectionForms4 C) (a b e : M) (α : EuStd → C4)
    (y : EuStd) : negativeSpinors →L[ℝ] positiveSpinors :=
  negativeZerothCoefficient A g q a b y + negativeMixedField (C := C) g Q q a b e y (α y)

/-- Squaring the actual positive unextended kernel equation gives the variable
metric Gram Hessian and the literal five lower-order terms. No squared equation
or desired remainder estimate is assumed. -/
theorem positive_kernel_square (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b e : M) (α : EuStd → C4)
    {U : Set EuStd} (hU : IsOpen U)
    (hUΩ : U ⊆ chartCoefficientDomain (C := C) a b)
    (hb : ContDiffOn ℝ 1 (positiveZeroth g q Q A a b e α) U)
    {w : EuStd → positiveSpinors} (hw : ContDiffOn ℝ 2 w U)
    (hker : EqOn (fun y => WeakChartTranspose4.positiveChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      (Complex.I / 2 : ℂ) • chiralSymbolPlus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0 U) :
    ∀ x ∈ U,
      (∑ i, ∑ j, coordinateGram (C := C) g q a b x i j •
        fderiv ℝ (fun z => fderiv ℝ w z (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) =
      lowerRemainder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZeroth g q Q A a b e α)
        (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZeroth g q Q A a b e α)
        (fun j => EuclideanSpace.single j 1) w x := by
  intro x hx
  let c := fun j z => coordinateCovector (C := C) g q a b z (EuclideanSpace.single j 1)
  have hp : positivePrincipalCoefficient (C := C) g q a b =
      fun j z => BundleCliffordCompatibility4.positiveCliffordAction (c j z) := by
    funext j z
    exact positivePrincipal_eq_coordinate g q a b z j
  have hn : negativePrincipalCoefficient (C := C) g q a b =
      fun j z => BundleCliffordCompatibility4.negativeCliffordAction (c j z) := by
    funext j z
    exact negativePrincipal_eq_coordinate g q a b z j
  have hc : ∀ j, ContDiffAt ℝ 1 (c j) x := by
    intro j
    exact ((contDiffAt_coordinateCovector g q A R a b (hUΩ hx)).clm_apply
      contDiffAt_const).of_le (by simp)
  have hzero : ∀ᶠ y in 𝓝 x,
      firstOrder (fun j z => BundleCliffordCompatibility4.positiveCliffordAction (c j z))
        (positiveZeroth g q Q A a b e α) (fun j => EuclideanSpace.single j 1) w y = 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := hker hy
    change WeakChartTranspose4.positiveChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      positiveMixedField (C := C) g Q q a b e y (α y) (w y) = 0 at h
    rw [positiveChartExpression_eq_coefficients A g q a b w (hUΩ hy)] at h
    simpa only [firstOrder, positiveZeroth, add_apply, hp, add_assoc] using h
  have hs := positive_kernel_reduction c (fun j => EuclideanSpace.single j 1)
    (positiveZeroth g q Q A a b e α) (negativeZeroth g q Q A a b e α)
    hc ((hb x hx).contDiffAt (hU.mem_nhds hx))
    ((hw x hx).contDiffAt (hU.mem_nhds hx)) hzero
  simpa only [coordinateGram, hp, hn] using hs

/-- The same actual construction for the negative kernel, with the original
positive opposite operator and the unchanged normalized potential. -/
theorem negative_kernel_square (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b e : M) (α : EuStd → C4)
    {U : Set EuStd} (hU : IsOpen U)
    (hUΩ : U ⊆ chartCoefficientDomain (C := C) a b)
    (hb : ContDiffOn ℝ 1 (negativeZeroth g q Q A a b e α) U)
    {w : EuStd → negativeSpinors} (hw : ContDiffOn ℝ 2 w U)
    (hker : EqOn (fun y => WeakChartTranspose4.negativeChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      (Complex.I / 2 : ℂ) • chiralSymbolMinus
        (chartMixedCovector (C := C) g Q q a b e y (α y)) (w y)) 0 U) :
    ∀ x ∈ U,
      (∑ i, ∑ j, coordinateGram (C := C) g q a b x i j •
        fderiv ℝ (fun z => fderiv ℝ w z (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) =
      lowerRemainder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZeroth g q Q A a b e α)
        (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZeroth g q Q A a b e α)
        (fun j => EuclideanSpace.single j 1) w x := by
  intro x hx
  let c := fun j z => coordinateCovector (C := C) g q a b z (EuclideanSpace.single j 1)
  have hp : positivePrincipalCoefficient (C := C) g q a b =
      fun j z => BundleCliffordCompatibility4.positiveCliffordAction (c j z) := by
    funext j z
    exact positivePrincipal_eq_coordinate g q a b z j
  have hn : negativePrincipalCoefficient (C := C) g q a b =
      fun j z => BundleCliffordCompatibility4.negativeCliffordAction (c j z) := by
    funext j z
    exact negativePrincipal_eq_coordinate g q a b z j
  have hc : ∀ j, ContDiffAt ℝ 1 (c j) x := by
    intro j
    exact ((contDiffAt_coordinateCovector g q A R a b (hUΩ hx)).clm_apply
      contDiffAt_const).of_le (by simp)
  have hzero : ∀ᶠ y in 𝓝 x,
      firstOrder (fun j z => BundleCliffordCompatibility4.negativeCliffordAction (c j z))
        (negativeZeroth g q Q A a b e α) (fun j => EuclideanSpace.single j 1) w y = 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := hker hy
    change WeakChartTranspose4.negativeChartExpression A g q a b
      (w ∘ toEuclidean) (toEuclidean.symm y) +
      negativeMixedField (C := C) g Q q a b e y (α y) (w y) = 0 at h
    rw [negativeChartExpression_eq_coefficients A g q a b w (hUΩ hy)] at h
    simpa only [firstOrder, negativeZeroth, add_apply, hn, add_assoc] using h
  have hs := negative_kernel_reduction c (fun j => EuclideanSpace.single j 1)
    (negativeZeroth g q Q A a b e α) (positiveZeroth g q Q A a b e α)
    hc ((hb x hx).contDiffAt (hU.mem_nhds hx))
    ((hw x hx).contDiffAt (hU.mem_nhds hx)) hzero
  simpa only [coordinateGram, hp, hn] using hs

end IndexTheory.Index.Spin4.GeometricKernelSquare4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.KernelGeometricSquare4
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

private theorem map_cutoffs {J X Y : Type*} {P : J → X → Y → Prop}
    {T T' : ∀ j x y, P j x y → Prop}
    (h : ∃ j x y, ∃ hp : P j x y, T j x y hp)
    (ht : ∀ j x y (hp : P j x y), T j x y hp → T' j x y hp) :
    ∃ j x y, ∃ hp : P j x y, T' j x y hp := by
  obtain ⟨j,x,y,hp,hT⟩ := h
  exact ⟨j,x,y,hp,ht j x y hp hT⟩

private theorem enrich_kernel {V F A S O E : Type*}
    {P Q : V → Prop} {R : V → F → A → S → O → Prop}
    {L T : V → F → A → S → O → Set E → Prop} {Z Z' : A → Prop}
    {Square : F → A → Prop}
    (h : ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U, L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a)
    (hs : ∀ v f a s o, R v f a s o → ∀ U,
      L v f a s o U → T v f a s o U → Z a → Z' a → Square f a) :
    ∃ v, P v ∧ Q v ∧ ∃ f a s o, R v f a s o ∧ ∃ U,
      L v f a s o U ∧ T v f a s o U ∧ Z a ∧ Z' a ∧ Square f a := by
  obtain ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz'⟩ := h
  exact ⟨v,hp,hq,f,a,s,o,hr,U,hU,ht,hz,hz',hs v f a s o hr U hU ht hz hz'⟩

/-- The actual original-H1 kernel supplies the SAME faithful H5 lift,
constructed nonzero-cutoff neighborhood and all original coefficient/spinor AE
witnesses, now enriched by the exact scalar second-order equation for its SAME
reciprocal representative. No lift, C1, C2 or squared-equation premise is added. -/
abbrev exists_positive_weak_kernel_square_neighborhood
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
    (KernelUncutC1Neighborhood4.exists_positive_weak_kernel_uncut_C1_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η hgeo hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f α _ _ _ U hU hT hZ _ => by
        let hχQ := hgeo.2.2.2.2.2.2.2.2.1
        let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
        let hχK := hcompact.choose_spec.2.2
        have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q
          (a j) (b j) p hχQ hχK hU.2.1
        exact positive_kernel_square g q Q
          (geometricForms (C := C) g q hm hq)
          (geometricForms_regularity (C := C) g q hm hq)
          (a j) (b j) p α hT.1 (fun _ hy => hy.1)
          ((show ContDiffOn ℝ 1 (positiveZeroth g q Q
            (geometricForms (C := C) g q hm hq) (a j) (b j) p α)
            (mixedFrameDomain (C := C) g Q (a j) (b j) p) from hZ.2.2.2.2).mono
              (fun _ hy => (hsub hy).2))
          hT.2.2.1 hT.2.2.2.2))

/-- The actual original-H1 kernel supplies the SAME faithful H5 lift,
constructed nonzero-cutoff neighborhood and all original coefficient/spinor AE
witnesses, now enriched by the exact scalar second-order equation for its SAME
reciprocal representative. No lift, C1, C2 or squared-equation premise is added. -/
abbrev exists_negative_weak_kernel_square_neighborhood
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
    (KernelUncutC1Neighborhood4.exists_negative_weak_kernel_uncut_C1_neighborhood
      g q hm hq ρ a b ha hb Q θ a₀ b₀ ha₀ hb₀ p β u hu)
    (fun j ξ η hgeo hdata => And.intro hdata.1 <|
      enrich_kernel hdata.2 (fun _ f α _ _ _ U hU hT hZ _ => by
        let hχQ := hgeo.2.2.2.2.2.2.2.2.1
        let hcompact := hgeo.2.2.2.2.2.2.2.2.2.2.2.2.2
        let hχK := hcompact.choose_spec.2.2
        have hsub := nonzeroCutoffDomain_subset_buffer (C := C) g Q
          (a j) (b j) p hχQ hχK hU.2.1
        exact negative_kernel_square g q Q
          (geometricForms (C := C) g q hm hq)
          (geometricForms_regularity (C := C) g q hm hq)
          (a j) (b j) p α hT.1 (fun _ hy => hy.1)
          ((show ContDiffOn ℝ 1 (negativeZeroth g q Q
            (geometricForms (C := C) g q hm hq) (a j) (b j) p α)
            (mixedFrameDomain (C := C) g Q (a j) (b j) p) from hZ.2.2.2.2).mono
              (fun _ hy => (hsub hy).2))
          hT.2.2.1 hT.2.2.2.2))

end IndexTheory.Index.Spin4.KernelGeometricSquare4
#lint- only unusedArguments simpNF synTaut
