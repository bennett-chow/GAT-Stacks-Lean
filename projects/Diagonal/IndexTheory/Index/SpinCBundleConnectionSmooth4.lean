import IndexTheory.Index.SpinCBundleDiracComposition4
import DifferentialGeometry.Geometry.Connection.Hessian

/-!
# Smooth covariant derivatives on the actual chiral bundles

Finite smooth frame evaluations reconstruct the actual cotangent Hom section.
The fixed-chart formula then proves smoothness of each chiral covariant
derivative on its original bundle carrier. The standard smooth connection
class supplies the regularity needed by the intrinsic covariant Hessian.
-/

namespace IndexTheory.Index.Spin4.BundleConnectionSmooth4.Helpers
noncomputable section
open Bundle Filter Set
open DifferentialGeometry
open scoped Manifold ContDiff Topology

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace G V)] [FiberBundle G V] [VectorBundle ℝ G V]
  [ContMDiffVectorBundle ∞ G V I] [IsContMDiffRiemannianBundle I ∞ G V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ : Type*} [Fintype κ]

theorem contMDiffAt_hom_of_orthonormalFrame
    (b : OrthonormalBasis κ ℝ G) (q : ∀ y, V y ≃ₗᵢ[ℝ] G)
    (L : ∀ y, V y →L[ℝ] F) {x : M}
    (hq : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, G)) ∞
      (fun y => (⟨y, (q y).symm (b a)⟩ : TotalSpace G V)) x)
    (hL : ∀ a, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => L y ((q y).symm (b a))) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, G →L[ℝ] F)) ∞
      (fun y => (⟨y, L y⟩ : TotalSpace (G →L[ℝ] F)
        (fun y => V y →L[ℝ] Bundle.Trivial M F y))) x := by
  classical
  have happly {X : ∀ y, V y}
      (hX : ContMDiffAt I (I.prod 𝓘(ℝ, G)) ∞
        (fun y => (⟨y, X y⟩ : TotalSpace G V)) x) :
      ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => L y (X y)) x := by
    have hs : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => ∑ a,
        inner ℝ ((q y).symm (b a)) (X y) • L y ((q y).symm (b a))) x := by
      apply ContMDiffAt.sum
      intro a _
      exact ((hq a).inner_bundle hX).smul (hL a)
    convert hs using 1
    ext y
    have hv : X y = ∑ a, inner ℝ ((q y).symm (b a)) (X y) • (q y).symm (b a) := by
      calc
        X y = (q y).symm (q y (X y)) := ((q y).symm_apply_apply _).symm
        _ = ∑ a, b.repr (q y (X y)) a • (q y).symm (b a) := by
          conv_lhs => rw [← b.sum_repr (q y (X y))]
          simp only [map_sum, map_smul]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [b.repr_apply_apply]
          congr 1
          simpa only [LinearIsometryEquiv.apply_symm_apply] using
            (q y).inner_map_map ((q y).symm (b a)) (X y)
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  let e := trivializationAt G V x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt G V x
  have hv : ContMDiffAt I (I.prod 𝓘(ℝ, G)) ∞
      (fun y => (⟨y, v⟩ : TotalSpace G (Bundle.Trivial M G))) x := by
    apply (contMDiffAt_section (F := G) (E := Bundle.Trivial M G) x).mpr
    exact contMDiffAt_const
  have hX := (e.contMDiffAt_symmL (IB := I) (n := ∞) he).clm_bundle_apply hv
  have h := happly hX
  convert h using 1
  ext y
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

end General

section Metric
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local smoothness of the four actual frame sections and their one-form
evaluations implies smoothness in the original cotangent Hom bundle. -/
theorem contMDiffAt_cotangent_of_metricFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (L : ∀ y, TangentSpace I y →L[ℝ] F) {x : M}
    (hq : ∀ a : Fin 4, ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
        TangentBundle I M)) x)
    (hL : ∀ a : Fin 4, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y =>
      L y (((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] F)) ∞
      (fun y => (⟨y, L y⟩ : TotalSpace (E4 →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M F y))) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  have hsymm (y : M) (u : E4) :
      (q y).symm u = ((q y).toContinuousLinearEquiv g).symm u := rfl
  apply @contMDiffAt_hom_of_orthonormalFrame E4 _ _ H _ I M _ _ E4 _ _ _
    (TangentSpace I) (metricTangentNormedAddCommGroup g) (metricTangentInnerProductSpace g)
    _ _ _ _ _ F _ _ (Fin 4) _ (EuclideanSpace.basisFun (Fin 4) ℝ) q L x
  · intro a
    simpa only [EuclideanSpace.basisFun_apply, hsymm] using hq a
  · intro a
    simpa only [EuclideanSpace.basisFun_apply, hsymm] using hL a

end Metric
end
end IndexTheory.Index.Spin4.BundleConnectionSmooth4.Helpers

namespace IndexTheory.Index.Spin4.BundleConnectionSmooth4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

section Derivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a smooth model-fiber function is smooth in the genuine
cotangent Hom bundle, with no globally chosen tangent frame. -/
theorem contMDiffAt_mvfderiv_hom {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, mvfderiv I f y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M F y))) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hf.mfderiv_const (m := ∞) (by simp)
  convert h using 1
  ext y v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

end Derivative

section Core
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  [∀ x, IsTopologicalAddGroup (Z.Fiber x)] [∀ x, ContinuousSMul ℝ (Z.Fiber x)]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth finite-frame evaluations of the actual connection coefficients
imply full Hom-valued smoothness of the descended covariant derivative. -/
theorem contMDiff_coreChartCovariantDerivative
    (B : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (hBoverlap : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ X : TangentSpace I x,
      mvfderiv I (Z.coordChange i j) x X + (B j x X).comp (Z.coordChange i j x) =
        (Z.coordChange i j x).comp (B i x X))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hframe : ∀ i, ∀ a : Fin 4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
        TangentBundle I M)) (Z.baseSet i))
    (hB : ∀ i, ∀ a : Fin 4, ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun y => B i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
      (Z.baseSet i))
    {s : ∀ x, Z.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace F Z.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] F)) ∞
      (fun y => (⟨y, coreChartCovariantDerivative Z B s y⟩ : TotalSpace (E4 →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] Z.Fiber y))) := by
  intro x
  let i := Z.indexAt x
  have hx : x ∈ Z.baseSet i := Z.mem_baseSet_at x
  have hnhds := (Z.isOpen_baseSet i).mem_nhds hx
  let : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, F) ∞ (coreChartCoordinates Z i s) x :=
    ((Z.localTriv i).contMDiffAt_section_iff hx).mp hs.contMDiffAt
  have hd := contMDiffAt_mvfderiv_hom hscoord
  have hcoeff : ContMDiffAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] F)) ∞
      (fun y => (⟨y, (B i y).flip (coreChartCoordinates Z i s y)⟩ :
        TotalSpace (E4 →L[ℝ] F)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M F y))) x := by
    apply Helpers.contMDiffAt_cotangent_of_metricFrame g (q i)
    · intro a
      exact (hframe i a).contMDiffAt hnhds
    · intro a
      exact ((hB i a).contMDiffAt hnhds).clm_apply hscoord
  have hsum := hd.add_section hcoeff
  rw [contMDiffAt_hom_bundle] at hsum ⊢
  refine ⟨contMDiffAt_id, hsum.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [hnhds] with y hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [Z.trivializationAt_continuousLinearMapAt hy]
  have hf := coreChartCovariantDerivative_localFormula Z B hBoverlap
    ((hs y).mdifferentiableAt (by simp)) i hy
    ((trivializationAt E4 (TangentSpace I) x).symmL ℝ y v)
  convert hf using 1
  rfl

end Core


section Chiral
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)

private instance positiveRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup positiveSpinors)

private instance negativeRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup negativeSpinors)

private instance positiveRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ positiveSpinors)

private instance negativeRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ negativeSpinors)

include R

/-- Smooth positive sections have smooth covariant derivatives in the actual
cotangent Hom bundle of the original positive chiral bundle. -/
theorem contMDiff_positiveCovariantDerivative
    {s : ∀ x, C.positiveCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, A.positiveCovariantDerivative s y⟩ : TotalSpace (E4 →L[ℝ] positiveSpinors)
        (fun y => TangentSpace I y →L[ℝ] C.positiveCore.Fiber y))) :=
  contMDiff_coreChartCovariantDerivative C.positiveRealCore A.positiveForm
    A.positiveForm_overlap g q R.frame_smooth R.positiveForm_smooth hs

/-- The same actual Hom-valued regularity for negative chiral sections. -/
theorem contMDiff_negativeCovariantDerivative
    {s : ∀ x, C.negativeCore.Fiber x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, A.negativeCovariantDerivative s y⟩ : TotalSpace (E4 →L[ℝ] negativeSpinors)
        (fun y => TangentSpace I y →L[ℝ] C.negativeCore.Fiber y))) :=
  contMDiff_coreChartCovariantDerivative C.negativeRealCore A.negativeForm
    A.negativeForm_overlap g q R.frame_smooth R.negativeForm_smooth hs

/-- The positive connection satisfies the standard smooth connection class;
this is stronger than regularity of four chosen evaluations or of Dirac. -/
theorem positiveCovariantDerivative_contMDiff :
    A.positiveCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_positiveCovariantDerivative A g q R (by simpa using hs)

theorem negativeCovariantDerivative_contMDiff :
    A.negativeCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  exact contMDiff_negativeCovariantDerivative A g q R (by simpa using hs)


/-- The intrinsic positive Hessian has its genuine iterated-derivative
formula. Actual Hom differentiability follows from the proved smooth
connection theorem, so the induced Hom connection's fallback is not used. -/
theorem positiveCovariantDerivative_hessian_apply [T2Space M]
    {s : ∀ x, C.positiveCore.Fiber x} {Y : ∀ x, TangentSpace I x} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    A.positiveCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x X (Y x) =
      A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative s y (Y y)) x X -
        A.positiveCovariantDerivative s x (DifferentialGeometry.Geometry.Connection.LeviCivita g Y x X) := by
  let : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
  exact A.positiveCovariantDerivative.hessian_apply_of_contMDiffAt
    (positiveCovariantDerivative_contMDiff A g q R) (DifferentialGeometry.Geometry.Connection.LeviCivita g) hs hY X

/-- The corresponding intrinsic Hessian formula in the original negative
chiral fibers, with the same Levi-Civita tangent correction. -/
theorem negativeCovariantDerivative_hessian_apply [T2Space M]
    {s : ∀ x, C.negativeCore.Fiber x} {Y : ∀ x, TangentSpace I x} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (hY : MDifferentiableAt I I.tangent (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    A.negativeCovariantDerivative.hessian (DifferentialGeometry.Geometry.Connection.LeviCivita g) s x X (Y x) =
      A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative s y (Y y)) x X -
        A.negativeCovariantDerivative s x (DifferentialGeometry.Geometry.Connection.LeviCivita g Y x X) := by
  let : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
  exact A.negativeCovariantDerivative.hessian_apply_of_contMDiffAt
    (negativeCovariantDerivative_contMDiff A g q R) (DifferentialGeometry.Geometry.Connection.LeviCivita g) hs hY X

end Chiral


section ConstructedGeometry
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The actually constructed Levi-Civita/determinant positive connection
is smooth; no connection regularity record is an input. -/
theorem geometricPositiveConnection_contMDiff
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) :
    (BundleDiracComposition4.geometricForms g q hmatch hq).positiveCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
  positiveCovariantDerivative_contMDiff _ g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq)

/-- The same smoothness conclusion for the constructed negative connection. -/
theorem geometricNegativeConnection_contMDiff
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) :
    (BundleDiracComposition4.geometricForms g q hmatch hq).negativeCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
  negativeCovariantDerivative_contMDiff _ g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq)

end ConstructedGeometry

end
end IndexTheory.Index.Spin4.BundleConnectionSmooth4
