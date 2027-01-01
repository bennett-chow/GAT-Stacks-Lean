import IndexTheory.Index.RoughH1DiracFamily4
import Mathlib.Analysis.Calculus.ContDiff.Comp
noncomputable section
open scoped ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
private theorem contDiff_affine_bilinear
    {B X Z Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : X →L[ℝ] Y) (J : X →L[ℝ] Z) (V : B →L[ℝ] (Z →L[ℂ] Y)) :
    ContDiff ℝ ∞ (fun p : B × X => D p.2 + V p.1 (J p.2)) := by
  let R : (Z →L[ℂ] Y) →L[ℝ] (Z →L[ℝ] Y) :=
    ContinuousLinearMap.restrictScalarsL ℂ Z Y ℝ ℝ
  exact (D.contDiff.comp contDiff_snd).add
    (((R.comp V).contDiff.comp contDiff_fst).clm_apply (J.contDiff.comp contDiff_snd))
private theorem derivative_affine_bilinear
    {B X Z Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : X →L[ℝ] Y) (J : X →L[ℝ] Z) (V : B →L[ℝ] (Z →L[ℂ] Y)) (p : B × X) :
    ∃ T : (B × X) →L[ℝ] Y,
      HasFDerivAt (fun r : B × X => D r.2 + V r.1 (J r.2)) T p ∧
      ∀ r : B × X, T r = (D r.2 + V p.1 (J r.2)) + V r.1 (J p.2) := by
  let R : (Z →L[ℂ] Y) →L[ℝ] (Z →L[ℝ] Y) :=
    ContinuousLinearMap.restrictScalarsL ℂ Z Y ℝ ℝ
  let A := (R.comp V).comp (ContinuousLinearMap.fst ℝ B X)
  let P := J.comp (ContinuousLinearMap.snd ℝ B X)
  let Dp := D.comp (ContinuousLinearMap.snd ℝ B X)
  refine ⟨Dp + ((A p).comp P + A.flip (P p)),?_,?_⟩
  · exact Dp.hasFDerivAt.add (A.hasFDerivAt.clm_apply P.hasFDerivAt)
  · intro r
    exact (add_assoc (D r.2) (V p.1 (J r.2)) (V r.1 (J p.2))).symm

namespace IndexTheory.Index.RoughH1SmoothFamily4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
private local instance coefficientRealNormedSpace : NormedSpace ℝ (realH3Subspace Q ρ a b ha hb) :=
  (realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace
private local instance positiveH1RealNormedSpace : NormedSpace ℝ
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  NormedSpace.restrictScalars ℝ ℂ _
/-- Genuine parameter smoothness of the original H1 Dirac family.
This is polynomial dependence on a finite-regularity coefficient, not a PDE bootstrap. -/
theorem positive_joint_contDiff :
    ContDiff ℝ ∞ (fun p : realH3Subspace Q ρ a b ha hb ×
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd =>
      RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd p.1 p.2) := by
  exact @contDiff_affine_bilinear
    (realH3Subspace Q ρ a b ha hb)
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (PositiveL2Space C g) (NegativeL2Space C g)
    _ (coefficientRealNormedSpace Q ρ a b ha hb)
    _ (positiveH1RealNormedSpace η c d hc hd) _ _ _ _ _ _ _ _
    ((Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd).restrictScalars ℝ)
    ((inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).restrictScalars ℝ)
    (positiveVariationH3 Q ρ a b ha hb q hm hq)
private local instance negativeH1RealNormedSpace : NormedSpace ℝ
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  NormedSpace.restrictScalars ℝ ℂ _
/-- Genuine parameter smoothness of the original H1 Dirac family.
This is polynomial dependence on a finite-regularity coefficient, not a PDE bootstrap. -/
theorem negative_joint_contDiff :
    ContDiff ℝ ∞ (fun p : realH3Subspace Q ρ a b ha hb ×
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd =>
      RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd p.1 p.2) := by
  exact @contDiff_affine_bilinear
    (realH3Subspace Q ρ a b ha hb)
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (NegativeL2Space C g) (PositiveL2Space C g)
    _ (coefficientRealNormedSpace Q ρ a b ha hb)
    _ (negativeH1RealNormedSpace η c d hc hd) _ _ _ _ _ _ _ _
    ((Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd).restrictScalars ℝ)
    ((inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).restrictScalars ℝ)
    (negativeVariationH3 Q ρ a b ha hb q hm hq)
/-- The genuine real Frechet derivative on the original coefficient/spinor
carriers has the actual Dirac term and the normalized determinant variation. -/
theorem positive_joint_derivative (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    ∃ T : (realH3Subspace Q ρ a b ha hb ×
        H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) →L[ℝ] NegativeL2Space C g,
      HasFDerivAt (fun p : realH3Subspace Q ρ a b ha hb ×
          H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd =>
        RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd p.1 p.2) T (β,u) ∧
      ∀ γ v, T (γ,v) = RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v +
        positiveVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd u) := by
  have h := @derivative_affine_bilinear
    (realH3Subspace Q ρ a b ha hb)
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (PositiveL2Space C g) (NegativeL2Space C g)
    _ (coefficientRealNormedSpace Q ρ a b ha hb)
    _ (positiveH1RealNormedSpace η c d hc hd) _ _ _ _ _ _ _ _
    ((Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd).restrictScalars ℝ)
    ((inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd).restrictScalars ℝ)
    (positiveVariationH3 Q ρ a b ha hb q hm hq) (β,u)
  exact ⟨h.choose,h.choose_spec.1,fun γ v => h.choose_spec.2 (γ,v)⟩
/-- The genuine real Frechet derivative on the original coefficient/spinor
carriers has the actual Dirac term and the normalized determinant variation. -/
theorem negative_joint_derivative (β : realH3Subspace Q ρ a b ha hb)
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    ∃ T : (realH3Subspace Q ρ a b ha hb ×
        H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) →L[ℝ] PositiveL2Space C g,
      HasFDerivAt (fun p : realH3Subspace Q ρ a b ha hb ×
          H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd =>
        RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd p.1 p.2) T (β,u) ∧
      ∀ γ v, T (γ,v) = RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v +
        negativeVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd u) := by
  have h := @derivative_affine_bilinear
    (realH3Subspace Q ρ a b ha hb)
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (NegativeL2Space C g) (PositiveL2Space C g)
    _ (coefficientRealNormedSpace Q ρ a b ha hb)
    _ (negativeH1RealNormedSpace η c d hc hd) _ _ _ _ _ _ _ _
    ((Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd).restrictScalars ℝ)
    ((inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).restrictScalars ℝ)
    (negativeVariationH3 Q ρ a b ha hb q hm hq) (β,u)
  exact ⟨h.choose,h.choose_spec.1,fun γ v => h.choose_spec.2 (γ,v)⟩
end IndexTheory.Index.RoughH1SmoothFamily4
