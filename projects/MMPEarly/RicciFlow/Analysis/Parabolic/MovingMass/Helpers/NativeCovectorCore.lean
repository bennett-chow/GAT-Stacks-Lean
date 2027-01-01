/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.MusicalInverse
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Alternating.BundleMaps
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Smoothness in the original native CLM total-space topology. -/
def CovSmooth (a : CovectorField I M) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] ℝ) x (a x))

/- The following general-I construction is adapted from the accepted canonical-J
fiber conversion (CanonicalCovectorJ.lean 493–646). Its complex-model restriction
cannot discharge this independent ModelWithCorners context directly. The fiber,
chart topology, and native tensor core are unchanged. This SOURCE is uncompiled. -/
/-- Convert the original CLM covector to its actual rank-(0,1) tensor. -/
def covectorTensor (x : M) (a : TangentSpace I x →L[ℝ] ℝ) : TensorRSSpace 0 1 I x :=
  Tensor0SSpace.toRS0
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
      ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm a))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Evaluation of the genuine fiber tensor uses its scalar input and tangent slot. -/
theorem covectorTensor_apply (x : M) (a : TangentSpace I x →L[ℝ] ℝ)
    (c : Tensor0SSpace 0 I x) (v : Fin 1 → TangentSpace I x) :
    covectorTensor x a c v = c Fin.elim0 * a (v 0) := rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- The approved evaluation of a rank-(0,1) tensor has its literal physical value. -/
theorem nativeCovector_apply (x : M) (T : TensorRSSpace 0 1 I x)
    (v : TangentSpace I x) :
    nativeCovector x T v =
      T (Tensor0SField.one0 (I := I) (M := M) ∞ x) (fun _ => v) := rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- Conversion back from the actual tensor returns the original covector. -/
theorem nativeCovector_covectorTensor (x : M) (a : TangentSpace I x →L[ℝ] ℝ) :
    nativeCovector x (covectorTensor x a) = a := by
  ext v
  rw [nativeCovector_apply, covectorTensor_apply]
  change (1 : ℝ) * a v = a v
  exact one_mul _

omit [T2Space M] [SigmaCompactSpace M] in
/-- Every actual rank-(0,1) fiber tensor is recovered from its evaluation. -/
theorem covectorTensor_nativeCovector (x : M) (T : TensorRSSpace 0 1 I x) :
    covectorTensor x (nativeCovector x T) = T := by
  ext c v
  rw [covectorTensor_apply, nativeCovector_apply]
  have hc : c = c Fin.elim0 • Tensor0SField.one0 (I := I) (M := M) ∞ x := by
    ext w
    rw [smul_apply, smul_eq_mul]
    change c w = c Fin.elim0 * (1 : ℝ)
    rw [mul_one]
    exact congrArg c (Subsingleton.elim _ _)
  calc
    c Fin.elim0 * T (Tensor0SField.one0 (I := I) (M := M) ∞ x)
        (fun _ => v 0) =
        T (c Fin.elim0 • Tensor0SField.one0 (I := I) (M := M) ∞ x) v := by
      rw [map_smul, smul_apply, smul_eq_mul]
      congr 2
      ext i
      fin_cases i
      rfl
    _ = T c v := congrArg (fun d => T d v) hc.symm

/-- The native smooth rank-(0,1) field is constructed from the covector itself. -/
def covectorTensorField (a : CovectorField I M) (ha : CovSmooth a) :
    TensorRSField (𝕜 := ℝ) (I := I) (M := M) ∞ 0 1 := by
  letI : @FiberBundle M E _ _ (TangentSpace I) _
      (fun x => (normedAddCommGroupTangentSpace I M x).toUniformSpace.toTopologicalSpace) :=
    TangentSpace.fiberBundle (I := I)
  letI : @VectorBundle ℝ M E (TangentSpace I) _
      (fun x => (normedAddCommGroupTangentSpace I M x).toAddCommMonoid)
      (fun x => (normedSpaceTangentSpace I M x).toModule) _ _ _ _
      (fun x => (normedAddCommGroupTangentSpace I M x).toUniformSpace.toTopologicalSpace)
      inferInstance := TangentSpace.vectorBundle (I := I)
  let α : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 1 :=
    ⟨fun x => (DifferentialForm.ofCotangent a ha x).toContinuousMultilinearMap,
      ContMDiff.alternating_bundle_toMultilinear
        (𝕜 := ℝ) (E := E) (H := H) (M := M)
        (EP := E) (HP := H) (P := M)
        (I := I) (J := I) (F := E)
        (V := TangentSpace I) (b := id)
        (DifferentialForm.ofCotangent a ha).contMDiff⟩
  exact α.toTensorRSField ∞

omit [T2Space M] [SigmaCompactSpace M] in
/-- The constructed smooth tensor has the prescribed actual fiber at each point. -/
theorem covectorTensorField_apply (a : CovectorField I M) (ha : CovSmooth a)
    (x : M) : covectorTensorField a ha x = covectorTensor x (a x) := by
  ext c v
  rfl

omit [SigmaCompactSpace M] in
/-- Every native smooth rank-(0,1) tensor evaluates to a smooth covector section. -/
theorem smooth_nativeCovector (T : TensorRSField (𝕜 := ℝ) (I := I) (M := M) ∞ 0 1) :
    CovSmooth (fun x => nativeCovector x (T x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := TensorMultilinear.contMDiff_tensor0SField_apply
    (TensorRSField.rs0 T) (fun _ : Fin 1 => Y)
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply, nativeCovector_apply, TensorRSField.rs0_apply] using h x

omit [SigmaCompactSpace M] in
/-- Compact smooth native tensors have their actual smooth covector interpretation. -/
theorem smooth_nativeCoreCovector (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 1) : CovSmooth (nativeCoreCovector g S) :=
  smooth_nativeCovector S.toSection

omit [T2Space M] [SigmaCompactSpace M] in
/-- The native fiber conversion vanishes exactly when its actual covector vanishes. -/
theorem covectorTensor_eq_zero_iff (x : M) (a : TangentSpace I x →L[ℝ] ℝ) :
    covectorTensor x a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have he := nativeCovector_covectorTensor x a
    rw [h] at he
    exact he.symm
  · rintro rfl
    ext c v
    rw [covectorTensor_apply]
    exact mul_zero _

omit [T2Space M] [SigmaCompactSpace M] in
/-- Compact support is transported exactly, using the original topology. -/
theorem nativeCovector_support (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 1) : covectorSupport (nativeCoreCovector g S) = tsupport S.toFun := by
  unfold covectorSupport tsupport
  congr 1
  ext x
  apply not_congr
  constructor
  · intro h
    have hi := covectorTensor_nativeCovector x (S.toSection x)
    change covectorTensor x (nativeCoreCovector g S x) = S.toSection x at hi
    rw [h, (covectorTensor_eq_zero_iff x 0).mpr rfl] at hi
    change TensorRSSpace.toModel (S.toSection x) = 0
    rw [← hi, TensorRSSpace.toModel_zero]
  · intro h
    have hz : S.toSection x = 0 := by
      apply (tensorRSSpaceContinuousLinearEquiv (I := I) 0 1 x).injective
      change S.toFun x = TensorRSSpace.toModel 0
      rw [h, TensorRSSpace.toModel_zero]
    change nativeCovector x (S.toSection x) = 0
    rw [hz]
    rfl

/-- Every compact smooth actual covector has a native compact tensor representative. -/
def compactTensor (g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (ha : CovSmooth a) (hc : IsCompact (covectorSupport a)) :
    SmoothCcTensor g 0 1 where
  toSection := covectorTensorField a ha
  hasCompactSupport := by
    apply HasCompactSupport.intro hc
    intro x hx
    have hz : a x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    change TensorRSSpace.toModel (covectorTensorField a ha x) = 0
    rw [covectorTensorField_apply, hz, (covectorTensor_eq_zero_iff x 0).mpr rfl,
      TensorRSSpace.toModel_zero]

omit [SigmaCompactSpace M] in
/-- The representative agrees with the original section at every point. -/
theorem nativeCore_compactTensor (g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (ha : CovSmooth a) (hc : IsCompact (covectorSupport a)) :
    nativeCoreCovector g (compactTensor g a ha hc) = a := by
  funext x
  change nativeCovector x (covectorTensorField a ha x) = a x
  rw [covectorTensorField_apply, nativeCovector_covectorTensor]

end Pro.MovingMass
