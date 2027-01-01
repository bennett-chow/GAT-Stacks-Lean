/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.NativeCovectorCore
import RicciFlow.Analysis.Parabolic.MovingMass.NativeL2Multiplier
import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness

/-! Actual smooth core multiplier construction. All proofs below are SOURCE candidates,
not yet elaborated or kernel checked. No compact ambient manifold is assumed. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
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
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [T2Space M] [SigmaCompactSpace M] in
/-- Musical raising is smooth on an actual smooth cotangent field. -/
theorem smooth_sharp_field (g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (ha : CovSmooth a) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (metricSharp g x (a x).toLinearMap)) := by
  apply metricSharp_contMDiff_total (I := I) g
  intro γ j
  have hb := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn
    (I := I) γ j
  have ht := ContMDiffOn.clm_bundle_apply (F₁ := E) (F₂ := ℝ) (E₂ := fun _ : M => ℝ) (b := id)
    ha.contMDiffOn hb
  intro x hx
  have hx' : x ∈ (trivializationAt E (TangentSpace I) γ).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have he := ht x hx'
  rw [Bundle.contMDiffWithinAt_totalSpace] at he
  exact he.2

/-- The actual density-musical coefficient maps smooth fields to smooth fields. -/
theorem smooth_covAction (h g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (ha : CovSmooth a) : CovSmooth (covAction h g a) := by
  have hs := smooth_sharp_field g a ha
  have hf := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := id)
    h.contMDiff hs
  exact (riemannianVolumeDensity_contMDiff h g).smul_section hf

/-- Compactness follows from exact support, not a compact ambient carrier. -/
theorem compact_covAction (h g : SmoothRiemannianMetric I M)
    (a : CovectorField I M) (hc : IsCompact (covectorSupport a)) :
    IsCompact (covectorSupport (covAction h g a)) := by
  rw [covAction_support]
  exact hc

omit [T2Space M] [SigmaCompactSpace M] in
/-- Core evaluation is injective on the existing native compact tensor type. -/
theorem nativeCoreCovector_injective (h : SmoothRiemannianMetric I M) :
    Function.Injective (nativeCoreCovector h) := by
  intro u v huv
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have he := congrFun huv x
  have hu := covectorTensor_nativeCovector x (u.toSection x)
  have hv := covectorTensor_nativeCovector x (v.toSection x)
  exact hu.symm.trans ((congrArg (covectorTensor x) he).trans hv)

/-- Three metrics are distinguished: ref fixes the core norm, while h and g determine
its coefficient. In particular the inverse does not change the reference Hilbert space. -/
def coreMultiply (ref h g : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor ref 0 1) : SmoothCcTensor ref 0 1 :=
  compactTensor ref (covAction h g (nativeCoreCovector ref u))
    (smooth_covAction h g _ (smooth_nativeCoreCovector ref u))
    (compact_covAction h g _ (by rw [nativeCovector_support]; exact u.hasCompactSupport))

/-- The constructed core element has exactly the physical multiplier value. -/
theorem coreMultiply_apply (ref h g : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor ref 0 1) (x : M) :
    nativeCoreCovector ref (coreMultiply ref h g u) x =
      covCoefficient h g x (nativeCoreCovector ref u x) := by
  exact congrFun (nativeCore_compactTensor ref _ _ _) x

/-- Opposite metrics give the literal inverse on the same native core. -/
theorem coreMultiply_inverse (ref h g : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor ref 0 1) :
    coreMultiply ref g h (coreMultiply ref h g u) = u := by
  apply nativeCoreCovector_injective ref
  funext x
  rw [coreMultiply_apply, coreMultiply_apply, covCoefficient_inverse]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Evaluation respects the actual native core addition. -/
theorem nativeCoreCovector_add (ref : SmoothRiemannianMetric I M)
    (u v : SmoothCcTensor ref 0 1) (x : M) :
    nativeCoreCovector ref (u + v) x =
      nativeCoreCovector ref u x + nativeCoreCovector ref v x := by
  simp only [nativeCoreCovector, nativeCovector, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, _root_.add_apply, map_add]
  rfl
omit [T2Space M] [SigmaCompactSpace M] in
/-- Evaluation respects real scalar multiplication. -/
theorem nativeCoreCovector_smul (ref : SmoothRiemannianMetric I M)
    (c : ℝ) (u : SmoothCcTensor ref 0 1) (x : M) :
    nativeCoreCovector ref (c • u) x = c • nativeCoreCovector ref u x := by
  simp only [nativeCoreCovector, nativeCovector, SmoothCcTensor.toSection_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply, _root_.smul_apply, map_smul]
  rfl
/-- Linearity of the physical coefficient follows from the actual musical equivalence. -/
theorem covCoefficient_add (h g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x →L[ℝ] ℝ) :
    covCoefficient h g x (a + b) = covCoefficient h g x a + covCoefficient h g x b := by
  ext v
  exact congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f v)
    ((covAlgebraicEquiv h g x).map_add a.toLinearMap b.toLinearMap)
/-- Scalar linearity uses the same actual fiber coefficient. -/
theorem covCoefficient_smul (h g : SmoothRiemannianMetric I M) (x : M)
    (c : ℝ) (a : TangentSpace I x →L[ℝ] ℝ) :
    covCoefficient h g x (c • a) = c • covCoefficient h g x a := by
  ext v
  exact congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f v)
    ((covAlgebraicEquiv h g x).map_smul c a.toLinearMap)

/-- The smooth physical multiplier is a genuine linear equivalence before completion. -/
def coreMultiplierEquiv (ref h g : SmoothRiemannianMetric I M) :
    SmoothCcTensor ref 0 1 ≃ₗ[ℝ] SmoothCcTensor ref 0 1 where
  toFun := coreMultiply ref h g
  invFun := coreMultiply ref g h
  left_inv := coreMultiply_inverse ref h g
  right_inv := coreMultiply_inverse ref g h
  map_add' := by
    intro u v
    apply nativeCoreCovector_injective ref
    funext x
    rw [nativeCoreCovector_add, coreMultiply_apply, coreMultiply_apply,
      coreMultiply_apply, nativeCoreCovector_add, covCoefficient_add]
  map_smul' := by
    intro c u
    apply nativeCoreCovector_injective ref
    funext x
    rw [nativeCoreCovector_smul, coreMultiply_apply, coreMultiply_apply,
      nativeCoreCovector_smul, covCoefficient_smul]
    rfl

/-- The core nonzero set and its closure use exactly the original topology. -/
theorem coreMultiply_support (ref h g : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor ref 0 1) :
    closure {x | (coreMultiply ref h g u).toSection x ≠ 0} =
      closure {x | u.toSection x ≠ 0} := by
  congr 1
  ext x
  apply not_congr
  have hz (v : SmoothCcTensor ref 0 1) :
      nativeCoreCovector ref v x = 0 ↔ v.toSection x = 0 := by
    constructor
    · intro he
      change nativeCovector x (v.toSection x) = 0 at he
      rw [← covectorTensor_nativeCovector x (v.toSection x), he]
      exact (covectorTensor_eq_zero_iff x 0).mpr rfl
    · intro he
      change nativeCovector x (v.toSection x) = 0
      rw [he]
      rfl
  rw [← hz, ← hz, coreMultiply_apply]
  constructor
  · intro he
    have hi := covCoefficient_inverse h g x (nativeCoreCovector ref u x)
    rw [he] at hi
    simpa [covCoefficient, metricSharp] using hi.symm
  · rintro he
    simp [he, covCoefficient, metricSharp]

/-- The full approved core clause is now assembled from actual geometric constructions. -/
theorem covectorCore_source_candidate : CovectorCoreContract (I := I) (M := M) := by
  intro h g
  refine ⟨coreMultiplierEquiv h h g, ?_, ?_, ?_⟩
  · exact coreMultiply_apply h h g
  · exact coreMultiply_apply h g h
  · exact coreMultiply_support h h g
/-- The actual tangent coefficient is smooth by native flat/sharp and scalar operations. -/
theorem smooth_vecAction (h g : SmoothRiemannianMetric I M)
    (u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (vecAction h g u x)) := by
  have hf := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := id)
    g.contMDiff u.contMDiff
  have hs := smooth_sharp_field h (fun x => g.inner x (u x)) hf
  exact (riemannianVolumeDensity_contMDiff h g).smul_section hs

/-- The approved full smooth-action clause is produced on both original bundles. -/
theorem smoothAction_source_candidate : SmoothActionContract (I := I) (M := M) := by
  intro h g
  constructor
  · intro u hu
    refine ⟨⟨smooth_covAction h g u hu.1, ?_⟩, covAction_support h g u⟩
    rcases hu.2 with ⟨K,hK,huK⟩
    refine ⟨K,hK,?_⟩
    intro x hx
    simp [covAction, covCoefficient, metricSharp, huK x hx]
  · intro u hu
    let v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨vecAction h g u, smooth_vecAction h g u⟩
    refine ⟨v,rfl,?_⟩
    unfold tsupport
    congr 1
    ext x
    exact not_congr (vecCoefficient_eq_zero_iff h g x (u x))
end Pro.MovingMass
