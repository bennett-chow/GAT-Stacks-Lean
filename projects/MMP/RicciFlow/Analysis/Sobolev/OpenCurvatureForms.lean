/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.OpenMetricTransport
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Actual curvature forms under native open extension -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma integral_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (f : M → ℝ) (hf : Continuous f) (hz : ∀ x, x ∉ U → f x = 0) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ x : U, f (x : M) ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U,
    integral_map continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma extension_on (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : ∀ x, Y.val x = extendOpenTangentField U X.val x) (x : U) :
    Y.val (x : M) = X.val x := by
  rw [hY, extendOpenTangentField_apply, mfderiv_subtype_val_apply]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma extension_off (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : ∀ x, Y.val x = extendOpenTangentField U X.val x)
    (x : M) (hx : x ∉ U) : Y.val x = 0 := by
  classical
  rw [hY]
  simp only [extendOpenTangentField, dite_eq_right hx]

private lemma ricci_integral_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (Xg Yg : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hXg : ∀ x, Xg.val x = extendOpenTangentField U X.val x)
    (hYg : ∀ x, Yg.val x = extendOpenTangentField U Y.val x) :
    (∫ x, ricciTensor g x (Xg.val x) (Yg.val x) ∂riemannianVolumeMeasure I M g) =
      ∫ x : U, ricciTensor (g.restrictOpen U) x (X.val x) (Y.val x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  have hc := (ricciTensor_pairing_contMDiff g Xg.val.contMDiff Yg.val.contMDiff).continuous
  have hz (x : M) (hx : x ∉ U) : ricciTensor g x (Xg.val x) (Yg.val x) = 0 := by
    rw [extension_off U Y Yg hYg x hx]
    change ricciTensorBilin g x (Xg.val x) 0 = 0
    exact map_zero _
  rw [integral_open g U _ hc hz]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change ricciTensor g (x : M) (Xg.val (x : M)) (Yg.val (x : M)) =
    ricciTensor (g.restrictOpen U) x (X.val x) (Y.val x)
  have hr : ricciTensor (g.restrictOpen U) x (X.val x) (Y.val x) =
      ricciTensor g (x : M) (X.val x) (Y.val x) := by
    simpa only [mfderiv_subtype_val_apply] using
      DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen g U x (X.val x) (Y.val x)
  exact (congrArg₂ (fun v w => ricciTensor g (x : M) v w) (extension_on U X Xg hXg x)
    (extension_on U Y Yg hYg x)).trans hr.symm

private lemma scalar_integral_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (Xg Yg : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hXg : ∀ x, Xg.val x = extendOpenTangentField U X.val x)
    (hYg : ∀ x, Yg.val x = extendOpenTangentField U Y.val x) :
    (∫ x, metricScalarAt g x * g.inner x (Xg.val x) (Yg.val x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x : U, metricScalarAt (g.restrictOpen U) x *
        (g.restrictOpen U).inner x (X.val x) (Y.val x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : Continuous (fun x => metricScalarAt g x * g.inner x (Xg.val x) (Yg.val x)) :=
    (metricScalar_smooth g).continuous.mul
      (Geometry.Operator.contMDiff_g_inner_of_smooth_sections g Xg.val Yg.val).continuous
  have hz (x : M) (hx : x ∉ U) :
      metricScalarAt g x * g.inner x (Xg.val x) (Yg.val x) = 0 := by
    rw [extension_off U Y Yg hYg x hx, map_zero, mul_zero]
  rw [integral_open g U _ hc hz]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change metricScalarAt g (x : M) * g.inner (x : M) (Xg.val (x : M)) (Yg.val (x : M)) =
    metricScalarAt (g.restrictOpen U) x * (g.restrictOpen U).inner x (X.val x) (Y.val x)
  apply congrArg₂ (· * ·) (metricScalarAt_restrictOpen g U x).symm
  exact congrArg₂ (fun v w => g.inner (x : M) v w)
    (extension_on U X Xg hXg x) (extension_on U Y Yg hYg x)

/-- Native Ricci and scalar-volume pairings commute with literal open L2 extension. -/
theorem vectorL2CurvatureForms_openExtension (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (U : TopologicalSpace.Opens M)
    (hRU : ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (g.restrictOpen U) x v v| ≤ KR * (g.restrictOpen U).inner x v v)
    (hSU : ∀ x : U, |metricScalarAt (g.restrictOpen U) x| ≤ KS) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv (g.restrictOpen U) X) =
            (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
      ∀ u v : TensorL2 1 0 (g.restrictOpen U),
        vectorL2RicciForm g hR (L u) (L v) = vectorL2RicciForm (g.restrictOpen U) hRU u v ∧
        vectorL2ScalarForm g hS (L u) (L v) = vectorL2ScalarForm (g.restrictOpen U) hSU u v := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro _σ L hL u v
  have hall (p : TensorL2 1 0 (g.restrictOpen U) × TensorL2 1 0 (g.restrictOpen U)) :
      vectorL2RicciForm g hR (L p.1) (L p.2) =
        vectorL2RicciForm (g.restrictOpen U) hRU p.1 p.2 ∧
      vectorL2ScalarForm g hS (L p.1) (L p.2) =
        vectorL2ScalarForm (g.restrictOpen U) hSU p.1 p.2 := by
    refine ((denseRange_compactTangentTensorL2 (g.restrictOpen U)).prodMap
      (denseRange_compactTangentTensorL2 (g.restrictOpen U))).induction_on p
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))) ?_
    rintro ⟨X, Y⟩
    dsimp only [Prod.map]
    obtain ⟨Xg, hXg, heX⟩ := hL X
    obtain ⟨Yg, hYg, heY⟩ := hL Y
    rw [heX, heY]
    rw [(vectorL2RicciForm_core g hR Xg Yg).2,
      (vectorL2RicciForm_core (g.restrictOpen U) hRU X Y).2,
      (vectorL2ScalarForm_core g hS Xg Yg).2,
      (vectorL2ScalarForm_core (g.restrictOpen U) hSU X Y).2]
    exact ⟨ricci_integral_extension g U X Y Xg Yg hXg hYg,
      scalar_integral_extension g U X Y Xg Yg hXg hYg⟩
  exact hall (u, v)

/-- Actual open curvature bounds and canonical H1 adjoint pairings retain their native meaning. -/
theorem exists_native_open_adjoint_forms (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS) (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∃ (hRU : ∀ (x : U) (v : TangentSpace I x),
        |ricciTensor (g.restrictOpen U) x v v| ≤ KR * (g.restrictOpen U).inner x v v)
      (hSU : ∀ x : U, |metricScalarAt (g.restrictOpen U) x| ≤ KS),
      ∀ a b : TensorH1Compl (g.restrictOpen U) 1 0,
        let i := TensorH1ComplToTensorL2 g 1 0
        let iU := TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0
        let J := vectorOpenH1Isometry g U
        vectorL2RicciForm g hR (i (J a)) (i (J b)) =
          vectorL2RicciForm (g.restrictOpen U) hRU (iU a) (iU b) ∧
        vectorL2ScalarForm g hS (i (J a)) (i (J b)) =
          vectorL2ScalarForm (g.restrictOpen U) hSU (iU a) (iU b) ∧
        vectorH1AdjointForm g hR hS (J a) (J b) =
          vectorH1AdjointForm (g.restrictOpen U) hRU hSU a b := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hRU : ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (g.restrictOpen U) x v v| ≤ KR * (g.restrictOpen U).inner x v v := by
    intro x v
    simpa only [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner] using hR x.val v
  have hSU : ∀ x : U, |metricScalarAt (g.restrictOpen U) x| ≤ KS := by
    intro x
    simpa only [metricScalarAt_restrictOpen] using hS x.val
  refine ⟨hRU, hSU, ?_⟩
  intro a b
  dsimp only
  obtain ⟨L, hL, _⟩ := exists_unique_native_vector_open_extension g U
  have hc := (exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2 L hL.1
  have hi (v : TensorH1Compl (g.restrictOpen U) 1 0) :
      TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U v) =
        L (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 v) := hc.1 v
  have hh := vectorL2CurvatureForms_openExtension g hR hS U hRU hSU L hL.1
    (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 a)
    (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 b)
  rw [← hi a, ← hi b] at hh
  refine ⟨hh.1, hh.2, ?_⟩
  rw [vectorH1AdjointForm_apply, vectorH1AdjointForm_apply, hh.1, hh.2,
    (vectorOpenH1Isometry_mass_energy g U a b).2]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
