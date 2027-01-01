import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.HomTensor.LocalValues
import DifferentialGeometry.Analysis.Integration.L2.Tensor.InnerSectionSmoothness
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise symmetry from the actual integrated tensor pairing

A smooth zero-order field is pointwise symmetric if its action on all smooth
compactly supported tensors is symmetric in the geometric L² pairing. The proof
tests against the smooth scalar defect times one tensor, preserving the same
field and using full support of the Riemannian measure.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def smoothTensorPair (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A B : SmoothCcTensor g 0 k) (x : M) : ℝ :=
  tensorRSRiemannianInnerCLM g 0 k x (A.toSection x) (B.toSection x)

omit [T2Space M] [CompactSpace M] in
private theorem smoothTensorPair_contMDiff (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A B : SmoothCcTensor g 0 k) :
    ContMDiff I 𝓘(ℝ) ∞ (smoothTensorPair g k A B) :=
  DifferentialGeometry.Tensor.tensorInnerPointwise_contMDiff g 0 k A B

private theorem smoothTensorPair_integrable (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A B : SmoothCcTensor g 0 k) :
    Integrable (smoothTensorPair g k A B) (riemannianVolumeMeasure (I := I) (M := M) g) :=
  SmoothCcTensor.integrable_inner_cross A B

/-- Integrated symmetry of a smooth tensor endomorphism on the actual smooth
core implies pointwise metric symmetry. No orientation or positive-dimensional
model is required. -/
theorem homTensorRSField_pointwise_symmetric_of_integrated
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ A B : SmoothCcTensor g 0 k,
      tensorL2Inner g 0 k (homTensorRSFieldApply g 0 k k Q A).toFun B.toFun =
        tensorL2Inner g 0 k A.toFun (homTensorRSFieldApply g 0 k k Q B).toFun) :
    ∀ (x : M) (v w : TensorRSSpace 0 k I x),
      tensorRSRiemannianInnerCLM g 0 k x (Q x v) w =
        tensorRSRiemannianInnerCLM g 0 k x v (Q x w) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsections (A B : SmoothCcTensor g 0 k) (x : M) :
      smoothTensorPair g k (homTensorRSFieldApply g 0 k k Q A) B x =
        smoothTensorPair g k A (homTensorRSFieldApply g 0 k k Q B) x := by
    let D : M → ℝ := fun y =>
      smoothTensorPair g k (homTensorRSFieldApply g 0 k k Q A) B y -
        smoothTensorPair g k A (homTensorRSFieldApply g 0 k k Q B) y
    have hD : ContMDiff I 𝓘(ℝ) ∞ D :=
      (smoothTensorPair_contMDiff g k _ _).sub (smoothTensorPair_contMDiff g k _ _)
    let DA : SmoothCcTensor g 0 k :=
      { toSection := ⟨fun y => D y • A.toSection y, hD.smul_section A.toSection.contMDiff⟩
        hasCompactSupport := HasCompactSupport.of_compactSpace _ }
    have hleft (y : M) :
        smoothTensorPair g k (homTensorRSFieldApply g 0 k k Q DA) B y =
          D y * smoothTensorPair g k (homTensorRSFieldApply g 0 k k Q A) B y := by
      unfold smoothTensorPair
      rw [homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection]
      change tensorRSRiemannianInnerCLM g 0 k y (Q y (D y • A.toSection y))
        (B.toSection y) = _
      rw [map_smul, tensorRSRiemannianInnerCLM_smul_left]
    have hright (y : M) :
        smoothTensorPair g k DA (homTensorRSFieldApply g 0 k k Q B) y =
          D y * smoothTensorPair g k A (homTensorRSFieldApply g 0 k k Q B) y := by
      exact tensorRSRiemannianInnerCLM_smul_left g 0 k y (D y) _ _
    have hintegral : (∫ y, D y ^ 2 ∂μ) = 0 := by
      calc
        (∫ y, D y ^ 2 ∂μ) =
            ∫ y, smoothTensorPair g k (homTensorRSFieldApply g 0 k k Q DA) B y -
              smoothTensorPair g k DA (homTensorRSFieldApply g 0 k k Q B) y ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hleft, hright]
          dsimp only [D]
          ring
        _ = 0 := by
          rw [integral_sub (smoothTensorPair_integrable g k _ _)
            (smoothTensorPair_integrable g k _ _)]
          exact sub_eq_zero.mpr (hQ DA B)
    have hint : Integrable (fun y => D y ^ 2) μ := by
      exact integrableOn_univ.mp
        ((hD.continuous.pow 2).continuousOn.integrableOn_compact isCompact_univ :
          IntegrableOn (fun y => D y ^ 2) Set.univ μ)
    have hae : (fun y => D y ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (D y)) hint).mp hintegral
    have hzero := (hD.continuous.pow 2).ae_eq_iff_eq μ continuous_const |>.mp hae
    have hx : D x = 0 := (sq_eq_zero_iff).mp (congrFun hzero x)
    exact sub_eq_zero.mp hx
  intro x v w
  obtain ⟨A₀, hA⟩ := ContMDiffSection.exists_eq_at (I := I) (F := TensorRSModel 0 k ℝ E)
    (V := fun y : M => TensorRSSpace 0 k I y) (n := (⊤ : ℕ∞)) x v
  obtain ⟨B₀, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := TensorRSModel 0 k ℝ E)
    (V := fun y : M => TensorRSSpace 0 k I y) (n := (⊤ : ℕ∞)) x w
  let A : SmoothCcTensor g 0 k := ⟨A₀, HasCompactSupport.of_compactSpace _⟩
  let B : SmoothCcTensor g 0 k := ⟨B₀, HasCompactSupport.of_compactSpace _⟩
  have h := hsections A B x
  change tensorRSRiemannianInnerCLM g 0 k x (Q x (A₀ x)) (B₀ x) =
    tensorRSRiemannianInnerCLM g 0 k x (A₀ x) (Q x (B₀ x)) at h
  simpa only [hA, hB] using h

end IndexTheory.Analysis
