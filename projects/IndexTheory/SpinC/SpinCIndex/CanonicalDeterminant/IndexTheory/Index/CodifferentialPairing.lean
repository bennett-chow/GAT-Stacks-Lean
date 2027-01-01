import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SmoothRealCodifferential4
import IndexTheory.Index.MetricCotangentH1Real
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CodifferentialPairing
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open MetricComplexCotangent SmoothRealCodifferential4 SmoothRealCovectorSharp4
open MetricCotangentL2Real
open Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology ComplexConjugate
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- The actual metric Hermitian pairing restricted to original real forms
is exactly metric-dual evaluation. -/
theorem real_fiber_pairing (α β : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (inner ℂ (Q.fromRealForm α x) (Q.fromRealForm β x)).re =
      β x (metricCovectorSharp g x (α x)) := by
  rw [metricCovectorSharp_eq_sum x (α x) (Q.coframe (Q.indexAt x) x), map_sum]
  change (∑ r : Fin 4, inner ℂ
    (coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (α x)) r)
    (coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (β x)) r)).re = _
  change Complex.reCLM (∑ r : Fin 4, inner ℂ
    (coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (α x)) r)
    (coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (β x)) r)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [coordinates, PiLp.toLp_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, inner, map_smul, smul_eq_mul]
  simp [Complex.mul_re,mul_comm]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The SAME inherited real L2 pairing integrates the actual fiber pairing. -/
theorem real_L2_pairing (α β : SmoothRealOneForm (I := I) (M := M)) :
    inner ℝ (realSmoothEmbedding Q α) (realSmoothEmbedding Q β) =
      ∫ x, β x (metricCovectorSharp g x (α x)) ∂riemannianVolumeMeasure I M g := by
  let s : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) := Q.fromRealForm α
  let t : HermitianSectionL2.SmoothL2 (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g) := Q.fromRealForm β
  calc
    _ = (inner ℂ (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) s)
        (HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) t)).re := rfl
    _ = (inner ℂ s t).re := congrArg Complex.re
      ((HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g)).inner_map_map s t)
    _ = _ := by
      change (∫ x, inner ℂ (Q.fromRealForm α x) (Q.fromRealForm β x)
        ∂riemannianVolumeMeasure I M g).re = _
      exact (integral_re (HermitianSectionL2.integrable_inner I (riemannianVolumeMeasure I M g) s t)).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun x => real_fiber_pairing Q α β x))

/-- Ordinary real scalar L2 class of a genuine smooth test function. -/
def scalarTestL2 (f : C^∞⟮I, M; ℝ⟯) : Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (f.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp f

theorem scalarTestL2_ae (f : C^∞⟮I, M; ℝ⟯) :
    scalarTestL2 (g := g) f =ᵐ[riemannianVolumeMeasure I M g] f :=
  (f.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).coeFn_toLp

/-- Actual smooth formal adjoint identity in the ORIGINAL real L2 pairing. -/
theorem smooth_weak_adjoint [I.Boundaryless] [SigmaCompactSpace M]
    (α : SmoothRealOneForm (I := I) (M := M)) (f : C^∞⟮I, M; ℝ⟯) :
    inner ℝ (smoothDeltaL2 Q α) (scalarTestL2 (g := g) f) =
      inner ℝ (realSmoothEmbedding Q α)
        (realSmoothEmbedding Q (cutoffDifferential f.contMDiff)) := by
  rw [L2.inner_def, real_L2_pairing]
  calc
    _ = ∫ x, delta0 Q α x * f x ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards [smoothDeltaL2_ae Q α, scalarTestL2_ae (g := g) f] with x hα hf
      rw [hα,hf]
      exact mul_comm _ _
    _ = _ := by
      rw [integral_delta0_mul Q α f f.contMDiff]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        (mvfderiv_real_eq_mfderiv I f x (metricCovectorSharp g x (α x))).symm

end IndexTheory.Index.CodifferentialPairing
