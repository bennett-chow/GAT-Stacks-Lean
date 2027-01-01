import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CodifferentialLocalH1
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.CodifferentialPairing
import Mathlib.Analysis.Normed.Operator.Extend

/-! The genuine Pro codifferential on the literal original real H1 carrier.
Continuity is proved from its defining graph, never supplied as a premise. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.MetricCotangentCodifferentialH1
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH1Real MetricCotangentL2Real
open SmoothRealCodifferential4 CodifferentialLocalH1 CodifferentialPairing
open Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsBoundedSMul ℝ (realH1Subspace Q ρ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)

/-- Actual real continuous-linear extension from original smooth covectors
to the SAME original real H1 and ordinary scalar L2. -/
def delta1 : realH1Subspace Q ρ a b ha hb →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (smoothDeltaL2 Q).extendOfNorm (realSmoothH1 Q ρ a b ha hb)

/-- Its smooth law is derived from the genuine defining-H1 estimate. -/
theorem delta1_smooth (α : SmoothRealOneForm (I := I) (M := M)) :
    delta1 Q ρ a b ha hb (realSmoothH1 Q ρ a b ha hb α) = smoothDeltaL2 Q α := by
  obtain ⟨C,_,hC⟩ := exists_original_H1_bound Q ρ a b ha hb
  exact LinearMap.extendOfNorm_eq (denseRange_realSmoothH1 Q ρ a b ha hb) ⟨C,hC⟩ α

/-- One constant controls every coefficient in the completed original norm. -/
theorem exists_delta1_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α : realH1Subspace Q ρ a b ha hb, ‖delta1 Q ρ a b ha hb α‖ ≤ C * ‖α‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_original_H1_bound Q ρ a b ha hb
  exact ⟨C,hC,fun α => LinearMap.norm_extendOfNorm_apply_le
    (denseRange_realSmoothH1 Q ρ a b ha hb) C hbound α⟩

/-- Uniqueness on the literal carrier follows from its actual smooth density. -/
theorem delta1_unique
    (D : realH1Subspace Q ρ a b ha hb →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hD : ∀ α, D (realSmoothH1 Q ρ a b ha hb α) = smoothDeltaL2 Q α) :
    D = delta1 Q ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun ((denseRange_realSmoothH1 Q ρ a b ha hb).equalizer D.continuous
    (delta1 Q ρ a b ha hb).continuous (funext fun α => (hD α).trans (delta1_smooth Q ρ a b ha hb α).symm)) x

/-- Exact weak-adjoint identity on every original real H1 covector, with the
original H1-to-L2 inclusion and the SAME metric L2 pairing. -/
theorem delta1_weak_adjoint (α : realH1Subspace Q ρ a b ha hb)
    (f : C^∞⟮I, M; ℝ⟯) :
    inner ℝ (delta1 Q ρ a b ha hb α) (scalarTestL2 (g := g) f) =
      inner ℝ (MetricCotangentH1Real.realInclusion Q ρ a b ha hb α)
        (realSmoothEmbedding Q (cutoffDifferential f.contMDiff)) := by
  apply isClosed_property (denseRange_realSmoothH1 Q ρ a b ha hb)
    (isClosed_eq ((delta1 Q ρ a b ha hb).continuous.inner continuous_const)
      ((MetricCotangentH1Real.realInclusion Q ρ a b ha hb).continuous.inner continuous_const))
    (fun β => ?_) α
  rw [delta1_smooth,realInclusion_smooth]
  exact smooth_weak_adjoint Q β f

/-- Genuine ordinary-L2 smooth representatives of the completed operator. -/
theorem delta1_smooth_ae (α : SmoothRealOneForm (I := I) (M := M)) :
    delta1 Q ρ a b ha hb (realSmoothH1 Q ρ a b ha hb α) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => -DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g
        (SmoothRealCovectorSharp4.sharpSection Q α) x := by
  rw [delta1_smooth]
  exact smoothDeltaL2_ae Q α

end IndexTheory.Index.MetricCotangentCodifferentialH1
