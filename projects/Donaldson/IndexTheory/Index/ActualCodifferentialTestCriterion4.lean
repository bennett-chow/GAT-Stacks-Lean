import IndexTheory.Index.MetricCotangentCodifferentialH1
import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp
import IndexTheory.Index.CodifferentialLocalH1
import IndexTheory.Index.CodifferentialPairing
import Mathlib.Analysis.Normed.Operator.Extend

/-! The genuine Pro codifferential on the literal original real H1 carrier.
Continuity is proved from its defining graph, never supplied as a premise. -/
noncomputable section
set_option Elab.async false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.ActualCodifferentialTestCriterion4
open MetricCotangentCodifferentialH1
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

omit [SigmaCompactSpace M] in
/-- The original scalar L2 test equals the pinned PC/GC smooth-scalar
embedding, with the SAME Riemannian measure and actual smooth function. -/
theorem scalarTestL2_eq_smoothToLp (f : Analysis.Laplacian.SmoothScalar g) :
    scalarTestL2 (g := g) f.toContMDiffMap = Analysis.Laplacian.smoothToLp g f := rfl

omit [SigmaCompactSpace M] in
/-- Genuine smooth scalar tests are dense in the ordinary scalar L2 target
of the original completed codifferential. This is actual pinned smooth density. -/
theorem denseRange_scalarTestL2 : DenseRange (scalarTestL2 (g := g)) := by
  apply Dense.mono ?_ (Analysis.Laplacian.denseRange_smoothToLp g)
  rintro v ⟨f,rfl⟩
  exact ⟨f.toContMDiffMap,scalarTestL2_eq_smoothToLp f⟩

/-- Exact weak-test characterization of the ACTUAL completed codifferential
on original H1. No smooth representative or separate maximal domain is used. -/
theorem delta1_zero_iff_smooth_gradient_pairings_zero
    (u : realH1Subspace Q ρ a b ha hb) :
    delta1 Q ρ a b ha hb u=0 ↔ ∀ f : C^∞⟮I,M;ℝ⟯,
      Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q ρ a b ha hb u)
        (realSmoothEmbedding Q (cutoffDifferential f.contMDiff))=0 := by
  constructor
  · intro hu f
    have he := congrArg (fun v : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
      Inner.inner ℝ v (scalarTestL2 (g := g) f)) hu
    exact (delta1_weak_adjoint Q ρ a b ha hb u f).symm.trans (he.trans (inner_zero_left _))
  · intro hw
    apply (denseRange_scalarTestL2 (g := g)).eq_zero_of_inner_left (𝕜 := ℝ)
    intro f
    exact (delta1_weak_adjoint Q ρ a b ha hb u f).trans (hw f)
end IndexTheory.Index.ActualCodifferentialTestCriterion4
#print axioms IndexTheory.Index.ActualCodifferentialTestCriterion4.delta1_zero_iff_smooth_gradient_pairings_zero
#lint- only unusedArguments simpNF synTaut
