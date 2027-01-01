/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TensorTraceEvolution
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolutionRestart

/-!
# Unique strong tensor evolution

The nonautonomous initial-value problem is uniquely solvable in the full
strong time-Sobolev class. A candidate is not required to come with a Duhamel
representation: its lower-order forcing is constructed from its spatial
field, and the representation is proved from the equation and initial trace.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

/-- Under the operator contraction bound, the strong tensor initial-value
problem has a unique pair consisting of its time evolution and its spatial
time-L² field. The conclusion covers every pair satisfying the PDE and trace,
without a Duhamel-representation assumption. -/
theorem exists_unique_tensor_strong_evolution
    (hT : 0 < T) (hT1 : T ≤ 1) (u0 : TensorHs g r s (a + 1))
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (hsmall : (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1) :
    ∃! p : timeH1 (TensorHs g r s a) T × timeL2 (TensorHs g r s (a + 2)) T,
      timeH1.trace0 _ T p.1 = tensorHsInclusion (show a ≤ a + 1 by linarith) u0 ∧
      timeL2Inclusion (show a ≤ a + 2 by linarith) p.2 = timeH1.toTimeL2 _ T p.1 ∧
      (timeH1.timeDeriv _ T p.1 : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
        fun q => tensorScaleLaplacian a (p.2 q) + A2 q (p.2 q) +
          A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (p.2 q)) := by
  obtain ⟨force, hforce, huniq⟩ := exists_unique_tensor_trace_evolution hT hT1 u0
    A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall
  refine ⟨(heatDuhamelEvolution a hT u0 force, heatDuhamelEvolutionField a hT u0 force),
    hforce, ?_⟩
  rintro ⟨u, U⟩ ⟨hinit, hlink, heq⟩
  let J := tensorHsInclusion (g := g) (r := r) (s := s)
    (show a + 1 ≤ a + 2 by linarith)
  let U1 := J.compLpL 2 (timeMeasure T) U
  let f := timeOp A2 hm2 C2 hb2 U + timeOp A1 hm1 C1 hb1 U1
  have hf : f =ᵐ[timeMeasure T] fun q => A2 q (U q) + A1 q (J (U q)) := by
    filter_upwards [Lp.coeFn_add (timeOp A2 hm2 C2 hb2 U) (timeOp A1 hm1 C1 hb1 U1),
      timeOp_apply_ae A2 hm2 C2 hb2 U, timeOp_apply_ae A1 hm1 C1 hb1 U1,
      J.coeFn_compLpL (p := 2) (μ := timeMeasure T) U] with q hsum htwo hone hinc
    change (timeOp A2 hm2 C2 hb2 U + timeOp A1 hm1 C1 hb1 U1) q = _
    rw [hsum, Pi.add_apply, htwo, hone, hinc]
  have heq' : timeH1.timeDeriv _ T u = timeScaleLaplacian a U + f := by
    apply Lp.ext
    filter_upwards [heq, hf, Lp.coeFn_add (timeScaleLaplacian a U) f,
      timeScaleLaplacian_coeFn U] with q hq hfq hsum hlap
    rw [hq, hsum, Pi.add_apply, hlap, hfq, add_assoc]
  obtain ⟨hU, hu⟩ := strongPair_eq_heatDuhamelEvolution hT
    (tensorResolventL2_isCompactOperator g r s) u0 f u U hinit hlink heq'
  have hfuniq : f = force := by
    apply huniq f
    rw [← hu, ← hU]
    exact ⟨hinit, hlink, heq⟩
  exact Prod.ext (hu.trans (congrArg (heatDuhamelEvolution a hT u0) hfuniq))
    (hU.trans (congrArg (heatDuhamelEvolutionField a hT u0) hfuniq))

end RicciFlow.Analysis.Parabolic
