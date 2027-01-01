/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.Basic
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolution
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.Estimates

/-!
# Nonautonomous tensor evolution from the natural trace space

Initial data of order `a + 1` suffice for an evolution with two spatial
derivatives in time L² and one time derivative in order `a`. This trace
regularity is the one needed for restarting the evolution without losing
a derivative at each restart.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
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

/-- Under the operator contraction bound, every datum in the natural trace
space gives a unique Duhamel evolution satisfying the differential equation.
The spatial representative, initial trace, and time derivative all belong to
the same constructed evolution. -/
theorem exists_unique_tensor_trace_evolution
    (hT : 0 < T) (hT1 : T ≤ 1) (u0 : TensorHs g r s (a + 1))
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (hsmall : (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1) :
    ∃! force : timeL2 (TensorHs g r s a) T,
      timeH1.trace0 _ T (heatDuhamelEvolution a hT u0 force) =
          tensorHsInclusion (show a ≤ a + 1 by linarith) u0 ∧
      timeL2Inclusion (show a ≤ a + 2 by linarith)
          (heatDuhamelEvolutionField a hT u0 force) =
        timeH1.toTimeL2 _ T (heatDuhamelEvolution a hT u0 force) ∧
      (timeH1.timeDeriv _ T (heatDuhamelEvolution a hT u0 force) :
          ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
        fun q => tensorScaleLaplacian a (heatDuhamelEvolutionField a hT u0 force q) +
          A2 q (heatDuhamelEvolutionField a hT u0 force q) +
          A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith)
            (heatDuhamelEvolutionField a hT u0 force q)) := by
  let J := tensorHsInclusion (g := g) (r := r) (s := s)
    (show a + 1 ≤ a + 2 by linarith)
  let JL := J.compLpL 2 (timeMeasure T)
  let Op2 := timeOp A2 hm2 C2 hb2
  let Op1 := timeOp A1 hm1 C1 hb1
  let F := fun force : timeL2 (TensorHs g r s a) T =>
    Op2 (heatDuhamelEvolutionField a hT u0 force) +
      Op1 (JL (heatDuhamelEvolutionField a hT u0 force))
  have hc := tensorResolventL2_isCompactOperator g r s
  have hbase := nonautMap_contract hc hT hT1 (0 : TensorHs g r s (a + 2))
    A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall
  have hdiff (f k : timeL2 (TensorHs g r s a) T) :
      F f - F k =
        nonautMap a hT 0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 f -
        nonautMap a hT 0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 k := by
    have hfield (v : timeL2 (TensorHs g r s a) T) :
        maximalRegularityDuhamelSolutionFieldHa1 a hT 0 v =
          JL (maximalRegularityDuhamelSolutionField a hT 0 v) :=
      (timeL2Inclusion_maximalRegularityDuhamelSolutionField hT hT1 0 v).symm
    simp only [F, nonautMap, hfield, add_sub_add_comm, ← map_sub,
      heatDuhamelEvolutionField, maximalRegularityDuhamelSolutionField,
      sub_self, zero_add]
    rfl
  let c : ℝ≥0 := ⟨(C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T),
    by positivity⟩
  have hcontr : ContractingWith c F := by
    refine ⟨hbase.1, LipschitzWith.of_dist_le_mul (fun f k => ?_)⟩
    rw [dist_eq_norm, hdiff, ← dist_eq_norm]
    exact hbase.2.dist_le_mul f k
  have hfix_iff (force : timeL2 (TensorHs g r s a) T) :
      Function.IsFixedPt F force ↔
        (timeH1.timeDeriv _ T (heatDuhamelEvolution a hT u0 force) :
            ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun q => tensorScaleLaplacian a (heatDuhamelEvolutionField a hT u0 force q) +
            A2 q (heatDuhamelEvolutionField a hT u0 force q) +
            A1 q (J (heatDuhamelEvolutionField a hT u0 force q)) := by
    have hF : F force =ᵐ[timeMeasure T] fun q =>
        A2 q (heatDuhamelEvolutionField a hT u0 force q) +
          A1 q (J (heatDuhamelEvolutionField a hT u0 force q)) := by
      filter_upwards [Lp.coeFn_add
        (Op2 (heatDuhamelEvolutionField a hT u0 force))
        (Op1 (JL (heatDuhamelEvolutionField a hT u0 force))),
        timeOp_apply_ae A2 hm2 C2 hb2 (heatDuhamelEvolutionField a hT u0 force),
        timeOp_apply_ae A1 hm1 C1 hb1 (JL (heatDuhamelEvolutionField a hT u0 force)),
        J.coeFn_compLpL (p := 2) (μ := timeMeasure T)
          (heatDuhamelEvolutionField a hT u0 force)] with q hsum htwo hone hinc
      change (Op2 _ + Op1 _) q = _
      rw [hsum, Pi.add_apply, htwo, hone, hinc]
    have hd : (timeH1.timeDeriv _ T (heatDuhamelEvolution a hT u0 force) :
        ℝ → TensorHs g r s a) =ᵐ[timeMeasure T] fun q =>
          tensorScaleLaplacian a (heatDuhamelEvolutionField a hT u0 force q) + force q := by
      rw [heatDuhamelEvolution_timeDeriv hT hc]
      filter_upwards [Lp.coeFn_add
        (timeScaleLaplacian a (heatDuhamelEvolutionField a hT u0 force)) force,
        timeScaleLaplacian_coeFn (heatDuhamelEvolutionField a hT u0 force)]
        with q hsum hlap
      rw [hsum, Pi.add_apply, hlap]
    constructor
    · intro hf
      change F force = force at hf
      filter_upwards [hd, hF] with q hdq hFq
      rw [hf] at hFq
      rw [hdq, hFq, add_assoc]
    · intro heq
      change F force = force
      apply Lp.ext
      filter_upwards [heq, hd, hF] with q hq hdq hFq
      rw [hdq, add_assoc] at hq
      exact hFq.trans (add_left_cancel hq).symm
  let force := ContractingWith.fixedPoint F hcontr
  have hfix : Function.IsFixedPt F force := hcontr.fixedPoint_isFixedPt
  refine ⟨force, ⟨heatDuhamelEvolution_trace0 hT u0 force,
    heatDuhamelEvolutionField_toTimeL2 hT hc u0 force, (hfix_iff force).mp hfix⟩, ?_⟩
  intro other hother
  exact hcontr.fixedPoint_unique' ((hfix_iff other).mpr hother.2.2) hfix

end RicciFlow.Analysis.Parabolic
