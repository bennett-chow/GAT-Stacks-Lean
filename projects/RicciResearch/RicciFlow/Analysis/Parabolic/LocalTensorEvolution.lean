/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.StrongTensorEvolution
import RicciFlow.Analysis.Parabolic.CoefficientBounds

/-!
# Local tensor evolution with continuous operator coefficients

A second-order perturbation which vanishes at the initial time, together
with a continuous lower-order term, gives a strong Sobolev evolution on
some positive time interval. The time interval is independent of the initial
tensor. The smallness required by maximal regularity is derived from
continuity, rather than imposed on the caller.

This is an operator-theoretic construction. Identifying these coefficients
with a geometric Hodge operator and obtaining smooth kernels are separate
steps.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Analysis.Parabolic


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Continuous coefficients construct a unique strong solution pair from the
natural trace space, on an interval independent of the initial datum. Uniqueness
covers every time-Sobolev evolution and spatial field satisfying the PDE,
initial trace, and inclusion relation. -/
theorem exists_unique_local_tensor_strong_evolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA20 : A2 0 = 0) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs g r s (a + 1),
      ∃! p : timeH1 (TensorHs g r s a) T × timeL2 (TensorHs g r s (a + 2)) T,
        timeH1.trace0 _ T p.1 = tensorHsInclusion (show a ≤ a + 1 by linarith) u0 ∧
        timeL2Inclusion (show a ≤ a + 2 by linarith) p.2 = timeH1.toTimeL2 _ T p.1 ∧
        (timeH1.timeDeriv _ T p.1 : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun q => tensorScaleLaplacian a (p.2 q) + A2 q (p.2 q) +
            A1 q (tensorHsInclusion (show a + 1 ≤ a + 2 by linarith) (p.2 q)) := by
  obtain ⟨T, hT, hTb, hT1, C2, C1, h2, h1, hsmall⟩ :=
    exists_small_time_parabolic_coefficient_bounds hb A2 A1 hA2 hA1 hA20
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 b := fun _ h => ⟨h.1, h.2.trans hTb⟩
  have hm2 : AEStronglyMeasurable A2 (timeMeasure T) :=
    (hA2.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hm1 : AEStronglyMeasurable A1 (timeMeasure T) :=
    (hA1.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h2 q hq)
  have hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h1 q hq)
  exact ⟨T, hT, hTb, hT1, fun u0 => exists_unique_tensor_strong_evolution hT hT1 u0
    A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall⟩

/-- Continuous coefficients construct a unique evolution from the natural
Sobolev trace space on an interval independent of the initial datum. The
spatial time-L² field is identified with the constructed time-Sobolev evolution. -/
theorem exists_unique_local_tensor_trace_evolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA20 : A2 0 = 0) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs g r s (a + 1),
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
  obtain ⟨T, hT, hTb, hT1, C2, C1, h2, h1, hsmall⟩ :=
    exists_small_time_parabolic_coefficient_bounds hb A2 A1 hA2 hA1 hA20
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 b := fun _ h => ⟨h.1, h.2.trans hTb⟩
  have hm2 : AEStronglyMeasurable A2 (timeMeasure T) :=
    (hA2.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hm1 : AEStronglyMeasurable A1 (timeMeasure T) :=
    (hA1.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h2 q hq)
  have hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun q hq => h1 q hq)
  exact ⟨T, hT, hTb, hT1, fun u0 => exists_unique_tensor_trace_evolution hT hT1 u0
    A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall⟩

/-- Continuous operator coefficients, with zero principal perturbation at the
initial time, construct a unique strong tensor evolution for every Sobolev initial
datum on one common positive interval. The equation holds in time L² and
retains the prescribed initial trace. Uniqueness is among the actual Duhamel
solutions satisfying this differential equation. -/
theorem exists_unique_local_tensor_sobolev_evolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA20 : A2 0 = 0) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs g r s (a + 2),
      ∃! force : timeL2 (TensorHs g r s a) T,
        timeH1.trace0 _ T (maximalRegularityDuhamelMap a hT u0 force) =
          tensorHsInclusion (show a ≤ a + 2 by linarith) u0 ∧
        (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap a hT u0 force) :
            ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun q =>
            timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force) q +
            A2 q (maximalRegularityDuhamelSolutionField a hT u0 force q) +
            A1 q (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force q) := by
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_tensor_trace_evolution
    g r s a hb A2 A1 hA2 hA1 hA20
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  let J := tensorHsInclusion (g := g) (r := r) (s := s)
    (show a + 1 ≤ a + 2 by linarith)
  have hc := tensorResolventL2_isCompactOperator g r s
  apply (existsUnique_congr (fun force => ?_)).mp (hex (J u0))
  have hinit := heatDuhamelEvolution_trace0 hT (J u0) force
  have hlink := heatDuhamelEvolutionField_toTimeL2 hT hc (J u0) force
  simp only [hinit, hlink, true_and]
  rw [heatDuhamelEvolution_inclusion hT hc, heatDuhamelEvolutionField_inclusion hT hc]
  rw [maximalRegularityDuhamelMap_trace0, and_iff_right rfl]
  apply Filter.eventually_congr
  have hinc := J.coeFn_compLpL (p := 2) (μ := timeMeasure T)
    (maximalRegularityDuhamelSolutionField a hT u0 force)
  change timeL2Inclusion _ _ =ᵐ[timeMeasure T] _ at hinc
  rw [DifferentialGeometry.Analysis.Parabolic.timeL2Inclusion_maximalRegularityDuhamelSolutionField
    hT hT1] at hinc
  filter_upwards [hinc, timeScaleLaplacian_coeFn
    (maximalRegularityDuhamelSolutionField a hT u0 force)] with q hq hlap
  rw [hq, hlap]


/-- Continuous operator coefficients, with zero principal perturbation at the
initial time, construct a strong tensor evolution for every Sobolev initial
datum on one common positive interval. The equation holds in time L² and
retains the prescribed initial trace. -/
theorem exists_local_tensor_sobolev_evolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hA2 : ContinuousOn A2 (Icc 0 b)) (hA1 : ContinuousOn A1 (Icc 0 b))
    (hA20 : A2 0 = 0) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs g r s (a + 2),
      ∃ u : MaximalRegularitySolutionSpace (g := g) (r := r) (s := s) a T,
      ∃ force : timeL2 (TensorHs g r s a) T,
        u = maximalRegularityDuhamelMap a hT u0 force ∧
        timeH1.trace0 _ T u = tensorHsInclusion (show a ≤ a + 2 by linarith) u0 ∧
        (timeH1.timeDeriv _ T u : ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
          fun q =>
            timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force) q +
            A2 q (maximalRegularityDuhamelSolutionField a hT u0 force q) +
            A1 q (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force q) := by
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_tensor_sobolev_evolution
    g r s a hb A2 A1 hA2 hA1 hA20
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  obtain ⟨force, hforce, _⟩ := hex u0
  exact ⟨maximalRegularityDuhamelMap a hT u0 force, force, rfl, hforce⟩

end RicciFlow.Analysis.Parabolic
