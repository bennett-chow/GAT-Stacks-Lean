/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakApproximation
import RicciFlow.Geometry.LieGroup.ApproximateDevelopment
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! # Actual local C¹ development of a continuous weak Maurer–Cartan form

A compactly supported continuous extension, actual normalized convolutions, and
the uniform radial ODE construction produce the map and its actual differential.
No individual weak derivatives or pre-existing smooth approximations are inputs.
The target has global smooth coordinates, as supplied by nilpotent integration.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Filter Manifold MeasureTheory Set Metric
open scoped Topology Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  [T2Space G] [I.Boundaryless]

/-- A continuous form satisfying the actual distributional Maurer–Cartan
identity has a normalized local C¹ development into a globally coordinated Lie
group. The logarithmic differential is the canonical tangent-valued one. -/
theorem exists_C1_local_development_of_weak
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (homega : ContinuousOn omega U)
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ) :
    ∃ r > 0, ball (0 : P) r ⊆ U ∧ ∃ f : P → G,
      ContMDiffOn 𝓘(ℝ, P) I 1 f (ball (0 : P) r) ∧ f 0 = 1 ∧
      ∀ x ∈ ball (0 : P) r, (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) f x) = omega x := by
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  let R := a / 8
  have hR : 0 < R := by dsimp [R]; positivity
  have hKU : closedBall (0 : P) (4 * R) ⊆ U := by
    intro x hx
    apply haU
    rw [mem_ball]
    have hx' : dist x 0 ≤ 4 * R := hx
    dsimp [R] at hx'
    linarith
  obtain ⟨eta, heta, hetac, heq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      (n := 0) (isCompact_closedBall (0 : P) (4 * R)) hU hKU (contDiffOn_zero.mpr homega)
  have hsmall : ball (0 : P) (2 * R) ⊆ closedBall (0 : P) (4 * R) := by
    intro x hx
    rw [mem_closedBall]
    have hx' : dist x 0 < 2 * R := hx
    linarith
  have hweaketa : HasWeakMaurerCartanEquationOn (I := I) (G := G)
      eta (ball (0 : P) (2 * R)) μ :=
    (hweak.mono (hsmall.trans hKU)).congr (fun x hx => (heq.self_of_nhdsSet (hsmall hx)).symm)
  obtain ⟨M, hM, b, hb, hbM, hbconv, hbdef⟩ :=
    exists_smooth_approximation_of_weak_maurerCartan (contDiff_zero.mp heta) hetac hR hweaketa
  obtain ⟨r, hr, hrR, hdev⟩ :=
    exists_uniform_radius_development_of_smooth_approximation (P := P) c hc hR hM
  obtain ⟨f, hf, hfzero, hfderiv⟩ := hdev eta b (fun n => 1 / ((n : ℝ) + 1)) hb
    (fun n x _ => hbM n x) hbconv.tendstoUniformlyOn (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat hbdef
  have hrK : ball (0 : P) r ⊆ closedBall (0 : P) (4 * R) := by
    intro x hx
    rw [mem_closedBall]
    have hx' : dist x 0 < r := hx
    linarith
  refine ⟨r, hr, hrK.trans hKU, f, hf, hfzero, ?_⟩
  intro x hx
  exact (hfderiv x hx).trans (heq.self_of_nhdsSet (hrK hx))

end LieGroup
