/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.InnerBallLipschitz
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateValue

/-! Upper distance control for the original harmonic coordinate array.
The splitting's joint differential bound gives its sharp Lipschitz constant
on the half ball. A splitting on B4 therefore controls all points of B2,
including the B(15/8) center buffer in the good-set contract.
No entropy estimate, Ricci bound, or change of coordinates is required. -/


noncomputable section
open Manifold Set WithLp
open scoped Manifold ContDiff
namespace CheegerJiangNaber
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth component functions give a smooth actual Euclidean coordinate map. -/
theorem contMDiffOn_coordinateValue {k : ℕ} {u : Fin k → M → ℝ} {U : Set M}
    {n : WithTop ℕ∞} (hu : ∀ a, ContMDiffOn I 𝓘(ℝ) n (u a) U) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) n (coordinateValue u) U := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have he := e.toContinuousLinearMap.contMDiff (n := n)
  exact he.comp_contMDiffOn (contMDiffOn_pi_space.mpr hu)

/-- The Euclidean differential consists of the actual coordinate differentials. -/
theorem mvfderiv_coordinateValue {k : ℕ} {u : Fin k → M → ℝ} {x : M}
    (hu : ∀ a, ContMDiffAt I 𝓘(ℝ) 1 (u a) x) (v : TangentSpace I x) :
    mvfderiv I (coordinateValue u) x v = toLp 2 (fun a => mvfderiv I (u a) x v) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have hcoord : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 (coordinateValue u) x :=
    e.toContinuousLinearMap.contMDiffAt.comp x (contMDiffAt_pi_space.mpr hu)
  ext a
  have hproj := mvfderiv_comp_apply x
    ((PiLp.proj 2 (fun _ : Fin k => ℝ) a).contMDiffAt.mdifferentiableAt one_ne_zero)
    (hcoord.mdifferentiableAt one_ne_zero) v
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hproj
  exact hproj.symm
end CheegerJiangNaber

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The original splitting map is Lipschitz on its half ball with its given
joint differential constant and the canonical ambient metric. -/
theorem IsHarmonicSplittingOnBall.lipschitzOnWith_half_ball
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R ε) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    LipschitzOnWith (Real.toNNReal (1 + ε)) (coordinateValue u) (Metric.ball p (R / 2)) := by
  have hdouble : 2 * (R / 2) = R := by ring
  have hsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 (coordinateValue u)
      (riemannianBallOf g p R) :=
    contMDiffOn_coordinateValue (fun a => (h.smooth a).of_le (by simp))
  have hU : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  apply lipschitzOnWith_of_differential_bound_on_double_ball g hg p
    (show 0 ≤ 1 + ε by linarith [h.tolerance_pos])
  · simpa only [hdouble] using hsm
  · intro x hx v
    rw [hdouble] at hx
    rw [mvfderiv_coordinateValue
      (fun a => ((h.smooth a).of_le (by simp)).contMDiffAt (hU.mem_nhds hx))]
    exact h.differential x hx v


/-- The same coordinate map obeys the upper distance bound on its inner ball,
with any requested tolerance at least its original splitting tolerance. -/
theorem IsHarmonicSplittingOnBall.dist_coordinateValue_le
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R δ) (hδε : δ ≤ ε) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    ∀ x ∈ Metric.ball p (R / 2), ∀ y ∈ Metric.ball p (R / 2),
      dist (coordinateValue u x) (coordinateValue u y) ≤ (1 + ε) * dist x y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro x hx y hy
  have hh := (h.lipschitzOnWith_half_ball hg).dist_le_mul x hx y hy
  rw [Real.coe_toNNReal _ (show 0 ≤ 1 + δ by linarith [h.tolerance_pos])] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end CheegerJiangNaber
