/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-!
# Eventual derivative bounds on terminal cylinders

Actual zeroth curvature bounds for a sequence of finite Ricci flows yield
uniform all-order bounds after the usual spatial and temporal margins.
The individual time domains may vary. No input flow must be ancient.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

universe u uE uH

namespace RicciFlow.Geometry.Flow.Compactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- A uniform zeroth curvature bound on the actual terminal `4R` cylinder
through times `[-2T,0]` produces every derivative order on the terminal
`R` cylinder through `[-T,0]`. The constants precede the eventual index;
only finite time-domain admissions and compact outer balls are assumed. -/
theorem exists_eventual_curvDerivNorm_bound_on_terminal_cylinder
    (X : PointedRiemannianSeq.{u, uE, uH} I) (D : ℕ → RealTimeInterval)
    (S : ∀ j, SolutionOn (I := I) (M := (X.obj j).M) (D j))
    (hS : ∀ j, IsSolutionOn (S j))
    {R T C : ℝ} (hR : 0 < R) (hT : 0 < T) (hC : 0 < C)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
    (hwindow : ∀ᶠ j in atTop,
      Icc (-2 * T) 0 ⊆ (D j).carrier ∧ Ioo (-2 * T) 0 ⊆ (D j).regular)
    (hcompact : ∀ᶠ j in atTop,
      IsCompact (riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint (4 * R)))
    (hcurv : ∀ᶠ j in atTop, ∀ v ∈ Icc (-2 * T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint (4 * R),
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      ∀ v ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNorm m ((S j).base.metric v) x ≤ B := by
  intro m
  let τ := T / 2
  let L := Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * C * (2 * T))
  let B := shiLocalUniformBound (Module.finrank ℝ E) m (C * τ)
    (((4 * R) / (4 * L)) * Real.sqrt C /
      (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * C * τ))) *
      C / Real.sqrt τ ^ m
  refine ⟨B, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hC.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  filter_upwards [hwindow, hcompact, hcurv] with j hjwindow hjcompact hjcurv
  have hcompactS : IsCompact (riemannianClosedBallOf ((S j).base.metric 0)
      (X.obj j).basepoint (4 * R)) := by simpa only [hterminal] using hjcompact
  have hcurvS : ∀ v ∈ Icc (-2 * T) 0,
      ∀ x ∈ riemannianClosedBallOf ((S j).base.metric 0) (X.obj j).basepoint (4 * R),
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2 := by
    simpa only [hterminal] using hjcurv
  have hshi := shi_curvDerivNorm_on_terminal_ball (S j) (hS j)
    (by linarith only [hT] : -2 * T < 0) hC (by positivity : 0 < 4 * R)
    hjwindow.1 hjwindow.2 (X.obj j).basepoint hcompactS hcurvS
  have htime : (-2 * T + 0) / 2 = -T := by ring
  have hgap : 2 * T / 4 = τ := by dsimp only [τ]; ring
  have hspan : 0 - -2 * T = 2 * T := by ring
  have hradius : 4 * R / 4 = R := by ring
  simpa only [htime, hgap, hspan, hradius, hterminal, B, L] using hshi m

end RicciFlow.Geometry.Flow.Compactness
