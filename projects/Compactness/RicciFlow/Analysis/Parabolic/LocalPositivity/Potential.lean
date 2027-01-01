/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.Persistence

/-! # Removing a globally lower-bounded potential

The local barrier argument follows the pinned strong maximum principle, using
compact sublevels rather than compactness of the ambient manifold.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `terminal_positivity_of_lower_bounded_potential` from
`scalar_strong_maximum_principle_time_dependent_metric_with_drift_and_potential` in
`Analysis/Parabolic/MaximumPrinciple/Scalar/Strong.lean`. Changes: the reduction by an exponential
weight is followed; the reduced statement is then obtained from the theorems of
`LocalPositivity/Spatial` (compact sublevel sets in place of a compact manifold).
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open SmoothBumpFunction
open scoped Manifold ContDiff Topology Pointwise
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A globally lower-bounded potential preserves terminal spreading and
initial-to-terminal positivity, with no bound on the solution. -/
theorem terminal_positivity_of_lower_bounded_potential
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (spacetimeSlab (M := M) T))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (spacetimeSlab (M := M) T))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc 0 T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc 0 T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      V t x * u t x ≤ parabolicOperatorWithDrift G T X u t x) :
    (∀ c : M, 0 < u T c → ∀ y : M, 0 < u T y) ∧
      (∀ c : M, 0 < u 0 c → ∀ y : M, 0 < u T y) := by
  let v : ℝ → M → ℝ := fun t x => Real.exp (-ell * t) * u t x
  have hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (spacetimeSlab T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hu_cont
  have hvnonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v t x :=
    fun t ht x => mul_nonneg (Real.exp_pos _).le (hu_nonneg t ht x)
  have hvtime : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun s => v s x) (Icc 0 T) t := by
    intro t ht htpos x
    exact ((differentiableAt_id.const_mul (-ell)).exp).differentiableWithinAt.mul
      (hu_time t ht htpos x)
  have hvspace : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v t) x := by
    intro t ht htpos x
    exact (hu_mdiff t ht htpos x).const_smul (Real.exp (-ell * t))
  have hvgrad : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      MDiffAt (T% fun y : M => gradientFun (G.metric t) (v t) y) x := by
    intro t ht htpos x
    have heq : (T% fun y : M => gradientFun (G.metric t) (v t) y) =
        (T% fun y : M => Real.exp (-ell * t) • gradientFun (G.metric t) (u t) y) := by
      funext y
      apply congrArg (fun z => (⟨y, z⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      exact gradientFun_const_smul (G.metric t) _ (hu_mdiff t ht htpos y)
    rw [heq]
    exact (hu_grad t ht htpos x).smul_const_section
  have hvsuper : ∀ t ∈ Icc 0 T, 0 < t → ∀ x,
      0 ≤ parabolicOperatorWithDrift G T X v t x := by
    intro t ht htpos x
    exact parabolic_exp_rescale_nonneg_of_potential G T hT ell X V u t ht
      (hu_mdiff t ht htpos) x (hu_grad t ht htpos x) (hu_time t ht htpos x)
      (hu_nonneg t ht x) (hV t ht x) (sub_nonneg.mpr (hu_super t ht htpos x))
  have hpos (t : ℝ) (x : M) : 0 < v t x ↔ 0 < u t x :=
    mul_pos_iff_of_pos_left (Real.exp_pos _)
  constructor
  · intro c hc y
    exact (hpos T y).mp (terminal_positive_everywhere_of_positive_at G hT X
      hgrad_cont hheat_cont v hvcont hvnonneg hvtime hvspace hvgrad hvsuper
      ((hpos T c).mpr hc) y)
  · intro c hc y
    have hvc := terminal_positive_at_of_initial_positive G hT X hgrad_cont hheat_cont
      v hvcont hvnonneg hvtime hvspace hvgrad hvsuper ((hpos 0 c).mpr hc)
    exact (hpos T y).mp (terminal_positive_everywhere_of_positive_at G hT X
      hgrad_cont hheat_cont v hvcont hvnonneg hvtime hvspace hvgrad hvsuper hvc y)

end RicciFlow.Analysis.Parabolic
