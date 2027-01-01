/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalClockLie
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Locality of the tensor equation in a chart

Open restriction preserves both sides of the Lie formulation of the stable
tensor equation. This lets smooth extensions of chart coefficients be tested
using a uniformizing neighborhood at each spatial point.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2
local notation "Vec" => ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem tensorLieAlong_restrictOpen (g : Metric) (A : Two) (X : Vec)
    (O : TopologicalSpace.Opens M) (x : O) (u v : TangentSpace I x) :
    tensorLieAlong (g.restrictOpen O) (restrictOpen0S 2 (V := O) A) (restrictOpenTangentSection O X)
      x u v = tensorLieAlong g A X (x : M) u v := by
  have hc (w : TangentSpace I x) :
      LeviCivita (g.restrictOpen O) (restrictOpenTangentSection O X) x w =
      LeviCivita g X (x : M) w := metricCov_restrictOpen_globalSection g O X x w
  unfold tensorLieAlong
  rw [Tensor.cov_step_restrict_open, hc, hc, restrictOpenTangentSection_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem lichnerowiczValue_restrictOpen (g : Metric) (A : Two) (O : TopologicalSpace.Opens M)
    (x : O) (u v : TangentSpace I x) :
    lichnerowiczValue (g.restrictOpen O) (restrictOpen0S 2 (V := O) A) x u v =
      lichnerowiczValue g A (x : M) u v := by
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis g (x : M)
  have hbr (i j) : (g.restrictOpen O).inner x (b i) (b j) = if i = j then 1 else 0 := hb i j
  have hr (w : TangentSpace I x) : ricciSharp (g.restrictOpen O) x w = ricciSharp g (x : M) w := by
    simpa only [mfderiv_subtype_val_apply] using Curvature.ricciSharp_restrictOpen g O x w
  have hRm (a b c d : TangentSpace I x) : metricRm04StandardAt (g.restrictOpen O) x a b c d =
      metricRm04StandardAt g (x : M) a b c d := by
    simpa only [mfderiv_subtype_val_apply] using metricRm04StandardAt_restrictOpen g O x a b c d
  rw [lichnerowiczValue_eq_frame _ _ x b hbr, lichnerowiczValue_eq_frame g A (x : M) b hb u v]
  simp only [frameLichnerowicz, hr, hRm, zero_drift_roughLaplacian,
    rough_tensor_trace_in_basis (g.restrictOpen O) b hbr, rough_tensor_trace_in_basis g b hb,
    Tensor.cov_step_restrict_open]
  rfl

end BryantLaw
