/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChart

/-!
# Finite-regularity linearity of the actual generator

The canonical scalar generator preserves differences already for C2 inputs.
Potential regularity is unnecessary for this algebraic identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual differences commute with the canonical scalar generator for genuine
finite C2 functions; no smooth replacement is used. -/
theorem scalarGenerator_sub
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (x : M) :
    scalarGenerator g Q (f - h) x = scalarGenerator g Q f x - scalarGenerator g Q h x := by
  have hfd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    Eventually.of_forall fun y => (hf.contMDiffAt (x := y)).mdifferentiableAt (by decide)
  have hhd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y :=
    Eventually.of_forall fun y => (hh.contMDiffAt (x := y)).mdifferentiableAt (by decide)
  have hgf :=
    (gradientFun_contMDiffAt_one g (hf.contMDiffAt (x := x))).mdifferentiableAt one_ne_zero
  have hgh :=
    (gradientFun_contMDiffAt_one g (hh.contMDiffAt (x := x))).mdifferentiableAt one_ne_zero
  have hl : laplacian (LeviCivita g) g (f - h) x =
      laplacian (LeviCivita g) g f x - laplacian (LeviCivita g) g h x :=
    laplacian_sub_at (LeviCivita g) g hfd hhd hgf hgh
  simp only [scalarGenerator, hl, Pi.sub_apply]
  ring

end DifferentialGeometry.Geometry.Operator
