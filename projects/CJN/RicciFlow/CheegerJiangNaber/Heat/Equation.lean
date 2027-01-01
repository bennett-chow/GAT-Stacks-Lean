/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.LogDensity

/-! The normalized logarithmic heat equation with the actual Levi-Civita
Laplacian and the dimension-dependent time term.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

omit [I.Boundaryless] in
/-- The normalization changes the spatial Laplacian only by a sign. -/
theorem PositiveHeatKernel.laplacian_heatLogDensity (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    laplacian (LeviCivita g) g (heatLogDensity n K.density t x) y =
      -laplacian (LeviCivita g) g (fun z => Real.log (K.density t x z)) y := by
  have hl := K.log_smooth ht x
  have hmd := hl.mdifferentiable (by simp)
  have hgrad : MDiffAt (T% fun z => gradientFun g (fun w => Real.log (K.density t x w)) z) y :=
    (gradientFun_contMDiffAt g (hl y)).mdifferentiableAt (by simp)
  unfold heatLogDensity
  rw [laplacian_sub_const (LeviCivita g) g
    (f := fun z => -Real.log (K.density t x z))
    ((n : ℝ) / 2 * Real.log (4 * Real.pi * t)) (fun z => (hmd z).neg) y]
  have heq : (fun z => -Real.log (K.density t x z)) =
      (-1 : ℝ) • (fun z => Real.log (K.density t x z)) := by
    ext z
    simp
  rw [heq, laplacian_const_smul (LeviCivita g) g (-1) hmd hgrad]
  ring

/-- The exact equation `∂ₜf = Δf - |∇f|² - n/(2t)` for the normalized
logarithmic heat density. This is pointwise and imposes no compactness. -/
theorem PositiveHeatKernel.heatLogDensity_evolution (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => heatLogDensity n K.density s x y)
      (laplacian (LeviCivita g) g (heatLogDensity n K.density t x) y -
        g.inner y (gradFun g (heatLogDensity n K.density t x) y)
          (gradFun g (heatLogDensity n K.density t x) y) - (n : ℝ) / (2 * t)) t := by
  have hlog := K.log_evolution ht x y
  have hd := ((K.heat_equation t ht x y).log (K.density_ne_zero ht x y)).deriv
  rw [hd] at hlog
  apply (K.hasDerivAt_heatLogDensity n ht x y).congr_deriv
  rw [K.laplacian_heatLogDensity n ht x y, K.grad_heatLogDensity n ht x y]
  simp only [map_neg, neg_apply, neg_neg]
  linarith only [hlog]

end CheegerJiangNaber
