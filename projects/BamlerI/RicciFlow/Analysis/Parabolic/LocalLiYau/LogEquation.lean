/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Basic

/-! # The actual logarithmic heat equation for the parameterized quantity -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.Harnack
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The logarithmic heat equation identifies the combination needed by the
Hessian trace estimate. The heat equation is required only at the evaluation
point and no curvature hypothesis is imposed. -/
theorem liYauQuantityWithParameter_log_equation
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M) (α : ℝ)
    (u : ℝ → M → ℝ)
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    {t : ℝ} (ht : t ∈ D.regular) {x : M}
    (hpde : HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t) :
    liYauQuantityWithParameter g α (fun τ y => Real.log (u τ y)) t x +
      (α - 1) * normGradSqFun g (fun y => Real.log (u t y)) x =
      -α * laplacian (LeviCivita g) g (fun y => Real.log (u t y)) x := by
  have hlog (s : ℝ) (hs : s ∈ D.carrier) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u s y)) :=
    DifferentialGeometry.Analysis.Parabolic.Moser.contMDiff_log_of_pos_slice
      (hslice s hs) (hpos s hs)
  have hpd : HasDerivAt (fun s => u s x) (ΔG g ⟨u t, hslice t (D.regular_subset ht)⟩ x) t := by
    rw [← laplacian_levi_eq g (hslice t (D.regular_subset ht)) x]
    exact hpde
  have hQ := liYauQuantity_eq_neg_laplacian g u hslice hlog hpos ht hpd
  change liYauQuantity g (fun τ y => Real.log (u τ y)) t x =
    -ΔG g ⟨_, hlog t (D.regular_subset ht)⟩ x at hQ
  rw [← laplacian_levi_eq g (hlog t (D.regular_subset ht)) x] at hQ
  rw [liYauQuantityWithParameter_eq, hQ]
  change α * (-laplacian (LeviCivita g) g (fun y => Real.log (u t y)) x) -
    (α - 1) * normGradSqFun g (fun y => Real.log (u t y)) x +
    (α - 1) * normGradSqFun g (fun y => Real.log (u t y)) x = _
  ring

end RicciFlow.Analysis.Parabolic
