/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Evolution
import RicciFlow.Analysis.Parabolic.LocalLiYau.LogEquation

/-! # The parameter-two Li--Yau inequality under pointwise Ricci control -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The actual parameter-two heat quantity retains the squared combination
of itself and the logarithmic gradient energy. Ricci control is required only
at this point, as needed by the local cutoff maximum argument. -/
theorem liYauQuantity_two_evolution_inequality
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) {κ : ℝ}
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    deriv (fun s => liYauQuantityWithParameter g 2 (fun τ y => Real.log (u τ y)) s x) t -
      laplacian (LeviCivita g) g
        (fun y => liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) t y) x ≤
    2 * g.inner x (gradientFun g (fun y => Real.log (u t y)) x)
      (gradientFun g
        (fun y => liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) t y) x) -
      (1 / (2 * (Module.finrank ℝ E : ℝ))) *
        (liYauQuantityWithParameter g 2 (fun τ y => Real.log (u τ y)) t x +
          normGradSqFun g (fun y => Real.log (u t y)) x) ^ 2 +
      2 * κ * normGradSqFun g (fun y => Real.log (u t y)) x := by
  have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u t y)) :=
    DifferentialGeometry.Analysis.Parabolic.Moser.contMDiff_log_of_pos_slice
      (hslice t (D.regular_subset ht)) (hpos t (D.regular_subset ht))
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hid := liYauQuantityWithParameter_evolution_identity g 2 u hu hslice hpos hpde ht x
  have heq := liYauQuantityWithParameter_log_equation g 2 u hslice hpos ht (hpde t ht x)
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at heq
  have hsquare := congrArg (fun z : ℝ => z ^ 2) heq
  have htrace := laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hlog x
  rw [← laplacian_levi_eq g hlog x] at htrace
  have hH : (1 / (2 * (Module.finrank ℝ E : ℝ))) *
      (liYauQuantityWithParameter g 2 (fun τ y => Real.log (u τ y)) t x +
        normGradSqFun g (fun y => Real.log (u t y)) x) ^ 2 ≤
      2 * chartHessFrobeniusSq g (fun y => Real.log (u t y)) x := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ (mul_pos (by norm_num) hn)).2
    nlinarith only [hsquare, htrace]
  have hR := hRic (gradientFun g (fun y => Real.log (u t y)) x)
  change -κ * normGradSqFun g (fun y => Real.log (u t y)) x ≤ _ at hR
  rw [hid]
  linarith

end RicciFlow.Analysis.Parabolic
