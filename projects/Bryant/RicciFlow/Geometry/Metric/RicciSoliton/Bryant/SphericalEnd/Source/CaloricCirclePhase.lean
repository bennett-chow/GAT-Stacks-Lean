/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CaloricParallelHeight
import RicciFlow.Analysis.Parabolic.HeatResidualComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # An exact circle-valued heat identity gives a parallel local phase -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem orthogonal_heat_equations {K θ e d : ℝ}
    (hc : -Real.sin θ * d + Real.cos θ * e = K * Real.cos θ)
    (hs : Real.cos θ * d + Real.sin θ * e = K * Real.sin θ) : e = K ∧ d = 0 := by
  have hid := Real.sin_sq_add_cos_sq θ
  constructor
  · linear_combination Real.cos θ * hc + Real.sin θ * hs + (K-e) * hid
  · linear_combination Real.cos θ * hs - Real.sin θ * hc - d * hid

omit [I.Boundaryless] [T2Space M] in
/-- If sine and cosine of a smooth local phase solve the same linear heat
equation with constant zero-order potential, the phase itself is caloric
and its squared gradient is that potential. -/
theorem phase_caloric_of_circle_equations {g : SmoothRiemannianMetric I M} {u : ℝ → M → ℝ}
    {t : ℝ} (x : M) {K : ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    (ht : DifferentiableAt ℝ (fun r => u r x) t)
    (hc : HasDerivAt (fun r => Real.cos (u r x))
      (laplacian (LeviCivita g) g (fun y => Real.cos (u t y)) x + K * Real.cos (u t x)) t)
    (hs : HasDerivAt (fun r => Real.sin (u r x))
      (laplacian (LeviCivita g) g (fun y => Real.sin (u t y)) x + K * Real.sin (u t x)) t) :
    normGradSqFun g (u t) x = K ∧ HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x) t := by
  have C := heat_residual_comp g u (φ := Real.cos) Real.contDiff_cos x hu ht
  have S := heat_residual_comp g u (φ := Real.sin) Real.contDiff_sin x hu ht
  have hneg : deriv (fun z => -Real.sin z) (u t x) = -Real.cos (u t x) :=
    (Real.hasDerivAt_sin _).neg.deriv
  rw [hc.deriv, Real.deriv_cos', hneg] at C
  rw [hs.deriv, Real.deriv_sin, Real.deriv_cos] at S
  obtain ⟨he,hd⟩ := orthogonal_heat_equations (θ := u t x)
    (d := deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x)
    (e := normGradSqFun g (u t) x) (K := K) (by linarith only [C]) (by linarith only [S])
  exact ⟨he, ht.hasDerivAt.congr_deriv (sub_eq_zero.mp hd)⟩

/-- In a Ricci-flow space-time chart, the local phase of such a bounded
complex heat mode has parallel gradient of squared length `K`. -/
theorem parallel_phase_of_circle_equations {J U : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : IsRicciFlowOn g J)
    (hU : IsOpen U) (hUJ : U ⊆ interior J) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    {K : ℝ} (hc : ∀ t ∈ U, ∀ x, HasDerivAt (fun r => Real.cos (u r x))
      (laplacian (LeviCivita (g t)) (g t) (fun y => Real.cos (u t y)) x + K * Real.cos (u t x)) t)
    (hs : ∀ t ∈ U, ∀ x, HasDerivAt (fun r => Real.sin (u r x))
      (laplacian (LeviCivita (g t)) (g t) (fun y => Real.sin (u t y)) x + K * Real.sin (u t x)) t)
    {t : ℝ} (ht : t ∈ U) (x : M) :
    normGradSqFun (g t) (u t) x = K ∧ ∀ v w : TangentSpace I x, hessFun (g t) (u t) x v w = 0 := by
  have hh (r : ℝ) (hr : r ∈ U) (y : M) := by
    have hsm (p : M) := hu.contMDiffAt (x := (r,p))
      ((hU.prod isOpen_univ).mem_nhds ⟨hr,mem_univ p⟩)
    have hspace : ContMDiff I 𝓘(ℝ) 2 (u r) := fun p =>
      ((hsm p).comp p (contMDiff_const.prodMk contMDiff_id).contMDiffAt).of_le (by simp)
    have htime : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun q => u q y) r :=
      (hsm y).comp r (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact phase_caloric_of_circle_equations y hspace
      ((contMDiffAt_iff_contDiffAt.mp htime).differentiableAt (by simp)) (hc r hr y) (hs r hr y)
  exact ⟨(hh t ht x).1, hessFun_eq_zero_of_caloric_constant_energy hg hU hUJ hu
    (fun r hr y => (hh r hr y).2) (fun r hr y => (hh r hr y).1) ht x⟩

end BryantBlueprint.SphericalEnd
