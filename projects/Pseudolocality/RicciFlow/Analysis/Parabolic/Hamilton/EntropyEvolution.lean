/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.QuotientInformation

/-! # Actual Hamilton entropy density and its heat-with-potential evolution -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic

/-- The entropy density relative to a fixed amplitude. -/
def hamiltonEntropy (A z : ℝ) : ℝ := z * (Real.log A - Real.log z)

theorem hamiltonEntropy_eq_log_div {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    hamiltonEntropy A z = z * Real.log (A / z) := by
  rw [Real.log_div hA.ne' hz.ne']
  rfl

theorem hamiltonEntropy_nonneg {A z : ℝ} (hz : 0 < z) (hAz : z ≤ A) :
    0 ≤ hamiltonEntropy A z := by
  exact mul_nonneg hz.le (sub_nonneg.mpr (Real.log_le_log hz hAz))

theorem hasDerivAt_hamiltonEntropy (A : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (hamiltonEntropy A) (Real.log A - Real.log z - 1) z := by
  have h := (hasDerivAt_id z).mul ((hasDerivAt_const z (Real.log A)).sub
    (Real.hasDerivAt_log hz))
  convert h using 1
  · rfl
  · dsimp
    field_simp
    ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The actual entropy density has positive information production and the
exact potential terms. The amplitude is constant, and no bound or mass law for
the solution is used in this local identity. -/
theorem potential_hamilton_entropy_evolution
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (A : ℝ) {t : ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (q : M → ℝ) (x : M) (hz : 0 < u t x)
    (htime : HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x - q x * u t x) t) :
    deriv (fun r => hamiltonEntropy A (u r x)) t -
      laplacian (LeviCivita g) g (fun y => hamiltonEntropy A (u t y)) x =
      g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) / u t x -
        q x * hamiltonEntropy A (u t x) + q x * u t x := by
  have he : deriv (hamiltonEntropy A) =ᶠ[𝓝 (u t x)]
      (fun z => Real.log A - Real.log z - 1) := by
    filter_upwards [eventually_ne_nhds hz.ne'] with z hzne
    exact (hasDerivAt_hamiltonEntropy A hzne).deriv
  have hd : HasDerivAt (deriv (hamiltonEntropy A)) (-(u t x)⁻¹) (u t x) := by
    have h := ((hasDerivAt_const (u t x) (Real.log A)).sub
      (Real.hasDerivAt_log hz.ne')).sub_const 1
    convert h.congr_of_eventuallyEq he using 1
    simp
  have hediff : ∀ᶠ z in 𝓝 (u t x), DifferentiableAt ℝ (hamiltonEntropy A) z := by
    filter_upwards [eventually_ne_nhds hz.ne'] with z hzne
    exact (hasDerivAt_hamiltonEntropy A hzne).differentiableAt
  have hlap := laplacian_comp_of_eventually_differentiable (LeviCivita g) g
    hediff hd.differentiableAt (Eventually.of_forall (hu.mdifferentiable (by simp)))
    ((gradientFun_smooth g hu).mdifferentiable (by simp) x)
  have ht := (hasDerivAt_hamiltonEntropy A hz.ne').comp t htime
  simp only [Function.comp_def] at ht
  rw [ht.deriv, hlap, (hasDerivAt_hamiltonEntropy A hz.ne').deriv, hd.deriv]
  unfold hamiltonEntropy
  field_simp
  ring

end RicciFlow.Analysis.Parabolic
