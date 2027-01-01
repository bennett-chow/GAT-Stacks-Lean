/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Reconstruction
import RicciFlow.Geometry.Metric.RicciSoliton.RadialLocalTensors

/-! # Actual local steady geometry from constructed Bryant profiles

The metric and potential are outputs from the original prescribed parameters.
All formulas refer to the same original profiles and actual tensor witnesses.
These bounded open-ball models carry no global completeness assertion.
-/
noncomputable section
open Set
open scoped Manifold ContDiff InnerProductSpace
namespace BryantProfile
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual smooth steady metrics and potentials in dimension three, constructed
from the prescribed radial first derivative and potential value. The same original
profiles realize the metric, potential, Ricci tensor and Hessian at every point. -/
theorem exists_local_steady_metric (k b : ℝ) (hdim : Module.finrank ℝ E = 3) :
    ∃ (R : ℝ) (hR : 0 < R) (A B : ℝ → ℝ),
      ContDiffOn ℝ ∞ A (Ioo (-(R ^ 2)) (R ^ 2)) ∧
      ContDiffOn ℝ ∞ B (Ioo (-(R ^ 2)) (R ^ 2)) ∧
      A 0 = 1 ∧ B 0 = b ∧ HasDerivAt A k 0 ∧ HasDerivAt B (6 * k) 0 ∧
      (∀ s ∈ Icc (-(R ^ 2)) (R ^ 2), 1 / 2 ≤ A s) ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯),
        (∀ (x : U) (v w : E),
          g.inner x v w = radialOriginBilinearField A (x : E) v w) ∧
        (∀ x : U, f x = B (‖(x : E)‖ ^ 2)) ∧
        metricScalarAt g ⟨0, Metric.mem_ball_self hR⟩ = -36 * k ∧
        gradientRicciSoliton g f 0 ∧
        (∀ (x : U) (v w : E),
          let s := ‖(x : E)‖ ^ 2
          ricciTensor g x v w =
            (radialOriginRadialRmCoeff A s + radialOriginTangentialRmCoeff A s / A s ^ 2) *
              ⟪v, w⟫_ℝ +
            (radialOriginMixedRmCoeff A s +
              radialOriginQuotient A s * radialOriginRadialRmCoeff A s) / A s ^ 2 *
                ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ) ∧
        (∀ (x : U) (v w : E),
          let s := ‖(x : E)‖ ^ 2
          hessFun g f x v w =
            2 * A s * radialProfileSlope A s * deriv B s * ⟪v, w⟫_ℝ +
              (4 * deriv (deriv B) s + 2 * deriv B s * radialOriginConnectionCoeff A s) *
                ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ) := by
  obtain ⟨d, hd, A, B, hA, hB, hA0, hB0, hAd, hBd, hbound, hres⟩ :=
    exists_local_profiles k b
  obtain ⟨R, hR, hRd, _, g, f, hgram, hval, hscalar, hsteady, hric, hhess⟩ :=
    exists_local_radial_metric_potential_tensors (E := E) A B hd hA hB hA0
  have hsub : Ioo (-(R ^ 2)) (R ^ 2) ⊆ Ioo (-d) d := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨R, hR, A, B, hA.mono hsub, hB.mono hsub, hA0, hB0, hAd, hBd, ?_,
    g, f, hgram, hval, ?_, ?_, ?_, hhess⟩
  · intro s hs
    exact hbound s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [hscalar, hdim, hAd.deriv]
    norm_num
  · apply (hsteady hdim).mpr
    intro s hs hsR
    exact hres s ⟨by linarith, hsR.trans hRd⟩
  · intro x v w
    simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) - 2 = 1 by norm_num, one_mul] using hric x v w

/-- A genuine local normalized steady soliton exists with scalar curvature one
at the tip and potential zero there. No metric or profile is an input. -/
theorem exists_normalized_local_steady_metric (hdim : Module.finrank ℝ E = 3) :
    ∃ (R : ℝ) (hR : 0 < R),
      let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯),
        metricScalarAt g ⟨0, Metric.mem_ball_self hR⟩ = 1 ∧
        f ⟨0, Metric.mem_ball_self hR⟩ = 0 ∧ gradientRicciSoliton g f 0 := by
  obtain ⟨R, hR, A, B, _, _, _, hB0, _, _, _, g, f, _, hval, hscalar, hsteady, _, _⟩ :=
    exists_local_steady_metric (-1 / 36) 0 hdim
  refine ⟨R, hR, g, f, ?_, ?_, hsteady⟩
  · norm_num at hscalar ⊢
    exact hscalar
  · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), hB0] using
      hval ⟨0, Metric.mem_ball_self hR⟩

end BryantProfile
