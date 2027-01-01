/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerForcing

/-! # Interchanging the direction and the line trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Scalar entries of a chart metric with the full three-slot
closedness identity. No inverse or curvature is required. -/
def nativeClosedChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (G : E → E → E → ℝ) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, ∀ a b, ContDiffAt ℝ ∞ (fun p => G p a b) z) ∧
    (∀ z ∈ U, ∀ a b, G z a b = G z b a) ∧
    (∀ z ∈ U, ∀ a b, G z (Complex.I • a) (Complex.I • b) = G z a b) ∧
    ∀ z ∈ U, ∀ a b u, fderiv ℝ (fun p => G p b u) z a =
      fderiv ℝ (fun p => G p a u) z b +
        fderiv ℝ (fun p => G p a (Complex.I • b)) z (Complex.I • u)

/-- The negative real line trace on either diagonal agrees. -/
def nativeKahlerSwapContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (G : E → E → E → ℝ), nativeClosedChart U G →
    ∀ z ∈ U, ∀ v w, nativeKahlerForcing (fun p => G p w w) v v z =
      nativeKahlerForcing (fun p => G p v v) w w z

/-- Differentiate closedness on the open set. In the four resulting
terms, exchange the derivative slots and the two metric slots together. -/
theorem native_kahler_swap : nativeKahlerSwapContract := by
  intro E _ _ U G h z hz v w
  obtain ⟨hu, hd, hs, _, hc⟩ := h
  let H := fun (x a b u : E) => fderiv ℝ (fderiv ℝ (fun p => G p b u)) z x a
  let T := fun (a b u p : E) => fderiv ℝ (fun q => G q b u) p a
  have he (a b u : E) : DifferentiableAt ℝ (T a b u) z ∧
      ∀ x : E, fderiv ℝ (T a b u) z x = H x a b u := by
    have h₂ := ((hd z hz b u).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    refine ⟨h₂.clm_apply (differentiableAt_const a), fun x => ?_⟩
    unfold T
    rw [fderiv_clm_apply h₂ (differentiableAt_const a)]
    simp [H]
  have expand (a b : E) : H a a b b =
      H a b a b + H a (Complex.I • b) a (Complex.I • b) := by
    have h₁ : T a b b =ᶠ[𝓝 z] T b a b + T (Complex.I • b) a (Complex.I • b) := by
      filter_upwards [hu.mem_nhds hz] with p hp using hc p hp a b b
    rw [← (he a b b).2 a, h₁.fderiv_eq, fderiv_add (he b a b).1 (he _ _ _).1,
      add_apply, (he b a b).2 a, (he _ _ _).2 a]
  have swap (a b : E) : H a b a b = H b a b a := by
    have h₁ : (fun p => G p a b) =ᶠ[𝓝 z] (fun p => G p b a) := by
      filter_upwards [hu.mem_nhds hz] with p hp using hs p hp a b
    unfold H
    rw [(h₁.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact (hd z hz b a).isSymmSndFDerivAt (by simp) a b
  change -(H v v w w + H (Complex.I • v) (Complex.I • v) w w) =
    -(H w w v v + H (Complex.I • w) (Complex.I • w) v v)
  rw [expand v w, expand (Complex.I • v) w, expand w v, expand (Complex.I • w) v,
    swap v w, swap v (Complex.I • w), swap (Complex.I • v) w,
    swap (Complex.I • v) (Complex.I • w)]
  ac_rfl

end DifferentialGeometry.PDE.RicciFlow
end
