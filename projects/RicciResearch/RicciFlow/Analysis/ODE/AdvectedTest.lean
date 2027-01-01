/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Diffeomorph.InverseFamily
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A test function pulled back by the inverse flow satisfies the scalar
transport equation. -/

noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.ODE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse-flow test satisfies the actual differential transport
equation; the flow derivative is the given velocity field. -/
theorem deriv_inverse_flow_test_add_action_eq_zero
    (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)) (X : ℝ → ∀ x : M, TangentSpace I x)
    {U : Set ℝ} (hU : IsOpen U)
    (hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => (Φ p.1).symm p.2) (U ×ˢ univ))
    (hflow : ∀ t ∈ U, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ t x))))
    (f : C^∞⟮I, M; ℝ⟯) {t : ℝ} (ht : t ∈ U) (y : M) :
    deriv (fun s => f ((Φ s).symm y)) t +
      mvfderiv I (fun z => f ((Φ t).symm z)) y (X t y) = 0 := by
  let x := (Φ t).symm y
  let F (p : ℝ × M) := f ((Φ p.1).symm p.2)
  have hxy : Φ t x = y := (Φ t).apply_symm_apply y
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (t, Φ t x) :=
    (f.contMDiff.comp_contMDiffOn hinv).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩) |>.mdifferentiableAt (by simp)
  have hp := (hasMFDerivAt_id t).prodMk (hflow t ht x)
  have hc := hF.hasMFDerivAt.comp t hp
  have hid : (F ∘ fun s => (id s, Φ s x)) = fun _ => f x := by
    funext s
    exact congrArg f ((Φ s).symm_apply_apply x)
  have hz : (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (t, Φ t x))
      (1, X t (Φ t x)) = 0 := by
    have he := congrArg (fun L => L (1 : ℝ)) hc.mfderiv
    rw [hid, mfderiv_const] at he
    change (0 : ℝ) = (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (t, Φ t x))
      (1, (1 : ℝ) • X t (Φ t x)) at he
    rw [one_smul] at he
    exact he.symm
  erw [mfderiv_prod_eq_add_apply hF] at hz
  have htderiv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => F (s, Φ t x)) t) (1 : ℝ) =
      deriv (fun s => F (s, Φ t x)) t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun s => F (s, Φ t x)) t 1 = deriv (fun s => F (s, Φ t x)) t
    exact fderiv_apply_one_eq_deriv
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => F (s, Φ t x)) t) (1 : ℝ) +
    (mfderiv I 𝓘(ℝ, ℝ) (fun z => F (t, z)) (Φ t x)) (X t (Φ t x)) = 0 at hz
  rw [htderiv, hxy] at hz
  exact hz

end RicciFlow.Analysis.ODE
