/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionBounds
import RicciFlow.Analysis.Elliptic.ResolutionFrame

/-! # Uniform ellipticity on a fixed regular set -/

open Filter Set

namespace Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {u : ℕ → X → ℝ}
  {h U : ℝ} {g : ℕ → X → Fin n → ℝ} {S : Set X}

/-- Normal frame identities, section norms, a pole and the local determinant
equation. The individual traces may have unrelated global bounds. Here F
includes the old potential term and the regularized background density. -/
def HasCoreData (u : ℕ → X → ℝ) (h : ℝ) (g : ℕ → X → Fin n → ℝ) (S : Set X) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (d : ℕ) (a D : Fin d → ℝ) (t : Fin d → X → ℝ) (δ : ℕ → ℝ)
    (ℓ : X → ℝ) (w : ℕ → X → H) (F : ℕ → X → ℝ) (A B c M m G : ℝ),
    0 ≤ A ∧ (∀ i, 0 ≤ D i) ∧ 0 < c ∧ 0 < m ∧
    (∀ i, Continuous (t i)) ∧ (∀ i x, t i x ∈ Icc 0 M) ∧
    (∀ i, ∀ x ∈ S, m ≤ t i x) ∧ (∀ j, δ j ∈ Ioc 0 1) ∧
    Continuous ℓ ∧ Tendsto ℓ (cocompact X) atBot ∧ (∀ x, ℓ x ≤ 0) ∧
    (∀ x ∈ S, -M ≤ ℓ x) ∧
    ∀ j, Continuous (u j) ∧ (∀ x, w j x ≠ 0) ∧ Continuous (fun x => ‖w j x‖ ^ 2) ∧
      BddAbove (range fun x => ‖w j x‖ ^ 2) ∧
      (∀ x, HasResolutionFrame (w j) a D (fun i z => log (t i z + δ j)) ℓ (u j)
        (δ j) (1 / (2 * h)) A B c x (g j x)) ∧
      ∀ x ∈ S, (∀ i, 0 < g j x i) ∧ F j x ≤ G ∧
        ∏ i, g j x i = exp (F j x + u j x / (2 * h))

/-- The two bounds are uniform in j. They may depend on the regular set,
the old input, the background and the positive step length. -/
theorem HasCoreData.elliptic (data : HasCoreData u h g S) (hh : 0 < h)
    (bound : ∀ j x, |u j x| ≤ U) :
    ∃ l b : ℝ, 0 < l ∧ ∀ j, ∀ x ∈ S, ∀ i, g j x i ∈ Icc l b := by
  obtain ⟨H, _, _, d, a, D, t, δ, ℓ, w, F, A, B, c, M, m, G, hA, costs, hc, hm,
    ct, size, away, scale, cl, pole, nonpos, below, all⟩ := data
  obtain ⟨V, E, corr⟩ := correction_bounds a hm ct size away scale
  let C := A + ∑ i, |a i| * D i
  let K := max 1 ((C + B + 1) / c)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have margin : C + B + 1 ≤ K * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  let T := coreTraceBound (1 / (2 * h)) K n V E M U
  have pos : 0 < T := by unfold T coreTraceBound; positivity
  let J := exp (G + U / (2 * h))
  refine ⟨1 / T, J * T ^ (Fintype.card (Fin n) - 1), by positivity, ?_⟩
  intro j x hx i
  obtain ⟨cu, hw, hs, finite, raw, eq⟩ := all j
  obtain ⟨cp, upper, lower⟩ := corr j
  choose frame inv using fun y => (raw y).trace (scale j).1 hA costs hK
  obtain ⟨hg, HF, det⟩ := eq x hx
  have hj : ∏ k, g j x k ≤ J := by
    rw [det]
    exact exp_le_exp.mpr (add_le_add HF (div_le_div_of_nonneg_right
      ((le_abs_self _).trans (bound j x)) (by positivity)))
  exact ellipticity_on_core hK margin hw hs finite cp cl cu pole upper nonpos
    (bound j) frame x (lower x hx) (below x hx) hg (inv x) hj i

end Real
