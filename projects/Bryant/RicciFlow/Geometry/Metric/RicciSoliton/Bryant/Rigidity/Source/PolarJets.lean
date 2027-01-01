/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceScalar
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.DirectionalJets

/-! # Polynomial bounds in normal-flow and Cartesian coordinates

The direction variable uses the radially constant extension from the unit sphere near
that sphere. Thus a single product map on an annulus represents the compact angular
variable, and the Cartesian change of variables is `x ↦ (‖x‖, x / ‖x‖)`.
-/

noncomputable section
open Filter Set Topology
open scoped ContDiff
open DifferentialGeometry
namespace BryantBlueprint

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem PolynomialJetGrowth.prodMk {f : E → F} {g : E → G}
    (hf : PolynomialJetGrowth f) (hg : PolynomialJetGrowth g)
    (hs : ∀ᶠ x in comap (norm : E → ℝ) atTop, ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x) :
    PolynomialJetGrowth (fun x => (f x, g x)) := by
  intro n
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨b, hb⟩ := hg n
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, hs, tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x h₁ h₂ hd hr
  intro j hj
  rw [iteratedFDeriv_prodMk hd.1 hd.2 (by simp), ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((h₁ _ hj).trans (pow_le_pow_right₀ hr (le_max_left ..)))
    ((h₂ _ hj).trans (pow_le_pow_right₀ hr (le_max_right ..)))

namespace NormalEndChart

def radialParameter (x : Euc 4) : ℝ × Euc 4 := (‖x‖, radialDirection x)

theorem radialParameter_smoothAt {x : Euc 4} (hx : 0 < ‖x‖) :
    ContDiffAt ℝ ∞ radialParameter x := by
  have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx)
  exact hn.prodMk ((hn.inv hx.ne').smul contDiffAt_id)

theorem polynomialJetGrowth_radialParameter : PolynomialJetGrowth radialParameter := by
  apply polynomialJetGrowth_norm.prodMk polynomialJetGrowth_radialDirection
  filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
  have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx)
  exact ⟨hn, (hn.inv hx.ne').smul contDiffAt_id⟩

/-- Polynomial mixed derivatives on the transported product end, tested only on the
unit directions, suffice after passage to Cartesian coordinates. -/
theorem polynomialJetGrowth_of_polar {U : Set (ℝ × Euc 4)} (hU : IsOpen U)
    {H : ℝ × Euc 4 → F} (hH : ContDiffOn ℝ ∞ H U)
    {s : ℝ} (hs : 0 ≤ s) (hm : ∀ x : Euc 4, s < ‖x‖ → radialParameter x ∈ U)
    (h : ∀ n : ℕ, ∃ m : ℕ, ∀ᶠ t : ℝ in atTop, ∀ θ : Euc 4, ‖θ‖ = 1 →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j H (t, θ)‖ ≤ t ^ m) :
    PolynomialJetGrowth (H ∘ radialParameter) := by
  let V := {x : Euc 4 | s < ‖x‖}
  apply polynomialJetGrowth_radialParameter.comp_of_bounds
    (U := V) (isOpen_lt continuous_const continuous_norm) hU
    (tendsto_comap.eventually_gt_atTop s)
    (fun x hx => (radialParameter_smoothAt (hs.trans_lt hx)).contDiffWithinAt) hH
    (fun x hx => hm x hx)
  intro n
  obtain ⟨m, hb⟩ := h n
  refine ⟨m, ?_⟩
  filter_upwards [tendsto_comap.eventually hb, tendsto_comap.eventually_gt_atTop (0 : ℝ)]
    with x hx hp
  exact hx _ (norm_radialDirection hp)

end NormalEndChart
end BryantBlueprint
