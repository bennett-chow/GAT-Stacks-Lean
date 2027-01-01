/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundConjugateLocal

/-! # Uniformly smooth families from a fixed smooth function and converging parameters

Generic input for the parabolic interior estimate along a blow-up sequence. If `H` is a fixed
smooth function of a parameter `π` and a point `x`, smooth on an open set `V`, and `π n → π₀`,
then `x ↦ H (π n, x)` is eventually uniformly smooth on `W`, provided `V` contains
`closedBall π₀ ε × Q` for every compact `Q ⊆ W` and some `ε > 0`, and eventually
`(π n, x) ∈ V` for `x ∈ W` (`eventuallyUniformlySmoothOnVec_param`).

The proof is the proved composition lemma `EventuallyUniformlySmoothOnVec.comp` with the inner
family `x ↦ (π n, x)`, whose jets are bounded uniformly since `π n` is bounded
(`EventuallyUniformlySmoothOnVec.seq_const`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Heat.ParabolicInterior

variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace EventuallyUniformlySmoothOnVec

/-- A sequence of constants, eventually bounded, is eventually uniformly smooth. -/
theorem seq_const {W : Set X} {c : ℕ → Y} {C : ℝ} (hc : ∀ᶠ n in atTop, ‖c n‖ ≤ C) :
    EventuallyUniformlySmoothOnVec W (fun n (_ : X) => c n) := by
  refine ⟨Eventually.of_forall fun _ => contDiffOn_const, fun Q _ _ m => ⟨max C 0, ?_⟩⟩
  filter_upwards [hc] with n hn x _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [norm_iteratedFDeriv_zero]
    exact hn.trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne hm.ne' (c n)]
    simp

end EventuallyUniformlySmoothOnVec

/-- **A fixed smooth function along converging parameters.** -/
theorem eventuallyUniformlySmoothOnVec_param [ProperSpace P] {W : Set X} (hW : IsOpen W)
    {V : Set (P × X)} (hV : IsOpen V) {H : P × X → Y} (hH : ContDiffOn ℝ ∞ H V)
    {π : ℕ → P} {π₀ : P} (hπ : Tendsto π atTop (𝓝 π₀))
    (hmap : ∀ᶠ n in atTop, ∀ x ∈ W, (π n, x) ∈ V)
    (hcomp : ∀ Q, IsCompact Q → Q ⊆ W → ∃ ε : ℝ, 0 < ε ∧ closedBall π₀ ε ×ˢ Q ⊆ V) :
    EventuallyUniformlySmoothOnVec W (fun n x => H (π n, x)) := by
  have hb : ∀ᶠ n in atTop, ‖π n‖ ≤ ‖π₀‖ + 1 := by
    filter_upwards [hπ.eventually (Metric.ball_mem_nhds π₀ one_pos)] with n hn
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hn)
    linarith
  have hJ : EventuallyUniformlySmoothOnVec W (fun n (x : X) => (π n, x)) :=
    EventuallyUniformlySmoothOnVec.prodMk hW (EventuallyUniformlySmoothOnVec.seq_const hb)
      (EventuallyUniformlySmoothOnVec.const hW contDiffOn_id)
  have h := EventuallyUniformlySmoothOnVec.comp hW hV
    (EventuallyUniformlySmoothOnVec.const hV hH) hJ
    (hmap.mono fun n hn x hx => hn x hx) fun Q hQ hQW => by
      obtain ⟨ε, hε, hεV⟩ := hcomp Q hQ hQW
      refine ⟨closedBall π₀ ε ×ˢ Q, (isCompact_closedBall _ _).prod hQ, hεV, ?_⟩
      filter_upwards [hπ.eventually (Metric.closedBall_mem_nhds π₀ hε)] with n hn x hx
      exact ⟨hn, hx⟩
  exact h

end RicciFlow.Analysis.Heat.ParabolicInterior
