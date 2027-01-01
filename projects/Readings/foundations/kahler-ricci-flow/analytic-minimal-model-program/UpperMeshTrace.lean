/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SubmeanTail

/-! # The upper trace at a continuous initial value

Use a compact model of the regular locus to localize the
submean inequalities. The probability densities need only be
bounded on each chosen patch in a second, finite volume.
-/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X K T : Type*} [MeasurableSpace X] [TopologicalSpace K]
  {μ ρ : Measure X} {q : X → K} {p : Filter T} {B M : ℝ} {t : T → ℝ}
  {u : T → ℕ → X → ℝ} {v : X → ℝ}

/-- A system of local submeans on a compact model. The small
errors d account separately for the initial oscillation and
the background correction. -/
def HasTraceMeans (p : Filter T) (q : X → K) (ρ : Measure X) (v : X → ℝ)
    (u : T → ℕ → X → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ y : K, ∃ W ∈ 𝓝 y, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ a in p, ∀ i x, q x ∈ W → ∃ σ : Measure X, IsProbabilityMeasure σ ∧
      (∀ A : Set X, σ.real A ≤ C * ρ.real A) ∧
      (∀ᵐ z ∂σ, v z ≤ v x + d) ∧ Integrable (u a i) σ ∧
      u a i x ≤ (∫ z, u a i z ∂σ) + d

/-- The patch constants can depend on the prescribed accuracy.
Take the limit in time after choosing the finitely many patches. -/
theorem HasTraceMeans.upper [CompactSpace K] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (means : HasTraceMeans p q ρ v u) (ac : ρ ≪ μ) (ht : Tendsto t p (𝓝 0))
    (paths : ∀ᶠ a in p, ∀ i, HasTimedPath μ M (t a) v (u a i))
    (mv : Measurable v) (hb : 0 < B)
    (bound : ∀ᶠ a in p, ∀ i, Measurable (u a i) ∧ ∀ z, u a i z - v z ≤ B)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ a in p, ∀ i x, u a i x ≤ v x + ε := by
  let d := ε / 4
  have hd : 0 < d := by unfold d; positivity
  let good := fun A : Set K => ∀ᶠ a in p, ∀ i x, q x ∈ A → u a i x ≤ v x + ε
  suffices done : good univ from done.mono fun _ h i x => h i x trivial
  refine isCompact_univ.induction_on (p := good) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ h => h.elim
  · intro A D sub hd'
    filter_upwards [hd'] with a ha
    exact fun i x hx => ha i x (sub hx)
  · intro A D ha hd'
    filter_upwards [ha, hd'] with a h₁ h₂
    exact fun i x hx => hx.elim (h₁ i x) (h₂ i x)
  intro y _
  obtain ⟨W, hw, C, hc, data⟩ := means d hd y
  refine ⟨W, mem_nhdsWithin_of_mem_nhds hw, ?_⟩
  have small := small_mesh_excursions ac ht paths hd
    (show 0 < (d / B) / C by positivity)
  filter_upwards [small, data, bound] with a tail patch big
  intro i x hx
  obtain ⟨σ, prob, dom, osc, int, mean⟩ := patch i x hx
  have h := upper_of_submean_tail hd (big i).1 mv (big i).2 osc int mean
  have cost := (dom _).trans_lt ((lt_div_iff₀' hc).mp (tail i))
  have room := (lt_div_iff₀ hb).mp cost
  unfold d at h room
  linarith

end MeasureTheory
