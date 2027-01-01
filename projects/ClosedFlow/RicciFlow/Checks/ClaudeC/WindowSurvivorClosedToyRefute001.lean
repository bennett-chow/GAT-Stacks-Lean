import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Toy refutation check for (A-closed) `CentredLimitWindowComponentClosedStatement` (Lane C)

Static toy, as in `NbhdSurvivalToyRefute001.lean`: the regular set is `R ⊆ ℝ⁴ × ℝ`, worldlines
are static, the `ℝ²`-factor coordinates are `x₂, x₃`, the level set is `{x₂ = x₃ = 0}`. A point
`z = (x, s)` is a window survivor if `(x, s') ∈ R` for all `s' ∈ (-3/4, -1/2)`.

`Rb`: the plane `{x₀ = x₁ = 0}` is singular from time `-3/5` on (inside the window).

* `invariant_Rb`: `Rb` **is** `ℝ²`-invariant (the product structure holds).
* `levelSurvival_Rb`: every *regular* level point at `-1/2` survives the window (the analogue
  of `hsurv`, which quantifies over the chart carrier, i.e. regular points only).
* `not_closed_survivors_Rb`: the window survivors are **not** relatively closed in the window
  regular region: `(0, -7/10)` is regular, a limit of survivors, and not a survivor.
* `levelRegular_not_closed_Rb`: what excludes it in (A-closed) is `hfib`: the regular level set
  at `-1/2` (the punctured plane) is not closed, so its balls are not compact.

Verdict: (A-closed) is not refuted, but the `ℝ²`-splitting alone does not prove it. The route
must use `hfib`, the completeness of `Σ⁰`, as its docstring's step (ii) does. This complements
`NbhdSurvivalToyRefute001.lean`, where the product structure was missing.
-/

namespace RicciFlowToy.WindowSurvivorClosedCheck

open Set Filter Topology

/-- The toy regular set: the plane `{x₀ = x₁ = 0}` is singular from time `-3/5` on. -/
def Rb : Set ((Fin 4 → ℝ) × ℝ) := {p | p.2 < -3 / 5 ∨ p.1 0 ≠ 0 ∨ p.1 1 ≠ 0}

/-- Window survival of a static worldline. -/
def WinSurv (R : Set ((Fin 4 → ℝ) × ℝ)) (z : (Fin 4 → ℝ) × ℝ) : Prop :=
  ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), (z.1, s) ∈ R

/-- The window survivors at window times. -/
def Survivors (R : Set ((Fin 4 → ℝ) × ℝ)) : Set ((Fin 4 → ℝ) × ℝ) :=
  {z | z.2 ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) ∧ WinSurv R z}

theorem invariant_Rb : ∀ p ∈ Rb, ∀ v : Fin 4 → ℝ, v 0 = 0 → v 1 = 0 → (p.1 + v, p.2) ∈ Rb := by
  intro p hp v h0 h1
  simpa [Rb, h0, h1] using hp

theorem levelSurvival_Rb : ∀ x : Fin 4 → ℝ, x 2 = 0 → x 3 = 0 → (x, (-1 / 2 : ℝ)) ∈ Rb →
    WinSurv Rb (x, -1 / 2) := by
  intro x _ _ hx s _
  rcases hx with h | h
  · norm_num at h
  · exact Or.inr h

/-- The point `(r, 0, 0, 0)`. -/
def e0 (r : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then r else 0

theorem continuous_e0 : Continuous e0 :=
  continuous_pi fun i => by
    by_cases h : i = 0
    · simpa [e0, h] using (continuous_id' : Continuous fun a : ℝ => a)
    · simpa [e0, h] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))

theorem e0_zero : e0 0 = 0 := funext fun i => by simp [e0]

theorem not_closed_survivors_Rb :
    ((0 : Fin 4 → ℝ), (-7 / 10 : ℝ)) ∈ Rb ∧
    ((0 : Fin 4 → ℝ), (-7 / 10 : ℝ)) ∈ closure (Survivors Rb) ∧
    ((0 : Fin 4 → ℝ), (-7 / 10 : ℝ)) ∉ Survivors Rb := by
  refine ⟨Or.inl (by norm_num), ?_, ?_⟩
  · have ht : Tendsto (fun r : ℝ => (e0 r, (-7 / 10 : ℝ))) (𝓝[>] 0)
        (𝓝 ((0 : Fin 4 → ℝ), (-7 / 10 : ℝ))) := by
      have := ((continuous_e0.prodMk
        (continuous_const : Continuous fun _ : ℝ => (-7 / 10 : ℝ))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [e0_zero] using this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ⟨⟨by norm_num, by norm_num⟩, fun s _ => Or.inr (Or.inl ?_)⟩
    simp [e0, hr.ne']
  · rintro ⟨-, hs⟩
    rcases hs (-11 / 20) ⟨by norm_num, by norm_num⟩ with h | h | h
    · norm_num at h
    · exact h rfl
    · exact h rfl

theorem levelRegular_not_closed_Rb :
    ¬ IsClosed {x : Fin 4 → ℝ | x 2 = 0 ∧ x 3 = 0 ∧ (x, (-1 / 2 : ℝ)) ∈ Rb} := by
  intro hc
  have ht : Tendsto e0 (𝓝[>] 0) (𝓝 (0 : Fin 4 → ℝ)) := by
    have := (continuous_e0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [e0_zero] using this
  have hmem := hc.mem_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ⟨by simp [e0], by simp [e0], Or.inr (Or.inl ?_)⟩
    simp [e0, hr.ne'])
  rcases hmem.2.2 with h | h | h
  · norm_num at h
  · exact h rfl
  · exact h rfl

end RicciFlowToy.WindowSurvivorClosedCheck
