import Mathlib.Analysis.Normed.Group.Basic

/-! # Toy refutation check for (κ4a-i) `CentredLimitWindowLevelNbhdSurvivalStatement` (Lane C)

A static toy model of the window: the regular set is `R ⊆ ℝ⁴ × ℝ`, worldlines are static, and
`x` (at time `-1/2`) survives back to `t` if `(x, s) ∈ R` for all `s ∈ [t, -1/2]`. The level set
of `yinf` is `{x₂ = x₃ = 0}` (the `ℝ²`-factor coordinates are `x₂, x₃`), `q' = 0`.

* `levelSurvival_badR`, `not_nbhdSurvival_badR`: **without the product structure the
  conclusion fails.** One singular point `(0, 0, t + 3/4, 0)` per time `t` (a codimension-four
  slice singular set) approaches `q' = 0` off the level set as `t ↓ -3/4`. Every level point
  survives back to every `t > -3/4` (the analogue of `hsurv`), but every neighbourhood of `0`
  contains a non-level point `(0, 0, r, 0)` that dies at `t = r - 3/4 ∈ (-3/4, -1/2)`.
* `nbhdSurvival_of_invariant`: **with the product structure it holds.** If `R` is invariant under
  the `ℝ²`-translations in `x₂, x₃` (the splitting `ℛ ≅ ℛ' × ℝ²`, Bamler III l.7131), level
  survival gives survival of every point (translate to the level set and back).
* `badR_not_invariant`: the toy singular set is not `ℝ²`-invariant, so it is not a counterexample
  in the true limit; its `ℝ²`-saturation `{(0, 0)} × ℝ²` would meet the level set at `q'`.

So the faithful route to (κ4a-i) is through the `ℝ²`-splitting, as frozen in (A).
-/

namespace RicciFlowToy.NbhdSurvivalCheck

open Set

/-- Static survival in the toy: `x` stays regular on `[t, -1/2]`. -/
def Survives (R : Set ((Fin 4 → ℝ) × ℝ)) (x : Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∀ s ∈ Icc t (-1 / 2 : ℝ), (x, s) ∈ R

/-- The level set `{x₂ = x₃ = 0}`. -/
def Level : Set (Fin 4 → ℝ) := {x | x 2 = 0 ∧ x 3 = 0}

/-- Analogue of `hsurv`: level points survive back to every window time. -/
def LevelSurvival (R : Set ((Fin 4 → ℝ) × ℝ)) : Prop :=
  ∀ x ∈ Level, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Survives R x t

/-- Analogue of the conclusion of (κ4a-i) at `q' = 0`. -/
def NbhdSurvival (R : Set ((Fin 4 → ℝ) × ℝ)) : Prop :=
  ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (0 : Fin 4 → ℝ) ∈ U ∧
    ∀ x ∈ U, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), Survives R x t

/-- The point `(0, 0, r, 0)`. -/
def e2 (r : ℝ) : Fin 4 → ℝ := fun i => if i = 2 then r else 0

/-- The toy regular set: one singular point `(0, 0, t + 3/4, 0)` per time. -/
def badR : Set ((Fin 4 → ℝ) × ℝ) := {p | p.1 ≠ e2 (p.2 + 3 / 4)}

theorem levelSurvival_badR : LevelSurvival badR := by
  intro x hx t ht s hs h
  have h2 : x 2 = s + 3 / 4 := by simpa [e2] using congrFun h 2
  rw [hx.1] at h2
  linarith [hs.1, ht.1]

theorem continuous_e2 : Continuous e2 :=
  continuous_pi fun i => by
    by_cases h : i = 2
    · simpa [e2, h] using (continuous_id' : Continuous fun a : ℝ => a)
    · simpa [e2, h] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))

theorem not_nbhdSurvival_badR : ¬ NbhdSurvival badR := by
  rintro ⟨U, hU, h0, hsurv⟩
  have h0' : (0 : ℝ) ∈ e2 ⁻¹' U := by
    have : e2 0 = 0 := funext fun i => by simp [e2]
    simpa [this] using h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage continuous_e2) 0 h0'
  set r := min (ε / 2) (1 / 8) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr8 : r ≤ 1 / 8 := min_le_right _ _
  have hrU : e2 r ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrε)
  have ht : r - 3 / 4 ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
  exact hsurv _ hrU _ ht (r - 3 / 4) ⟨le_rfl, by linarith⟩ (by simp)

/-- `R` is invariant under the `ℝ²`-translations in `x₂, x₃`. -/
def Invariant (R : Set ((Fin 4 → ℝ) × ℝ)) : Prop :=
  ∀ p ∈ R, ∀ v : Fin 4 → ℝ, v 0 = 0 → v 1 = 0 → (p.1 + v, p.2) ∈ R

theorem nbhdSurvival_of_invariant (R : Set ((Fin 4 → ℝ) × ℝ)) (hR : Invariant R)
    (hL : LevelSurvival R) : NbhdSurvival R := by
  refine ⟨univ, isOpen_univ, mem_univ _, fun x _ t ht s hs => ?_⟩
  let v : Fin 4 → ℝ := fun i => if i = 2 ∨ i = 3 then x i else 0
  have hlev : x - v ∈ Level := ⟨by simp [v], by simp [v]⟩
  have h := hR _ (hL _ hlev t ht s hs) v (by simp [v]) (by simp [v])
  simpa using h

theorem badR_not_invariant : ¬ Invariant badR := by
  intro h
  have hp : ((0 : Fin 4 → ℝ), (-5 / 8 : ℝ)) ∈ badR := by
    intro h0
    have := congrFun h0 2
    norm_num [e2] at this
  have := h _ hp (e2 (1 / 8)) (by simp [e2]) (by simp [e2])
  apply this
  funext i
  by_cases h : i = 2 <;> norm_num [e2, h]

end RicciFlowToy.NbhdSurvivalCheck
