import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Toy refutation checks for `CentredLimitSpacetimeSplittingStatement` (Lane C)

Static toy models: the regular set is `R ⊆ ℝ⁴ × ℝ`, worldlines are static, and the `ℝ²`-factor
coordinates are `x₂, x₃`. `ToySplit R Ψ` records the clauses of `IsPastSpacetimeSplitting` at
times `< -1/2`: `R`-invariance, time preservation, action law, slice isometry, static worldlines go
to static worldlines (commuting with `∂_𝔱`), and the shift `ȳ ∘ Ψ_v = ȳ + v`.

* `toySplit_flat`: **not vacuous** — flat `ℝ⁴` with the translations satisfies every clause.
* `not_invariant_pointSingular`: **non-invariant singular set** — with one singular worldline
  `{0} × ℝ` the translations do not preserve `R`; the `regular` clause excludes it.
* `phiBad_*`: **non-isometric action** — `Φ((u, ȳ), v) = (e^{v₀} u₀, u₁, ȳ + v)` is a continuous
  action with the shift (the only hypotheses (α3a′) puts on its `Φ`) but is not an isometry. So
  "`Ψ` extends the (α3a′) binder `Φ`" would be false; the statement does not assert it.
* `drift_*`: **an action not commuting with `∂_𝔱`** — `Ψ_v(x, t) = (x + (1 - t) v, t)` is an
  isometric action preserving `R = ℝ⁴ × ℝ`, but moves static worldlines off themselves and breaks
  the shift; the `chart`/`timeConst` and `shift` clauses exclude it.
* `exitR_*` (**gap check**): `R = {t < -3/5} ∪ {(x₀, x₁) ≠ 0}` (the plane `{0} × ℝ²` becomes
  singular at `-3/5`). The translations satisfy every clause (`toySplit_exitR`), yet the
  worldline of `0` is regular at every time `< -3/5` and singular at `-3/5 < 0`
  (`exitR_firstExit`): a first exit time. So the splitting clauses do not give forward survival
  of worldlines, the content of `WeakBckwdsDevSurvivalFloorExitStatement` /
  `WeakBckwdsDevCaptureStaticLimitStatement` (the l.5826 endpoint gap).
-/

noncomputable section

namespace RicciFlowToy.SpacetimeSplittingCheck

open Set

/-- The `ℝ²`-factor embedding `v ↦ (0, 0, v₀, v₁)`. -/
def emb (v : Fin 2 → ℝ) : Fin 4 → ℝ := fun i => if i = 2 then v 0 else if i = 3 then v 1 else 0

/-- The coordinate `ȳ = (x₂, x₃)`. -/
def ybar (x : Fin 4 → ℝ) : Fin 2 → ℝ := fun a => if a = 0 then x 2 else x 3

/-- The translations. -/
def tr (v : Fin 2 → ℝ) (p : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ := (p.1 + emb v, p.2)

/-- The toy clauses of `IsPastSpacetimeSplitting`. -/
def ToySplit (R : Set ((Fin 4 → ℝ) × ℝ))
    (Ψ : (Fin 2 → ℝ) → (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ) × ℝ) : Prop :=
  (∀ p ∈ R, p.2 < -1 / 2 → ∀ v, Ψ v p ∈ R) ∧
  (∀ p v, (Ψ v p).2 = p.2) ∧
  (∀ p, Ψ 0 p = p) ∧ (∀ p v w, Ψ (v + w) p = Ψ v (Ψ w p)) ∧
  (∀ p q v, p.2 = q.2 → dist (Ψ v p).1 (Ψ v q).1 = dist p.1 q.1) ∧
  (∀ x t t' v, (Ψ v (x, t)).1 = (Ψ v (x, t')).1) ∧
  (∀ p v, ybar (Ψ v p).1 = ybar p.1 + v)

theorem emb_add (v w : Fin 2 → ℝ) : emb (v + w) = emb v + emb w := by
  funext i; simp only [emb, Pi.add_apply]; split_ifs <;> simp

theorem ybar_add_emb (x : Fin 4 → ℝ) (v : Fin 2 → ℝ) : ybar (x + emb v) = ybar x + v := by
  funext a; fin_cases a <;> simp [ybar, emb]

theorem toySplit_of_invariant (R : Set ((Fin 4 → ℝ) × ℝ))
    (hR : ∀ p ∈ R, p.2 < -1 / 2 → ∀ v, tr v p ∈ R) : ToySplit R tr := by
  refine ⟨hR, fun _ _ => rfl, fun p => ?_, fun p v w => ?_, fun p q v _ => ?_,
    fun _ _ _ _ => rfl, fun p v => ybar_add_emb _ _⟩
  · have : emb 0 = 0 := by funext i; simp [emb]
    simp [tr, this]
  · simp [tr, emb_add, add_assoc, add_comm (emb v)]
  · simp [tr, dist_add_right]

/-- **Not vacuous**: flat `ℝ⁴ × ℝ`. -/
theorem toySplit_flat : ToySplit univ tr :=
  toySplit_of_invariant univ fun _ _ _ _ => mem_univ _

/-- One singular static worldline `{0} × ℝ`. -/
def pointSingular : Set ((Fin 4 → ℝ) × ℝ) := {p | p.1 ≠ 0}

/-- **Non-invariant singular set**: excluded by the `regular` clause. -/
theorem not_invariant_pointSingular : ¬ ToySplit pointSingular tr := by
  rintro ⟨hinv, -⟩
  have hp : ((-emb ![1, 0], -1) : (Fin 4 → ℝ) × ℝ) ∈ pointSingular := by
    intro h
    have := congrFun h 2
    simp [emb] at this
  have := hinv _ hp (by norm_num) ![1, 0]
  exact this (by simp [tr])

/-- A non-isometric action with the shift. -/
def phiBad (v : Fin 2 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then Real.exp (v 0) * x 0 else x i + emb v i

theorem phiBad_zero (x : Fin 4 → ℝ) : phiBad 0 x = x := by
  funext i; simp only [phiBad, emb]; split_ifs <;> simp_all

theorem phiBad_add (v w : Fin 2 → ℝ) (x : Fin 4 → ℝ) :
    phiBad (v + w) x = phiBad v (phiBad w x) := by
  funext i
  simp only [phiBad, Pi.add_apply, emb_add]
  split_ifs with h
  · rw [Real.exp_add]; ring
  · ring

theorem phiBad_shift (v : Fin 2 → ℝ) (x : Fin 4 → ℝ) : ybar (phiBad v x) = ybar x + v := by
  funext a; fin_cases a <;> simp [ybar, phiBad, emb]

/-- `phiBad` is not an isometry. -/
theorem phiBad_not_isometry : ¬ ∀ (v : Fin 2 → ℝ) (x x' : Fin 4 → ℝ),
    dist (phiBad v x) (phiBad v x') = dist x x' := by
  intro hiso
  set a : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
  have h1 := hiso ![1, 0] a 0
  have hlo : dist (phiBad ![1, 0] a) (phiBad ![1, 0] 0) ≥ Real.exp 1 := by
    have := dist_le_pi_dist (phiBad ![1, 0] a) (phiBad ![1, 0] 0) 0
    simpa [phiBad, a, Real.dist_eq, abs_of_pos (Real.exp_pos 1)] using this
  have hup : dist a 0 ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
    by_cases hi : i = 0 <;> simp [a, hi]
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  linarith

/-- An isometric action of `ℝ²` drifting in time. -/
def drift (v : Fin 2 → ℝ) (p : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  (p.1 + (1 - p.2) • emb v, p.2)

/-- **Not commuting with `∂_𝔱`**: excluded by the static-worldline clause. -/
theorem drift_not_toySplit : ¬ ToySplit univ drift := by
  rintro ⟨-, -, -, -, -, hwl, -⟩
  have := congrFun (hwl 0 (-1) (-2) ![1, 0]) 2
  simp [drift, emb] at this

/-! ## The gap check: a first exit time compatible with every clause -/

/-- The plane `{x₀ = x₁ = 0}` is singular from time `-3/5` on. -/
def exitR : Set ((Fin 4 → ℝ) × ℝ) := {p | p.2 < -3 / 5 ∨ (p.1 0, p.1 1) ≠ (0, 0)}

/-- **Every splitting clause holds** for the translations on `exitR`. -/
theorem toySplit_exitR : ToySplit exitR tr := by
  refine toySplit_of_invariant exitR fun p hp _ v => ?_
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [tr, emb] using h)

/-- **A first exit time `-3/5 < 0`**: the worldline of `0` is regular before `-3/5` and singular
at `-3/5`. -/
theorem exitR_firstExit :
    (∀ t < (-3 / 5 : ℝ), ((0 : Fin 4 → ℝ), t) ∈ exitR) ∧
      ((0 : Fin 4 → ℝ), (-3 / 5 : ℝ)) ∉ exitR := by
  refine ⟨fun t ht => Or.inl ht, ?_⟩
  rintro (h | h)
  · exact lt_irrefl _ h
  · exact h rfl

end RicciFlowToy.SpacetimeSplittingCheck

end
