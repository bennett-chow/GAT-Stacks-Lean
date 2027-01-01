import IndexTheory.Index.CoulombGardingBound
import Mathlib.Tactic.Linter

/-!
# P8a: passing a smooth estimate with a vanishing error term to the completion

`bound_of_vanishing_error`: let `e : A → X` have sequentially dense range, and let `r, d, t, δ` be
continuous maps out of `X` whose values on `e a` are `r₀ a, d₀ a, t₀ a, δ₀ a`. Suppose the smooth
estimate `‖r₀ a‖ ≤ K (‖d₀ a‖ + Δ a + ‖t₀ a‖)` holds, where the error `Δ` tends to zero along any
sequence on which `r₀` is Cauchy and `δ₀` tends to zero. Then `‖r x‖ ≤ K (‖d x‖ + ‖t x‖)` for every
`x` with `δ x = 0`.

`garding_of_coordinates` transfers such a bound along a map `c : P → S` that preserves the three
norms to the Gårding inequality `CoulombGardingBound.Garding L J`.
-/
noncomputable section
namespace IndexTheory.Index.S02aDenseTransfer
open Filter Topology

/-- **P8a.** A smooth estimate with an error vanishing on approximating sequences passes to the
zero set of `δ`. -/
theorem bound_of_vanishing_error {A X R Y W Λ : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup R] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    [SeminormedAddCommGroup Λ]
    (e : A → X) (hseq : ∀ x, ∃ γ : ℕ → A, Tendsto (fun n => e (γ n)) atTop (𝓝 x))
    (r : X → R) (d : X → Y) (t : X → W) (δ : X → Λ)
    (hr : Continuous r) (hd : Continuous d) (ht : Continuous t) (hδ : Continuous δ)
    (r₀ : A → R) (d₀ : A → Y) (t₀ : A → W) (δ₀ : A → Λ)
    (her : ∀ a, r (e a) = r₀ a) (hed : ∀ a, d (e a) = d₀ a) (het : ∀ a, t (e a) = t₀ a)
    (heδ : ∀ a, δ (e a) = δ₀ a)
    (Δ : A → ℝ) (hΔ : ∀ γ : ℕ → A, CauchySeq (fun n => r₀ (γ n)) →
      Tendsto (fun n => δ₀ (γ n)) atTop (𝓝 0) → Tendsto (fun n => Δ (γ n)) atTop (𝓝 0))
    (hb : ∃ K : ℝ, ∀ a, ‖r₀ a‖ ≤ K * (‖d₀ a‖ + Δ a + ‖t₀ a‖)) :
    ∃ K : ℝ, ∀ x, δ x = 0 → ‖r x‖ ≤ K * (‖d x‖ + ‖t x‖) := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨K, fun x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := hseq x
  have hr' : Tendsto (fun n => r₀ (γ n)) atTop (𝓝 (r x)) := by
    simpa only [Function.comp_def, her] using (hr.tendsto x).comp hγ
  have hd' : Tendsto (fun n => d₀ (γ n)) atTop (𝓝 (d x)) := by
    simpa only [Function.comp_def, hed] using (hd.tendsto x).comp hγ
  have ht' : Tendsto (fun n => t₀ (γ n)) atTop (𝓝 (t x)) := by
    simpa only [Function.comp_def, het] using (ht.tendsto x).comp hγ
  have hδ' : Tendsto (fun n => δ₀ (γ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heδ, hx] using (hδ.tendsto x).comp hγ
  have hR := ((hd'.norm.add (hΔ γ hr'.cauchySeq hδ')).add ht'.norm).const_mul K
  simpa only [add_zero] using le_of_tendsto_of_tendsto' hr'.norm hR (fun n => hK (γ n))

/-- **P8a.** A bound in coordinates gives the Gårding inequality. -/
theorem garding_of_coordinates {P Z V S R Y W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [Module ℝ V] [Norm R] [Norm Y] [Norm W]
    (L : P →L[ℝ] Z) (J : P →L[ℝ] V) (c : P → S) (r : S → R) (d : S → Y) (t : S → W)
    (Pr : S → Prop) (hPr : ∀ p, Pr (c p)) (hr : ∀ p, ‖r (c p)‖ = ‖p‖)
    (hd : ∀ p, ‖d (c p)‖ = ‖L p‖) (ht : ∀ p, ‖t (c p)‖ = ‖J p‖)
    (h : ∃ K : ℝ, ∀ x, Pr x → ‖r x‖ ≤ K * (‖d x‖ + ‖t x‖)) :
    CoulombGardingBound.Garding L J := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun p => by simpa only [hr, hd, ht] using hK (c p) (hPr p)⟩

end IndexTheory.Index.S02aDenseTransfer
#lint- only unusedArguments simpNF checkType synTaut
