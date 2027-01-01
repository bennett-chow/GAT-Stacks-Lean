import IndexTheory.Index.S03Ehrling
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter

/-!
# S03Zero: abstract lemmas for the assembly

The light, carrier-free steps of the S03Zero assembly (`S03ZeroAssembly`). Each lemma is stated
for abstract normed spaces or for abstract functions with abstract norms, so the generator in
`S03ZeroAssembly` can apply it to the literal data by kernel-checked application.

* `dPlus_norm_le`: from the curvature equation `B (u + x.2) (u + x.2) - (c + L x.1) = η`,
  `‖L x.1‖ ≤ ‖B (u + x.2) (u + x.2)‖ + (‖c‖ + ‖η‖)`.
* `norm_zero_add_restrict`: the norm of the literal coefficient `0 + (e⁻¹ ∘ ι_P) y` is `‖y‖`.
* `norm_comm_zero_add`: `‖T' (0 + e⁻¹ y)‖ = ‖T y‖` when `T ∘ e = e' ∘ T'` with `e`, `e'` isometric.
* `spinor_chain`: the quadratic term on the fibre is bounded linearly in the real H3 norm of the
  coefficient, from the tame Π3 bound, the Peetre H2 and H3 bounds at solutions of the Dirac
  equation, the C⁰ bound, the L² spinor bound (K0) and the H1 coefficient bound (K1).
* `fibre_bound_final`: Ehrling's lemma plus the K4 Gårding bound turn the bound on `‖L v‖` into a
  uniform bound on the fibre.
-/

namespace IndexTheory.Index.S03ZeroAbstract

/-- The d⁺ term from the curvature equation `B (u + x.2) (u + x.2) - (c + L x.1) = η`. -/
theorem dPlus_norm_le {P E R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (L : P →L[ℝ] R) (B : E →L[ℝ] E →L[ℝ] R) (c : R) (u : E) (x : P × E) (η : R)
    (h : B (u + x.2) (u + x.2) - (c + L x.1) = η) :
    ‖L x.1‖ ≤ ‖B (u + x.2) (u + x.2)‖ + (‖c‖ + ‖η‖) := by
  have e : L x.1 = B (u + x.2) (u + x.2) - c - η := by rw [← h]; abel
  rw [e]
  have h1 := norm_sub_le (B (u + x.2) (u + x.2) - c) η
  have h2 := norm_sub_le (B (u + x.2) (u + x.2)) c
  linarith

/-- The norm of the literal coefficient `0 + (e⁻¹ ∘ ι_P) y` is the norm of `y`. -/
theorem norm_zero_add_restrict {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (P : Submodule ℝ Y) (y : P) :
    ‖(0 : X) + (e.symm.toLinearIsometry.toContinuousLinearMap.comp P.subtypeL) y‖ = ‖y‖ := by
  rw [zero_add]
  simp

/-- `‖T' (0 + e⁻¹ y)‖ = ‖T y‖` when `T ∘ e = e' ∘ T'` (`e`, `e'` isometric). -/
theorem norm_comm_zero_add {A : Type*} [SeminormedAddCommGroup A] [Module ℝ A]
    {B : Type*} [SeminormedAddCommGroup B] [Module ℝ B]
    {R : Type*} [SeminormedAddCommGroup R] [Module ℝ R]
    {P : Type*} [SeminormedAddCommGroup P] [Module ℝ P]
    (e : B ≃ₗᵢ[ℝ] A) (e' : R ≃ₗᵢ[ℝ] P) (T : A →L[ℝ] P) (T' : B → R)
    (hcomm : ∀ u, T (e u) = e' (T' u)) (y : A) : ‖T' (0 + e.symm y)‖ = ‖T y‖ := by
  rw [zero_add]
  have h := hcomm (e.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, LinearIsometryEquiv.norm_map]

/-- **The quadratic term on the fibre, linearly in the coefficient's H3 norm.** On a fibre
`F₁ x ∧ F₂ x`, with spinor `ψ x` solving `D (a x) (ψ x)`:
* tame Π3: `‖Q s‖ ≤ c ((S s + h2 s) h3 s + h3 s (S s + h2 s))`;
* Peetre H2: `h2 s ≤ A (n1 p S s + l2 s) + A² n1 p² S s` whenever `D p s`;
* Peetre H3: `h3 s ≤ K (n3 p h2 s + l2 s)` whenever `D p s`;
* C⁰ (`S`), K0 (`l2`) and K1 (`n1 (a x) = nP x`) bounded on the fibre.
Then `‖Q (ψ x)‖ ≤ K₁ nJ x + K₂` on the fibre, where `nJ x = n3 (a x)`. -/
theorem spinor_chain {Ξ P E Z : Type*} {_ : Norm Z}
    (F₁ F₂ : Ξ → Prop) (D : P → E → Prop) (a : Ξ → P) (ψ ψ0 : Ξ → E)
    (hD : ∀ x, F₁ x → D (a x) (ψ x)) (hψ : ∀ x, ψ x = ψ0 x)
    (Q : E → Z) (S h2 h3 l2 : E → ℝ) (n1 n3 : P → ℝ) (nJ nP : Ξ → ℝ)
    (hS0 : ∀ s, 0 ≤ S s) (hh3 : ∀ s, 0 ≤ h3 s) (hn1 : ∀ p, 0 ≤ n1 p) (hn3 : ∀ p, 0 ≤ n3 p)
    (hn1P : ∀ x, n1 (a x) = nP x) (hn3J : ∀ x, n3 (a x) = nJ x)
    (hPi : ∃ c : ℝ, 0 ≤ c ∧ ∀ s, ‖Q s‖ ≤ c * ((S s + h2 s) * h3 s + h3 s * (S s + h2 s)))
    (hP2 : ∃ A : ℝ, 0 ≤ A ∧ ∀ p s, D p s →
      h2 s ≤ A * (n1 p * S s + l2 s) + A ^ 2 * n1 p ^ 2 * S s)
    (hP3 : ∃ K : ℝ, 0 ≤ K ∧ ∀ p s, D p s → h3 s ≤ K * (n3 p * h2 s + l2 s))
    (hC0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F₁ x → F₂ x → S (ψ0 x) ≤ B)
    (hK0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F₁ x → F₂ x → l2 (ψ x) ≤ B)
    (hK1 : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F₁ x → F₂ x → nP x ≤ B) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ ∀ x, F₁ x → F₂ x → ‖Q (ψ x)‖ ≤ K₁ * nJ x + K₂ := by
  obtain ⟨c, hc, hQ⟩ := hPi
  obtain ⟨A, hA, h2b⟩ := hP2
  obtain ⟨K, hK, h3b⟩ := hP3
  obtain ⟨Bs, hBs, hS⟩ := hC0
  obtain ⟨B₀, hB₀, hl⟩ := hK0
  obtain ⟨B₁, hB₁, hn⟩ := hK1
  have key : ∀ B₂ : ℝ, B₂ = A * (B₁ * Bs + B₀) + A ^ 2 * B₁ ^ 2 * Bs →
      ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ ∀ x, F₁ x → F₂ x → ‖Q (ψ x)‖ ≤ K₁ * nJ x + K₂ := by
    intro B₂ hB₂def
    have hB₂ : 0 ≤ B₂ := by rw [hB₂def]; positivity
    refine ⟨2 * c * (Bs + B₂) * (K * B₂), 2 * c * (Bs + B₂) * (K * B₀), by positivity,
      fun x h₁ h₂ => ?_⟩
    have hd := hD x h₁
    have eS : S (ψ x) ≤ Bs := by rw [hψ x]; exact hS x h₁ h₂
    have e0 := hS0 (ψ x)
    have el := hl x h₁ h₂
    have en : n1 (a x) ≤ B₁ := by rw [hn1P x]; exact hn x h₁ h₂
    have en0 := hn1 (a x)
    have m2 : n1 (a x) ^ 2 * S (ψ x) ≤ B₁ ^ 2 * Bs :=
      mul_le_mul (pow_le_pow_left₀ en0 en 2) eS e0 (by positivity)
    have m1 : n1 (a x) * S (ψ x) ≤ B₁ * Bs := mul_le_mul en eS e0 hB₁
    have e2 : h2 (ψ x) ≤ B₂ := by
      have h0 := h2b (a x) (ψ x) hd
      have t1 : A * (n1 (a x) * S (ψ x) + l2 (ψ x)) ≤ A * (B₁ * Bs + B₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
      have t2 : A ^ 2 * (n1 (a x) ^ 2 * S (ψ x)) ≤ A ^ 2 * (B₁ ^ 2 * Bs) :=
        mul_le_mul_of_nonneg_left m2 (by positivity)
      have r1 : A ^ 2 * n1 (a x) ^ 2 * S (ψ x) = A ^ 2 * (n1 (a x) ^ 2 * S (ψ x)) := by ring
      have r2 : A ^ 2 * B₁ ^ 2 * Bs = A ^ 2 * (B₁ ^ 2 * Bs) := by ring
      rw [hB₂def]
      linarith
    have hJ0 : 0 ≤ nJ x := by rw [← hn3J x]; exact hn3 (a x)
    have e3 : h3 (ψ x) ≤ K * (nJ x * B₂ + B₀) := by
      have h0 := h3b (a x) (ψ x) hd
      rw [hn3J x] at h0
      have t : nJ x * h2 (ψ x) + l2 (ψ x) ≤ nJ x * B₂ + B₀ := by
        have := mul_le_mul_of_nonneg_left e2 hJ0
        linarith
      exact h0.trans (mul_le_mul_of_nonneg_left t hK)
    have e4 := hQ (ψ x)
    have h30 := hh3 (ψ x)
    have m3 : (S (ψ x) + h2 (ψ x)) * h3 (ψ x) ≤ (Bs + B₂) * h3 (ψ x) :=
      mul_le_mul_of_nonneg_right (by linarith) h30
    have m4 : (Bs + B₂) * h3 (ψ x) ≤ (Bs + B₂) * (K * (nJ x * B₂ + B₀)) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have m5 : c * ((S (ψ x) + h2 (ψ x)) * h3 (ψ x) + h3 (ψ x) * (S (ψ x) + h2 (ψ x))) ≤
        c * (2 * ((Bs + B₂) * (K * (nJ x * B₂ + B₀)))) := by
      apply mul_le_mul_of_nonneg_left _ hc
      have := mul_comm (h3 (ψ x)) (S (ψ x) + h2 (ψ x))
      linarith
    calc ‖Q (ψ x)‖ ≤ _ := e4
      _ ≤ _ := m5
      _ = 2 * c * (Bs + B₂) * (K * B₂) * nJ x + 2 * c * (Bs + B₂) * (K * B₀) := by ring
  exact key _ rfl

/-- **The uniform fibre bound.** Ehrling's inequality for `J` relative to `P`, the Gårding bound
`‖v‖ ≤ A ‖L v‖ + A ‖P v‖`, a bound on `‖P (π x)‖` and the bound `‖L (π x)‖ ≤ q x + κ` with `q`
linear in `‖J (π x)‖` give `‖c x‖ ≤ R` on the fibre, for any `c` with `‖c x‖ = ‖π x‖`. -/
theorem fibre_bound_final {Ξ X Y W Z A : Type*} {_ : Norm X} {_ : Norm Y} {_ : Norm W}
    {_ : Norm Z} {_ : Norm A} {J : X → Y} {P : X → W} {L : X → Z}
    (hE : ∀ ε > 0, ∃ C ≥ 0, ∀ v, ‖J v‖ ≤ ε * ‖v‖ + C * ‖P v‖)
    (hk4 : ∃ A ≥ 0, ∀ v, ‖v‖ ≤ A * ‖L v‖ + A * ‖P v‖)
    (π : Ξ → X) (F₁ F₂ : Ξ → Prop)
    (hP : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F₁ x → F₂ x → ‖P (π x)‖ ≤ B)
    (q : Ξ → ℝ) (κ : ℝ) (hL : ∀ x, F₁ x → F₂ x → ‖L (π x)‖ ≤ q x + κ)
    (hq : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ ∀ x, F₁ x → F₂ x → q x ≤ K₁ * ‖J (π x)‖ + K₂)
    (c : Ξ → A) (hc : ∀ x, ‖c x‖ = ‖π x‖) :
    ∃ R : ℝ, ∃ _ : 0 ≤ R, ∀ x, F₁ x → F₂ x → ‖c x‖ ≤ R := by
  obtain ⟨A, hA, hk⟩ := hk4
  obtain ⟨B, hB, hPB⟩ := hP
  obtain ⟨K₁, K₂, hK₁, hqK⟩ := hq
  obtain ⟨R, hR⟩ := S03Ehrling.fibre_bound_of_ehrling hE π F₁ F₂ ⟨B, hB, hPB⟩
    (K₁ := A * K₁) (K₂ := A * (K₂ + κ) + A * B) (mul_nonneg hA hK₁) (fun x h₁ h₂ => by
      have e1 := hk (π x)
      have ha : A * ‖L (π x)‖ ≤ A * (K₁ * ‖J (π x)‖ + K₂ + κ) :=
        mul_le_mul_of_nonneg_left (by linarith [hL x h₁ h₂, hqK x h₁ h₂]) hA
      have hb : A * ‖P (π x)‖ ≤ A * B := mul_le_mul_of_nonneg_left (hPB x h₁ h₂) hA
      calc ‖π x‖ ≤ A * ‖L (π x)‖ + A * ‖P (π x)‖ := e1
        _ ≤ A * (K₁ * ‖J (π x)‖ + K₂ + κ) + A * B := add_le_add ha hb
        _ = A * K₁ * ‖J (π x)‖ + (A * (K₂ + κ) + A * B) := by ring)
  refine ⟨max R 0, le_max_right _ _, fun x h₁ h₂ => ?_⟩
  rw [hc x]
  exact (hR x h₁ h₂).trans (le_max_left _ _)

end IndexTheory.Index.S03ZeroAbstract
#lint- only unusedArguments simpNF checkType synTaut
