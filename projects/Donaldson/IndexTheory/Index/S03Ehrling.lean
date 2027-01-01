import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linter

/-!
# Ehrling's lemma for a compact operator followed by an injective bounded operator

Let `J : X → Y` be a compact operator and `Q : Y → W` an injective bounded operator between
real normed spaces (`Y` may be seminormed). Then for every `ε > 0` there is `C ≥ 0` with
`‖J x‖ ≤ ε ‖x‖ + C ‖Q (J x)‖` for all `x` (`exists_le_mul_add_mul_comp`). If `P : X → W`
agrees with `Q ∘ J` this reads `‖J x‖ ≤ ε ‖x‖ + C ‖P x‖` (`ehrling`). No completeness is needed.

The factorisation `P = Q ∘ J` through the compact operator matters: for a Banach space `X`, a
compact `J` and an injective bounded `P : X → W` alone the inequality can fail. For example on
`X = W = ℓ¹` take `J x = ∑ xₙ` (rank one) and `P x = (xₙ / (n + 1))ₙ` (injective); at `x = eₙ`
the inequality gives `1 ≤ ε + C / (n + 1)` for all `n`, which fails for `ε < 1`. (For reflexive
`X` the factorisation can be dropped, by weak compactness of the unit ball; that version is not
formalised here.)

Proof: let `K` be a compact set with `J⁻¹ K` a neighbourhood of `0`, so `J` maps the ball of
radius `r` into `K`. On the compact set `K ∩ {‖y‖ ≥ ε r}` the continuous function `‖Q y‖` is
positive (`Q` is injective), so it is bounded below by some `m > 0`. On the sphere `‖x‖ = r`
either `‖J x‖ < ε r`, or `‖J x‖ ≤ sup_K ‖·‖ ≤ (sup_K ‖·‖ / m) ‖Q (J x)‖`. Homogeneity gives all
`x`.

Further declarations:
- `EhrlingInequality J P`: the conclusion `∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε ‖x‖ + C ‖P x‖`;
- `ehrling_of_isometry_comm`: the form used on Codex's K4 (`S03EhrlingK4`), where the compact
  operator `T` into a submodule `p` is conjugate by linear isometric equivalences to a map `T'`
  that is followed by injective bounded maps `S₁`, `S₂`;
- `bound_of_ehrling`, `fibre_bound_of_ehrling`, `bound_of_garding_of_ehrling`: the absorption
  steps. Only norms are used. Their norm structures are implicit arguments, determined by
  unification with the Ehrling hypothesis rather than by instance search, so that they apply
  in source to Codex's carriers (whose normed structures time out in instance search) with the
  instances fixed by `k4_ehrling` (module `S03EhrlingK4`).
-/

noncomputable section
namespace IndexTheory.Index.S03Ehrling

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An injective bounded operator is bounded below on the part of a compact set outside a ball
about `0`. -/
theorem exists_pos_le_norm_of_isCompact (Q : Y →L[ℝ] W) (hQ : Function.Injective Q)
    {K : Set Y} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K, δ ≤ ‖y‖ → m ≤ ‖Q y‖ := by
  have hK' : IsCompact (K ∩ {y | δ ≤ ‖y‖}) :=
    hK.inter_right (isClosed_le continuous_const continuous_norm)
  rcases (K ∩ {y | δ ≤ ‖y‖}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun y hy hδy => ?_⟩
    have hmem : y ∈ K ∩ {y | δ ≤ ‖y‖} := ⟨hy, hδy⟩
    rw [h] at hmem
    exact absurd hmem (Set.notMem_empty y)
  · obtain ⟨y₀, hy₀, hmin⟩ :=
      hK'.exists_isMinOn h (continuous_norm.comp Q.continuous).continuousOn
    refine ⟨‖Q y₀‖, ?_, fun y hy hδy => hmin ⟨hy, hδy⟩⟩
    rw [norm_pos_iff]
    intro h0
    have hy0 : y₀ = 0 := hQ (by rw [h0, map_zero])
    have h2 : δ ≤ ‖y₀‖ := hy₀.2
    rw [hy0, norm_zero] at h2
    linarith

/-- **Ehrling's lemma**, factorised form: for a compact `J` and an injective bounded `Q`, every
`ε > 0` has some `C ≥ 0` with `‖J x‖ ≤ ε ‖x‖ + C ‖Q (J x)‖`. -/
theorem exists_le_mul_add_mul_comp (J : X →L[ℝ] Y) (hJ : IsCompactOperator J)
    (Q : Y →L[ℝ] W) (hQ : Function.Injective Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖Q (J x)‖ := by
  obtain ⟨K, hK, hpre⟩ := hJ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hr0 : 0 < δ / 2 := by positivity
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_norm_of_isCompact Q hQ hK (mul_pos hε hr0)
  refine ⟨max B 0 / m, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨t, ht0, hrx⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖x‖ = δ / 2 :=
    ⟨δ / 2 / ‖x‖, div_pos hr0 hxpos, div_mul_cancel₀ _ hxpos.ne'⟩
  have hnorm : ‖t • x‖ = δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hrx]
  have hmem : J (t • x) ∈ K :=
    hball (by rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith)
  have hC0 : 0 ≤ max B 0 / m := by positivity
  have key : ‖J (t • x)‖ ≤ ε * (δ / 2) + max B 0 / m * ‖Q (J (t • x))‖ := by
    by_cases hcase : ε * (δ / 2) ≤ ‖J (t • x)‖
    · have hQm := hmK _ hmem hcase
      have hBm : max B 0 ≤ max B 0 / m * ‖Q (J (t • x))‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left hQm (le_max_right _ _)
      have hBx := hB _ hmem
      have hεr : 0 ≤ ε * (δ / 2) := by positivity
      linarith [le_max_left B 0]
    · have hnn : 0 ≤ max B 0 / m * ‖Q (J (t • x))‖ := by positivity
      linarith
  rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at key
  have hε' : ε * (t * ‖x‖) = ε * (δ / 2) := by rw [hrx]
  have hmul : t * ‖J x‖ ≤ t * (ε * ‖x‖ + max B 0 / m * ‖Q (J x)‖) := by
    linarith
  exact le_of_mul_le_mul_left hmul ht0

/-- **Ehrling's lemma.** If `J` is compact and `P = Q ∘ J` with `Q` injective and bounded, then
for every `ε > 0` there is `C ≥ 0` with `‖J x‖ ≤ ε ‖x‖ + C ‖P x‖`. -/
theorem ehrling {P : X → W} (J : X →L[ℝ] Y) (hJ : IsCompactOperator J)
    (Q : Y →L[ℝ] W) (hQ : Function.Injective Q) (hP : ∀ x, Q (J x) = P x) :
    ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖P x‖ := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := exists_le_mul_add_mul_comp J hJ Q hQ hε
  exact ⟨C, hC, fun x => by simpa only [hP] using h x⟩

/-- **Absorption.** If `‖x‖ ≤ K₁ ‖J x‖ + K₂` and `‖P x‖ ≤ B` on a set `S`, and `J` satisfies
Ehrling's inequality relative to `P`, then `S` is bounded. Only norms are used. -/
theorem bound_of_ehrling {X' Y' W' : Type*} {_ : Norm X'} {_ : Norm Y'} {_ : Norm W'}
    (J : X' → Y') (P : X' → W')
    (hE : ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖P x‖)
    {K₁ K₂ B : ℝ} (hK₁ : 0 ≤ K₁) (S : Set X')
    (hS : ∀ x ∈ S, ‖x‖ ≤ K₁ * ‖J x‖ + K₂) (hPS : ∀ x ∈ S, ‖P x‖ ≤ B) :
    ∃ R : ℝ, ∀ x ∈ S, ‖x‖ ≤ R := by
  obtain ⟨C, hC, h⟩ := hE (1 / (2 * (K₁ + 1))) (by positivity)
  refine ⟨2 * max (K₁ * C * B + K₂) 0, fun x hx => ?_⟩
  have h1 := hS x hx
  have h2 := h x
  have h3 := hPS x hx
  have hk : K₁ * (1 / (2 * (K₁ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk0 : 0 ≤ K₁ * (1 / (2 * (K₁ + 1))) := by positivity
  have hKC : 0 ≤ K₁ * C := mul_nonneg hK₁ hC
  have hJx : K₁ * ‖J x‖ ≤ K₁ * (1 / (2 * (K₁ + 1))) * ‖x‖ + K₁ * C * B := by
    have h4 := mul_le_mul_of_nonneg_left h2 hK₁
    have h5 : K₁ * C * ‖P x‖ ≤ K₁ * C * B := mul_le_mul_of_nonneg_left h3 hKC
    linarith
  have hmax := le_max_left (K₁ * C * B + K₂) 0
  have hmax0 := le_max_right (K₁ * C * B + K₂) 0
  rcases le_or_gt 0 ‖x‖ with hx0 | hx0
  · have hhalf : K₁ * (1 / (2 * (K₁ + 1))) * ‖x‖ ≤ 1 / 2 * ‖x‖ :=
      mul_le_mul_of_nonneg_right hk hx0
    linarith
  · linarith

/-- **Absorption on a fibre.** Let `J` satisfy Ehrling's inequality relative to `P`, let
`π : Ξ → X'`, and let the fibre be `{x | F₁ x ∧ F₂ x}`. If `‖P (π x)‖` is bounded on the fibre, and
`‖π x‖ ≤ K₁ ‖J (π x)‖ + K₂` there, then `‖π x‖` is bounded on the fibre. -/
theorem fibre_bound_of_ehrling {Ξ X' Y' W' : Type*} {_ : Norm X'} {_ : Norm Y'} {_ : Norm W'}
    {J : X' → Y'} {P : X' → W'}
    (hE : ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖P x‖)
    (π : Ξ → X') (F₁ F₂ : Ξ → Prop)
    (hP : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, F₁ x → F₂ x → ‖P (π x)‖ ≤ A) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁)
    (hS : ∀ x, F₁ x → F₂ x → ‖π x‖ ≤ K₁ * ‖J (π x)‖ + K₂) :
    ∃ R : ℝ, ∀ x, F₁ x → F₂ x → ‖π x‖ ≤ R := by
  obtain ⟨A, -, hA⟩ := hP
  obtain ⟨R, hR⟩ := bound_of_ehrling J P hE hK₁ {v | ∃ x, F₁ x ∧ F₂ x ∧ π x = v}
    (fun v ⟨x, h₁, h₂, hv⟩ => hv ▸ hS x h₁ h₂) (fun v ⟨x, h₁, h₂, hv⟩ => hv ▸ hA x h₁ h₂)
  exact ⟨R, fun x h₁ h₂ => hR (π x) ⟨x, h₁, h₂, rfl⟩⟩

/-- Ehrling's inequality for `J` relative to `P`: every `ε > 0` has some `C ≥ 0` with
`‖J x‖ ≤ ε ‖x‖ + C ‖P x‖` for all `x`. -/
def EhrlingInequality {X' Y' W' : Type*} [Norm X'] [Norm Y'] [Norm W'] (J : X' → Y')
    (P : X' → W') : Prop :=
  ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖P x‖

/-- **Ehrling's lemma in transported form.** `T : A → p` is compact, `ι : X → A` is bounded, and
`T ∘ e = e' ∘ T'` for linear isometric equivalences `e : B ≃ A`, `e' : R ≃ p` and a map
`T' : B → R`. If `S₂ ∘ S₁ : R → W` is injective and bounded, then `T ∘ ι` satisfies Ehrling's
inequality relative to `S₂ ∘ S₁ ∘ T' ∘ e⁻¹ ∘ ι`. Here `p` is a submodule of a normed space, with
its inherited normed structure. -/
theorem ehrling_of_isometry_comm
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : Submodule ℝ E}
    {A : Type*} [SeminormedAddCommGroup A] [Module ℝ A]
    {B : Type*} [SeminormedAddCommGroup B] [Module ℝ B]
    {R : Type*} [SeminormedAddCommGroup R] [Module ℝ R]
    {R' : Type*} [TopologicalSpace R'] [AddCommMonoid R'] [Module ℝ R']
    (e : B ≃ₗᵢ[ℝ] A) (e' : R ≃ₗᵢ[ℝ] p) (ι : X →L[ℝ] A) (T : A →L[ℝ] p)
    (hT : IsCompactOperator T) (T' : B → R) (hcomm : ∀ u, T (e u) = e' (T' u))
    (S₁ : R →L[ℝ] R') (hS₁ : Function.Injective S₁) (S₂ : R' →L[ℝ] W)
    (hS₂ : Function.Injective S₂) :
    ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖T (ι x)‖ ≤ ε * ‖x‖ + C * ‖S₂ (S₁ (T' (e.symm (ι x))))‖ := by
  let k : p →L[ℝ] R := e'.symm.toLinearIsometry.toContinuousLinearMap
  have hk : ∀ y, k y = e'.symm y := fun _ => rfl
  have hQ : Function.Injective (S₂.comp (S₁.comp k)) := by
    intro a b hab
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hk] at hab
    exact e'.symm.injective (hS₁ (hS₂ hab))
  have hP : ∀ x, (S₂.comp (S₁.comp k)) ((T.comp ι) x) = S₂ (S₁ (T' (e.symm (ι x)))) := by
    intro x
    have h1 : T (ι x) = e' (T' (e.symm (ι x))) := by
      rw [← hcomm, LinearIsometryEquiv.apply_symm_apply]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hk, h1,
      LinearIsometryEquiv.symm_apply_apply]
  exact ehrling (T.comp ι) (hT.comp_clm ι) (S₂.comp (S₁.comp k)) hQ hP

/-- **Absorption into a Gårding inequality.** If `‖x‖ ≤ K (‖L x‖ + ‖J x‖)` and `J` satisfies
Ehrling's inequality relative to `P`, then `‖x‖ ≤ A ‖L x‖ + A ‖P x‖` for some `A ≥ 0`. -/
theorem bound_of_garding_of_ehrling {X' Y' V' W' : Type*} {_ : Norm X'}
    {_ : NormedAddCommGroup Y'} {_ : NormedAddCommGroup V'} {_ : NormedAddCommGroup W'}
    (L : X' → Y') (J : X' → V') (P : X' → W')
    (hG : ∃ K : ℝ, ∀ x, ‖x‖ ≤ K * (‖L x‖ + ‖J x‖))
    (hE : ∀ ε > 0, ∃ C ≥ 0, ∀ x, ‖J x‖ ≤ ε * ‖x‖ + C * ‖P x‖) :
    ∃ A ≥ 0, ∀ x, ‖x‖ ≤ A * ‖L x‖ + A * ‖P x‖ := by
  obtain ⟨K, hK⟩ := hG
  have hK1 : 0 < |K| + 1 := by positivity
  obtain ⟨C, hC, h⟩ := hE (1 / (2 * (|K| + 1))) (by positivity)
  refine ⟨2 * (|K| + 1) * (1 + C), by positivity, fun x => ?_⟩
  have h1 := hK x
  have h2 := h x
  have hL := norm_nonneg (L x)
  have hJ := norm_nonneg (J x)
  have hP := norm_nonneg (P x)
  have h3 : K * (‖L x‖ + ‖J x‖) ≤ (|K| + 1) * (‖L x‖ + ‖J x‖) :=
    mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (by positivity)
  have h4 : (|K| + 1) * ‖J x‖ ≤ 1 / 2 * ‖x‖ + (|K| + 1) * C * ‖P x‖ := by
    have h5 := mul_le_mul_of_nonneg_left h2 hK1.le
    have h6 : (|K| + 1) * (1 / (2 * (|K| + 1)) * ‖x‖) = 1 / 2 * ‖x‖ := by
      rw [← mul_assoc]
      congr 1
      field_simp
    calc (|K| + 1) * ‖J x‖ ≤ (|K| + 1) * (1 / (2 * (|K| + 1)) * ‖x‖ + C * ‖P x‖) := h5
      _ = (|K| + 1) * (1 / (2 * (|K| + 1)) * ‖x‖) + (|K| + 1) * C * ‖P x‖ := by ring
      _ = 1 / 2 * ‖x‖ + (|K| + 1) * C * ‖P x‖ := by rw [h6]
  have h7 : 2 * (|K| + 1) * ‖L x‖ ≤ 2 * (|K| + 1) * (1 + C) * ‖L x‖ := by
    have : 2 * (|K| + 1) * 1 ≤ 2 * (|K| + 1) * (1 + C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h8 : 2 * (|K| + 1) * C * ‖P x‖ ≤ 2 * (|K| + 1) * (1 + C) * ‖P x‖ := by
    have : 2 * (|K| + 1) * C ≤ 2 * (|K| + 1) * (1 + C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  nlinarith

end IndexTheory.Index.S03Ehrling
#lint- only unusedArguments simpNF checkType synTaut
