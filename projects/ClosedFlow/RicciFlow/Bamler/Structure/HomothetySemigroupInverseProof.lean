/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeDilationSplit

/-! # Box 2.18, (Dil-4) `HomothetySemigroupInverseStatement`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.770: the radial dilations `δ_λ` of `X`.
Generic metric geometry. Given `e^{-τ}`-homotheties `H_τ` of a complete metric space `X`
(`τ ≥ 0`) agreeing on a dense set `G` with a contracting homothety semigroup `Φ` on `G` whose
images `Φ_τ(G)` are dense:

* `H_0 = id`, `H_τ H_σ = H_{τ+σ}` and the ray identity pass from the dense `G` to `X`
  (`Continuous.ext_on`);
* `H_τ` is injective (a homothety with positive factor) and surjective (its range is complete,
  hence closed, and contains the dense `Φ_τ(G)`); `P_τ` denotes its inverse;
* `E_t = H_t` (`t ≥ 0`), `E_t = P_{-t}` (`t < 0`) is a one-parameter group of
  `e^{-t}`-homotheties (`homothetyGroupExt_add`, by cases on the signs);
* the ray identity for all `t, u` follows from the one for `t - k, u - k ≥ 0`
  (`k = -(|t| + |u|)`), applied at `E_k x`, since `E_k` fixes `x₀` and scales by `e^{-k}`;
* `δ_λ = E_{-log λ}`.
-/

set_option autoImplicit false
noncomputable section

open Set Function

namespace RicciFlow.Bamler.Structure

/-- A `c`-homothety of a metric space (`c ≥ 0`) is continuous. -/
theorem homothetyMap_continuous {X : Type} [MetricSpace X] {T : X → X} {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ x y : X, dist (T x) (T y) = c * dist x y) : Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c) fun x y =>
    le_of_eq (by rw [hT, Real.coe_toNNReal _ hc])).continuous

/-- A `c`-homothety of a metric space with `c > 0` is injective. -/
theorem homothetyMap_injective {X : Type} [MetricSpace X] {T : X → X} {c : ℝ} (hc : 0 < c)
    (hT : ∀ x y : X, dist (T x) (T y) = c * dist x y) : Injective T := fun x y h => by
  have hxy := hT x y
  rw [h, dist_self] at hxy
  exact dist_eq_zero.mp ((mul_eq_zero.mp hxy.symm).resolve_left hc.ne')

/-- A `c`-homothety (`c > 0`) of a complete metric space with dense range is surjective: its
range is complete, hence closed. -/
theorem homothetyMap_surjective {X : Type} [MetricSpace X] [CompleteSpace X] {T : X → X}
    {c : ℝ} (hc : 0 < c) (hT : ∀ x y : X, dist (T x) (T y) = c * dist x y)
    (hd : Dense (range T)) : Surjective T := by
  have hlip : LipschitzWith (Real.toNNReal c) T :=
    LipschitzWith.of_dist_le_mul fun x y => le_of_eq (by rw [hT, Real.coe_toNNReal _ hc.le])
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T :=
    AntilipschitzWith.of_le_mul_dist fun x y => le_of_eq (by
      rw [hT, Real.coe_toNNReal _ (inv_pos.mpr hc).le, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul])
  rw [← Set.range_eq_univ, ← (hanti.isClosed_range hlip.uniformContinuous).closure_eq,
    hd.closure_eq]

/-- **The real-time extension** of a forward family `H_τ` (`τ ≥ 0`) by inverses `P_τ`:
`E_t = H_t` for `t ≥ 0` and `E_t = P_{-t}` for `t < 0`. -/
def homothetyGroupExt {X : Type} (H P : ℝ → X → X) (t : ℝ) (x : X) : X :=
  if 0 ≤ t then H t x else P (-t) x

/-- **The group law of the real-time extension**: if `H` is a semigroup on `τ ≥ 0` and `P_τ` is
a two-sided inverse of `H_τ`, then `E_s E_t = E_{s+t}` for all real `s, t`. -/
theorem homothetyGroupExt_add {X : Type} {H P : ℝ → X → X}
    (hsemi : ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x : X, H τ (H σ x) = H (τ + σ) x)
    (hHP : ∀ τ : ℝ, 0 ≤ τ → ∀ x : X, H τ (P τ x) = x)
    (hPeq : ∀ τ : ℝ, 0 ≤ τ → ∀ x y : X, H τ y = x → P τ x = y) (s t : ℝ) (x : X) :
    homothetyGroupExt H P s (homothetyGroupExt H P t x) = homothetyGroupExt H P (s + t) x := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> by_cases hst : 0 ≤ s + t
  · simp only [homothetyGroupExt, ite_eq_left hs, ite_eq_left ht, ite_eq_left hst]
    exact hsemi s t hs ht x
  · exact absurd (add_nonneg hs ht) hst
  · have ht' : 0 ≤ -t := by linarith [not_le.mp ht]
    simp only [homothetyGroupExt, ite_eq_left hs, ite_eq_right ht, ite_eq_left hst]
    have h := hsemi (s + t) (-t) hst ht' (P (-t) x)
    rw [hHP _ ht', show s + t + -t = s by ring] at h
    exact h.symm
  · have ht' : 0 ≤ -t := by linarith [not_le.mp ht]
    have hst' : 0 ≤ -(s + t) := by linarith [not_le.mp hst]
    simp only [homothetyGroupExt, ite_eq_left hs, ite_eq_right ht, ite_eq_right hst]
    refine (hPeq _ hst' _ _ ?_).symm
    rw [hsemi _ _ hst' hs, show -(s + t) + s = -t by ring, hHP _ ht']
  · have hs' : 0 ≤ -s := by linarith [not_le.mp hs]
    simp only [homothetyGroupExt, ite_eq_right hs, ite_eq_left ht, ite_eq_left hst]
    refine hPeq _ hs' _ _ ?_
    rw [hsemi _ _ hs' hst, show -s + (s + t) = t by ring]
  · have hs' : 0 ≤ -s := by linarith [not_le.mp hs]
    have hst' : 0 ≤ -(s + t) := by linarith [not_le.mp hst]
    simp only [homothetyGroupExt, ite_eq_right hs, ite_eq_left ht, ite_eq_right hst]
    refine hPeq _ hs' _ _ ?_
    have h := hsemi t (-(s + t)) ht hst' (P (-(s + t)) x)
    rw [hHP _ hst', show t + -(s + t) = -s by ring] at h
    exact h.symm
  · exfalso
    linarith [not_le.mp hs, not_le.mp ht]
  · have hs' : 0 ≤ -s := by linarith [not_le.mp hs]
    have ht' : 0 ≤ -t := by linarith [not_le.mp ht]
    have hst' : 0 ≤ -(s + t) := by linarith [not_le.mp hst]
    simp only [homothetyGroupExt, ite_eq_right hs, ite_eq_right ht, ite_eq_right hst]
    refine (hPeq _ hst' _ _ ?_).symm
    rw [show -(s + t) = -t + -s by ring, ← hsemi _ _ ht' hs', hHP _ hs', hHP _ ht']

/-- **(Dil-4) `HomothetySemigroupInverseStatement`, proved.** `δ_λ = E_{-log λ}`, with `E` the
real-time extension (`homothetyGroupExt`) of the homotheties `H_τ` by their inverses. -/
theorem homothetySemigroupInverse : HomothetySemigroupInverseStatement := by
  intro X _ _ x₀ G Φ H hd hs hH hHΦ
  obtain ⟨hmaps, hzero, hsemiG, -, hrayG⟩ := hs
  have hcont : ∀ τ : ℝ, 0 ≤ τ → Continuous (H τ) := fun τ hτ =>
    homothetyMap_continuous (Real.exp_pos _).le (hH τ hτ)
  -- `H_0 = id`, the semigroup law and the ray identity pass from the dense `G` to `X`
  have hH0 : ∀ x : X, H 0 x = x := by
    have h := Continuous.ext_on hd.1 (hcont 0 le_rfl) continuous_id fun x hx =>
      (hHΦ 0 le_rfl hx).trans (hzero x hx)
    exact fun x => congrFun h x
  have hsemi : ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x : X, H τ (H σ x) = H (τ + σ) x := by
    intro τ σ hτ hσ
    have h := Continuous.ext_on hd.1 ((hcont τ hτ).comp (hcont σ hσ))
      (hcont (τ + σ) (add_nonneg hτ hσ)) fun x hx => by
        change H τ (H σ x) = H (τ + σ) x
        rw [hHΦ σ hσ hx, hHΦ τ hτ (hmaps σ hσ hx), hHΦ (τ + σ) (add_nonneg hτ hσ) hx,
          hsemiG τ σ hτ hσ x hx]
    exact fun x => congrFun h x
  have hray : ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x : X,
      dist (H τ x) (H σ x) = |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x := by
    intro τ σ hτ hσ
    have h := Continuous.ext_on hd.1 (f := fun x => dist (H τ x) (H σ x))
      (g := fun x => |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x)
      ((hcont τ hτ).dist (hcont σ hσ))
      (continuous_const.mul (continuous_const.dist continuous_id)) fun x hx => by
        change dist (H τ x) (H σ x) = |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x
        rw [hHΦ τ hτ hx, hHΦ σ hσ hx]
        exact hrayG τ σ hτ hσ x hx
    exact fun x => congrFun h x
  -- `H_τ` is bijective; `P_τ` is its inverse
  have hsurj : ∀ τ : ℝ, 0 ≤ τ → Surjective (H τ) := fun τ hτ =>
    homothetyMap_surjective (Real.exp_pos _) (hH τ hτ) ((hd.2 τ hτ).mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hHΦ τ hτ hx⟩))
  have hinj : ∀ τ : ℝ, 0 ≤ τ → Injective (H τ) := fun τ hτ =>
    homothetyMap_injective (Real.exp_pos _) (hH τ hτ)
  have hex : ∀ (τ : ℝ) (x : X), ∃ y : X, 0 ≤ τ → H τ y = x := by
    intro τ x
    by_cases hτ : 0 ≤ τ
    · obtain ⟨y, hy⟩ := hsurj τ hτ x
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hτ⟩
  choose P hP using hex
  have hHP : ∀ τ : ℝ, 0 ≤ τ → ∀ x : X, H τ (P τ x) = x := fun τ hτ x => hP τ x hτ
  have hPeq : ∀ τ : ℝ, 0 ≤ τ → ∀ x y : X, H τ y = x → P τ x = y := fun τ hτ x y h =>
    hinj τ hτ (by rw [hHP τ hτ, h])
  have hfix : ∀ τ : ℝ, 0 ≤ τ → H τ x₀ = x₀ := by
    intro τ hτ
    have h := hray τ 0 hτ le_rfl x₀
    rw [dist_self, mul_zero, dist_eq_zero, hH0] at h
    exact h
  -- the real-time extension `E`
  have hEadd := homothetyGroupExt_add hsemi hHP hPeq
  have hE0 : ∀ x : X, homothetyGroupExt H P 0 x = x := fun x => by
    rw [homothetyGroupExt, ite_eq_left (le_refl (0 : ℝ)), hH0]
  have hEhom : ∀ (t : ℝ) (x y : X), dist (homothetyGroupExt H P t x)
      (homothetyGroupExt H P t y) = Real.exp (-t) * dist x y := by
    intro t x y
    by_cases ht : 0 ≤ t
    · simp only [homothetyGroupExt, ite_eq_left ht]
      exact hH t ht x y
    · have ht' : 0 ≤ -t := by linarith [not_le.mp ht]
      simp only [homothetyGroupExt, ite_eq_right ht]
      have h := hH (-t) ht' (P (-t) x) (P (-t) y)
      rw [hHP _ ht', hHP _ ht', neg_neg] at h
      rw [h, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hEfix : ∀ k : ℝ, homothetyGroupExt H P k x₀ = x₀ := by
    intro k
    by_cases hk : 0 ≤ k
    · simp only [homothetyGroupExt, ite_eq_left hk]
      exact hfix k hk
    · have hk' : 0 ≤ -k := by linarith [not_le.mp hk]
      simp only [homothetyGroupExt, ite_eq_right hk]
      exact hPeq _ hk' _ _ (hfix _ hk')
  have hEray : ∀ (t u : ℝ) (x : X), dist (homothetyGroupExt H P t x)
      (homothetyGroupExt H P u x) = |Real.exp (-t) - Real.exp (-u)| * dist x₀ x := by
    intro t u x
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = -(|t| + |u|) := ⟨_, rfl⟩
    have htk : 0 ≤ t - k := by rw [hk]; linarith [neg_abs_le t, abs_nonneg u]
    have huk : 0 ≤ u - k := by rw [hk]; linarith [neg_abs_le u, abs_nonneg t]
    have hz : ∀ s : ℝ, 0 ≤ s - k →
        homothetyGroupExt H P s x = H (s - k) (homothetyGroupExt H P k x) := by
      intro s hs
      have h1 : homothetyGroupExt H P (s - k) (homothetyGroupExt H P k x) =
          H (s - k) (homothetyGroupExt H P k x) := by
        rw [homothetyGroupExt, ite_eq_left hs]
      rw [← h1, hEadd, sub_add_cancel]
    have hd0 : dist x₀ (homothetyGroupExt H P k x) = Real.exp (-k) * dist x₀ x := by
      have h := hEhom k x₀ x
      rwa [hEfix k] at h
    have e : ∀ s : ℝ, Real.exp (-(s - k)) = Real.exp (-s) * Real.exp k := fun s => by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hz t htk, hz u huk, hray _ _ htk huk, hd0, e t, e u, ← sub_mul, abs_mul,
      abs_of_pos (Real.exp_pos k), Real.exp_neg k, mul_assoc, ← mul_assoc (Real.exp k),
      mul_inv_cancel₀ (Real.exp_pos k).ne', one_mul]
  -- `δ_λ = E_{-log λ}`
  refine ⟨fun lam => homothetyGroupExt H P (-Real.log lam), ?_, ?_, ?_, ?_⟩
  · intro lam hlam x y
    change dist (homothetyGroupExt H P (-Real.log lam) x)
      (homothetyGroupExt H P (-Real.log lam) y) = lam * dist x y
    rw [hEhom, neg_neg, Real.exp_log hlam]
  · intro x
    change homothetyGroupExt H P (-Real.log 1) x = x
    rw [Real.log_one, neg_zero, hE0]
  · intro lam mu hlam hmu x
    change homothetyGroupExt H P (-Real.log lam) (homothetyGroupExt H P (-Real.log mu) x) =
      homothetyGroupExt H P (-Real.log (lam * mu)) x
    rw [hEadd, Real.log_mul hlam.ne' hmu.ne', neg_add]
  · intro lam mu hlam hmu x
    change dist (homothetyGroupExt H P (-Real.log lam) x)
      (homothetyGroupExt H P (-Real.log mu) x) = |lam - mu| * dist x₀ x
    rw [hEray, neg_neg, neg_neg, Real.exp_log hlam, Real.exp_log hmu]

/-- **(Dil-3/4) `HomothetySemigroupExtensionStatement`, proved** ((Dil-3) and (Dil-4)). -/
theorem homothetySemigroupExtension : HomothetySemigroupExtensionStatement :=
  homothetySemigroupExtension_of_inverse homothetySemigroupInverse

/-- **(R6a)** over hmink, (Hv-2), (Dil-1) and (Dil-2); (Dil-3), (Dil-4) and (Dil-5) proved. -/
theorem box218ConeDilation_of_flowChildren (hmink : Box218MinkowskiStatement)
    (hconf : HomothetyFlowConformalStatement) (hhom : Box218ContractingFlowHomothetyStatement)
    (hdense : Box218ContractingFlowDenseStatement) : Box218ConeDilationStatement :=
  box218ConeDilation_of_openChildren hmink hconf hhom hdense homothetySemigroupInverse

end RicciFlow.Bamler.Structure
