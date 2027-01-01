import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A bundle-fiber Duhamel remainder estimate with both endpoints

This Banach-valued argument follows the proof pattern of Ayush's two-form
column remainder without editing that specialization. A pointwise heat
smoothing bound and a uniform smooth-input graph bound control the forcing.
The exact derivative identity and both endpoint limits must then identify
the actual heat-evolved parametrix column. No kernel/parametrix equality or
remainder estimate is assumed.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An original Banach-valued curve with bounded derivative and the specified
one-sided endpoint limits has displacement at most bound times interval length.
Completeness and integrability hypotheses are not needed for this inequality. -/
theorem norm_sub_le_of_deriv_bound_endpoints {Φ Φ' : ℝ → F} {t B : ℝ} {a b : F}
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (Φ' s) s)
    (hb : ∀ s ∈ Ioo 0 t, ‖Φ' s‖ ≤ B) (ht : 0 < t)
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 a))
    (h1 : Tendsto Φ (𝓝[<] t) (𝓝 b)) :
    ‖b - a‖ ≤ B * t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb (t / 2) ⟨by linarith, by linarith⟩)
  have hstep : ∀ ε s, 0 < ε → ε ≤ s → s < t → ‖Φ s - Φ ε‖ ≤ B * t := by
    intro ε s hε hεs hs
    have hsub : Icc ε s ⊆ Ioo 0 t :=
      fun _ hr => ⟨hε.trans_le hr.1, hr.2.trans_lt hs⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ) (f' := Φ')
      (a := ε) (b := s) (C := B)
      (fun r hr => (hd r (hsub hr)).hasDerivWithinAt)
      (fun r hr => hb r (hsub (Ico_subset_Icc_self hr)))
      s (right_mem_Icc.mpr hεs)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have hmid : ∀ s ∈ Ioo 0 t, ‖Φ s - a‖ ≤ B * t := by
    intro s hs
    have hlim : Tendsto (fun ε => ‖Φ s - Φ ε‖) (𝓝[>] 0) (𝓝 ‖Φ s - a‖) :=
      (tendsto_const_nhds.sub h0).norm
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    exact hstep ε s hε.1 hε.2.le hs.2
  have hlim : Tendsto (fun s => ‖Φ s - a‖) (𝓝[<] t) (𝓝 ‖b - a‖) :=
    (h1.sub tendsto_const_nhds).norm
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hmid s hs

variable {H E : Type*} [NormedAddCommGroup H]

omit [NormedSpace ℝ F] in
/-- Early-time smoothing and a smooth-input graph estimate together bound the
actual propagated forcing, uniformly even near the terminal endpoint. The
power p=2 is the intended four-dimensional Sobolev heat bound. -/
theorem norm_heat_forcing_le
    (heat : ℝ → H → F) (inc graph : E → H) (p : ℕ)
    {C₀ C₁ A t s : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (ht1 : t ≤ 1) (hs : s ∈ Ioo 0 t)
    (hearly : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ v : H,
      ‖heat τ v‖ ≤ (C₀ / τ ^ p) * ‖v‖)
    (hlate : ∀ τ : ℝ, 0 < τ → ∀ v : E, ‖heat τ (inc v)‖ ≤ C₁ * ‖graph v‖)
    (v : E) (hsmall : ‖inc v‖ ≤ A * s ^ p) (hgraph : ‖graph v‖ ≤ A) :
    ‖heat (t - s) (inc v)‖ ≤ (C₀ + C₁) * A := by
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hτ1 : t - s ≤ 1 := by linarith [hs.1]
  by_cases hsplit : s ≤ t - s
  · calc
      _ ≤ (C₀ / (t - s) ^ p) * ‖inc v‖ := hearly _ hτ hτ1 _
      _ ≤ (C₀ / (t - s) ^ p) * (A * s ^ p) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (C₀ * A) * (s ^ p / (t - s) ^ p) := by ring
      _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hτ p)).mpr (pow_le_pow_left₀ hs.1.le hsplit p))
        (mul_nonneg hC₀ hA)
      _ ≤ (C₀ + C₁) * A := by nlinarith
  · exact (hlate _ hτ v).trans ((mul_le_mul_of_nonneg_left hgraph hC₁).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA))

/-- Duhamel's O(t) bound in the actual output fiber. `Φ` is to be the original
heat-evolved parametrix column. Its exact forced derivative and both one-sided
limits are explicit inputs, so no endpoint comparison is silently omitted. -/
theorem norm_duhamel_remainder_le
    (heat : ℝ → H → F) (inc graph : E → H) (p : ℕ)
    {C₀ C₁ A t : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hearly : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ v : H,
      ‖heat τ v‖ ≤ (C₀ / τ ^ p) * ‖v‖)
    (hlate : ∀ τ : ℝ, 0 < τ → ∀ v : E, ‖heat τ (inc v)‖ ≤ C₁ * ‖graph v‖)
    (forcing : ℝ → E) (Φ : ℝ → F) (a b : F)
    (hforcing : ∀ s ∈ Ioo 0 t, ‖inc (forcing s)‖ ≤ A * s ^ p)
    (hgraph : ∀ s ∈ Ioo 0 t, ‖graph (forcing s)‖ ≤ A)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (heat (t - s) (inc (forcing s))) s)
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 a))
    (h1 : Tendsto Φ (𝓝[<] t) (𝓝 b)) :
    ‖a - b‖ ≤ (C₀ + C₁) * A * t := by
  rw [norm_sub_rev]
  exact norm_sub_le_of_deriv_bound_endpoints hd
    (fun s hs => norm_heat_forcing_le heat inc graph p hC₀ hC₁ hA ht1 hs
      hearly hlate (forcing s) (hforcing s hs) (hgraph s hs)) ht h0 h1

end IndexTheory.SpinCIndex
