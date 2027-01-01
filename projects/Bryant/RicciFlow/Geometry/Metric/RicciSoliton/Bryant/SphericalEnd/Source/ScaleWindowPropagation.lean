/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Propagation from one cofinal family of blowdown scales -/
open Set Filter Topology
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- A property which holds at arbitrarily small positive scales and eventually
propagates from each good scale to its entire lower half-window holds throughout
a punctured right neighborhood of zero. -/
theorem eventually_of_frequently_dyadic_interval (P : ℝ → Prop)
    (hseed : ∃ᶠ r in 𝓝[>] (0 : ℝ), P r)
    (hstep : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r → ∀ s ∈ Icc (r / 2) r, P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hstep
  obtain ⟨r,hr,hrδ⟩ := (hseed.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have hP (n : ℕ) : P (r*(1/2 : ℝ)^n) := by
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      have hsmall : r*(1/2 : ℝ)^n ≤ r :=
        mul_le_of_le_one_right hrδ.1.le (pow_le_one₀ (by norm_num) (by norm_num))
      apply hδ' ⟨mul_pos hrδ.1 (pow_pos (by norm_num) _),hsmall.trans_lt hrδ.2⟩ ih
      rw [pow_succ]
      constructor <;> nlinarith [mul_nonneg hrδ.1.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n)]
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨r,hrδ.1,fun x hx => ?_⟩
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx.1 hrδ.1)
    ((div_le_one hrδ.1).mpr hx.2.le) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hsmall : r*(1/2 : ℝ)^n ≤ r :=
    mul_le_of_le_one_right hrδ.1.le (pow_le_one₀ (by norm_num) (by norm_num))
  apply hδ' ⟨mul_pos hrδ.1 (pow_pos (by norm_num) _),hsmall.trans_lt hrδ.2⟩ (hP n)
  constructor
  · have H := (lt_div_iff₀ hrδ.1).mp hn
    rw [pow_succ] at H
    linarith [show (1/2 : ℝ)^n * (1/2) * r = r*(1/2 : ℝ)^n/2 by ring]
  · simpa only [mul_comm r] using (div_le_iff₀ hrδ.1).mp hn'

/-- For a nonnegative window error, finite-window isolation and propagation under
bounded changes of scale suffice for convergence at *all* scales. The conclusion
allows arbitrarily large comparison depths. -/
theorem tendsto_all_windows_of_scale_isolation (W : ℝ → ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 < T)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hseed : ∃ᶠ r in 𝓝[>] (0 : ℝ), W T r < ε)
    (hnear : ∀ S, 0 < S → Tendsto (W S) (𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | W T r < ε}) (𝓝 0))
    (hscale : ∀ r, 0 < r → ∀ s ∈ Icc (r / 2) r, W T s ≤ W (4 * T) r) :
    ∀ S, 0 < S → Tendsto (W S) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hfour := (hnear (4 * T) (by positivity)).eventually_lt_const hε
  have hfour' := eventually_inf_principal.mp hfour
  have htail := eventually_of_frequently_dyadic_interval _ hseed (by
    filter_upwards [hfour',self_mem_nhdsWithin] with r hr hrpos hgood s hs
    exact (hscale r hrpos s hs).trans_lt (hr hgood))
  rw [inf_eq_left.mpr (le_principal_iff.mpr htail)] at hnear
  exact hnear

end BryantBlueprint.SphericalEnd
