/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Periodic
import RicciFlow.Complex.ThetaGroup

/-! # A theta-invariant holomorphic function with the right values at both cusps is constant

Let `ℍ = {τ ∈ ℂ : Im τ > 0}`. Let `R` be holomorphic on `ℍ` and invariant under the two
generators of the theta group,
`R(τ + 2) = R(τ)` and `R(-1/τ) = R(τ)` for `τ ∈ ℍ`.

**Theorem.** Suppose that
* `R(τ) → 1` as `Im τ → ∞`, uniformly in `Re τ` (the cusp `∞`), and
* `R(1 - 1/τ)` is bounded for `Im τ` large (the cusp `1`; note `1 - 1/τ → 1` as `Im τ → ∞`).

Then `R ≡ 1` on `ℍ`.

This is part (b) of the plan in Elkies' argument on the DG Stacks page
`gauge-theory/donaldson/elkies.html#plan` (sections `#invariance`, `#second`).

**Why the cusp-1 hypothesis is needed.** The theta group has two cusps, `∞` and `1` (the cusp
`-1 = 1 - 2` is the same one). A Hauptmodul shows a hypothesis at `1` cannot be dropped: with
Legendre's modular function `λ`, `1 + λ(1 - λ)` is holomorphic on `ℍ`, invariant under `τ ↦ τ + 2`
and `τ ↦ -1/τ`, and tends to `1` at `∞`, but it is unbounded at the cusp `1`.

**Proof.**
1. *Invariance under the whole group* (`invariant_of_mem_thetaGroup`). The elements `g` with
   `R(g • τ) = R(τ)` for all `τ` form a subgroup containing `S` and `T²`.
2. *A limit at the cusp `1`* (`exists_tendsto_cusp_one`). The function `f(τ) = R(1 - 1/τ)` has
   period `1`: with `w = 1 - 1/(τ + 1)` one has `-1/w = -1 - 1/τ`, so
   `R(1 - 1/(τ+1)) = R(-1/w) = R(-1 - 1/τ) = R(1 - 1/τ)`. A bounded holomorphic function of
   period `1` is a bounded holomorphic function of `q = e^{2πiτ}` on a punctured disc, so by
   Riemann's removable singularity theorem it has a limit `c` as `Im τ → ∞`
   (`Function.Periodic.tendsto_at_I_inf`).
3. *The vanishing lemma* (`eq_zero_of_tendsto_cusps`). If `G` is holomorphic on `ℍ`, invariant,
   and `G → 0` at both cusps, then `G ≡ 0`. Otherwise let `ε = |G(τ₀)| > 0`. Near `∞` and near
   `±1` inside `F = {|Re τ| ≤ 1, |τ| ≥ 1}` one has `|G| < ε`. The decisive estimate is at `±1`:
   if `τ = x + iy ∈ F` with `0 ≤ x ≤ 1` then `1 - x ≤ y²`, so `|1 - τ|² ≤ 2y²` and the cusp
   parameter `u = 1/(1 - τ)` (with `τ = 1 - 1/u`) has `Im u = y/|1 - τ|² ≥ 1/(2y)`, which is large
   when `y` is small. So the maximum of `|G|` over `F` is attained in a compact rectangle
   `{|Re τ| ≤ 1, δ ≤ Im τ ≤ A}`; by invariance and the reduction to `F` it is a maximum over all
   of `ℍ`, and the maximum modulus principle makes `G` constant, hence `0` by its limit at `∞`.
4. *Conclusion.* Apply step 3 to `G = (R - 1)(R - c)`, which tends to `0` at both cusps. Then
   `R` takes only the values `1` and `c` on the connected set `ℍ`, so it is constant, and the
   limit at `∞` makes the constant `1`.
-/

open Complex Filter Topology ModularGroup MatrixGroups
open scoped UpperHalfPlane

namespace RicciFlow.Complex.ThetaConstancy

open RicciFlow.Complex.ThetaGroup

/-- For `τ` in the upper half-plane, `-1/τ` is in the upper half-plane too. -/
lemma im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have h := UpperHalfPlane.im_inv_neg_coe_pos ⟨z, hz⟩
  have e : (-1 / z) = (-z)⁻¹ := by ring
  rw [e]
  exact h

/-- The filter `Im τ → ∞` on `ℂ` (uniform in `Re τ`) is nontrivial. -/
lemma comap_im_atTop_neBot : (comap Complex.im atTop).NeBot :=
  comap_neBot fun _ ht => by
    obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
    exact ⟨a * Complex.I, by simpa using ha a le_rfl⟩

/-- **The estimate at the cusps `±1`.** If `τ = x + iy` with `0 ≤ x ≤ 1`, `x² + y² ≥ 1` and
`0 < y < 1/(2(|B| + 1))`, then `Im (1/(1 - τ)) = y/((1 - x)² + y²) ≥ B`. Indeed `x² + y² ≥ 1`
forces `1 - x ≤ 1 - x² ≤ y²`, so `(1 - x)² + y² ≤ 2y²`, and `y/(2y²) = 1/(2y) > |B| + 1`. -/
lemma cusp_ineq (B x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 1 ≤ x ^ 2 + y ^ 2) (hy : 0 < y)
    (hyδ : y < 1 / (2 * (|B| + 1))) : B ≤ y / ((1 - x) ^ 2 + y ^ 2) := by
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hyB : 2 * (|B| + 1) * y < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hyδ
    linarith
  have hy1 : y ≤ 1 := by nlinarith
  have h1 : 1 - x ≤ y ^ 2 := by nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1)]
  have h2 : (1 - x) ^ 2 ≤ (y ^ 2) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hx1) h1 2
  have h3 : (y ^ 2) ^ 2 ≤ y ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg y) (by nlinarith : (0 : ℝ) ≤ 1 - y ^ 2)]
  have hD : 0 < (1 - x) ^ 2 + y ^ 2 := by positivity
  have hDle : (1 - x) ^ 2 + y ^ 2 ≤ 2 * y ^ 2 := by linarith
  rw [le_div_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) hD.le,
    mul_le_mul_of_nonneg_left hDle hB0, mul_lt_mul_of_pos_right hyB hy]

/-- **Step 1.** A function invariant under `τ ↦ τ + 2` and `τ ↦ -1/τ` on `ℍ` is invariant under
every element of the theta group `⟨S, T²⟩`. -/
lemma invariant_of_mem_thetaGroup {R : ℂ → ℂ}
    (hT : ∀ z : ℂ, 0 < z.im → R (z + 2) = R z) (hS : ∀ z : ℂ, 0 < z.im → R (-1 / z) = R z)
    {g : SL(2, ℤ)} (hg : g ∈ thetaGroup) (z : ℍ) : R ((g • z : ℍ) : ℂ) = R z := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = R z}
      mul_mem' := fun {a b} ha hb z => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_smul, ha, hb]
      one_mem' := fun z => by simp
      inv_mem' := fun {a} ha z => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [← ha (a⁻¹ • z), smul_inv_smul] }
  have hle : thetaGroup ≤ H := by
    refine (Subgroup.closure_le H).mpr ?_
    intro g hg
    rcases hg with rfl | rfl
    · intro z
      have e : ((S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
        rw [UpperHalfPlane.modular_S_smul]
        ring
      rw [e, hS z z.im_pos]
    · intro z
      have e : ((T ^ 2 • z : ℍ) : ℂ) = (z : ℂ) + 2 := by
        have : (T ^ 2 : SL(2, ℤ)) = T ^ (2 : ℤ) := by norm_cast
        rw [this, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
        push_cast
        ring
      rw [e, hT z z.im_pos]
  exact hle hg z

/-- **Step 2.** At the cusp `1`: if `R` is holomorphic and theta-invariant on `ℍ` and `R(1 - 1/τ)`
is bounded for `Im τ` large, then `R(1 - 1/τ)` has a limit `c` as `Im τ → ∞`. The function
`R(1 - 1/τ)` has period `1`, and the removable singularity theorem in `q = e^{2πiτ}` applies. -/
lemma exists_tendsto_cusp_one {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R {z : ℂ | 0 < z.im})
    (hT : ∀ z : ℂ, 0 < z.im → R (z + 2) = R z) (hS : ∀ z : ℂ, 0 < z.im → R (-1 / z) = R z)
    (hb : ∃ C A : ℝ, ∀ z : ℂ, A < z.im → ‖R (1 - 1 / z)‖ ≤ C) :
    ∃ c : ℂ, Tendsto (fun z => R (1 - 1 / z)) (comap im atTop) (𝓝 c) := by
  obtain ⟨C, A, hCA⟩ := hb
  let f : ℂ → ℂ := fun z => if 0 < z.im then R (1 - 1 / z) else 0
  have hpos : ∀ z : ℂ, 0 < z.im → 0 < (1 - 1 / z).im := fun z hz => by
    have h := im_neg_one_div_pos hz
    have e : (1 - 1 / z).im = (-1 / z).im := by simp [neg_div]
    rw [e]
    exact h
  have hper : Function.Periodic f 1 := by
    intro z
    simp only [f, add_im, one_im, add_zero]
    split_ifs with hz
    · have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      have hz1 : z + 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this
        linarith
      have hz1' : 0 < (z + 1).im := by simpa using hz
      have hwpos : 0 < (1 - 1 / (z + 1)).im := hpos _ hz1'
      have hw' : 1 - 1 / (z + 1) = z / (z + 1) := by field_simp; ring
      have hu : -1 / (1 - 1 / (z + 1)) = -1 - 1 / z := by rw [hw']; field_simp; ring
      have hupos : 0 < (-1 - 1 / z).im := by
        have := im_neg_one_div_pos hz
        simpa [sub_eq_add_neg, neg_div] using this
      calc R (1 - 1 / (z + 1)) = R (-1 / (1 - 1 / (z + 1))) := (hS _ hwpos).symm
        _ = R (-1 - 1 / z) := by rw [hu]
        _ = R (-1 - 1 / z + 2) := (hT _ hupos).symm
        _ = R (1 - 1 / z) := by congr 1; ring
    · rfl
  have hev : f =ᶠ[comap Complex.im atTop] fun z => R (1 - 1 / z) := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
    simp only [f, ite_eq_left (show 0 < z.im from hz)]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
    have hz' : 0 < z.im := hz
    have heq : f =ᶠ[𝓝 z] fun z => R (1 - 1 / z) := by
      filter_upwards [hopen.mem_nhds hz'] with y hy
      simp only [f, ite_eq_left (show 0 < y.im from hy)]
    refine heq.differentiableAt_iff.mpr ?_
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz'
    have h1 : DifferentiableAt ℂ (fun y : ℂ => 1 - 1 / y) z :=
      (differentiableAt_const 1).sub ((differentiableAt_const 1).div differentiableAt_id hz0)
    exact (hR.differentiableAt (hopen.mem_nhds (hpos z hz'))).comp z h1
  have hbd : BoundedAtFilter (comap Complex.im atTop) f := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max A 0))] with z hz
    have hz' : max A 0 < z.im := hz
    have hz0 : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz'
    simp only [f, ite_eq_left hz0, Pi.one_apply, norm_one, mul_one]
    exact hCA z (lt_of_le_of_lt (le_max_left _ _) hz')
  exact ⟨Function.Periodic.cuspFunction 1 f 0,
    (Function.Periodic.tendsto_at_I_inf one_pos hper hhol hbd).congr' hev⟩

/-- **Step 3 (the vanishing lemma).** If `G` is holomorphic on `ℍ`, invariant under
`τ ↦ τ + 2` and `τ ↦ -1/τ`, and `G(τ) → 0` and `G(1 - 1/τ) → 0` as `Im τ → ∞`, then `G ≡ 0`
on `ℍ`. -/
lemma eq_zero_of_tendsto_cusps {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hT : ∀ z : ℂ, 0 < z.im → G (z + 2) = G z) (hS : ∀ z : ℂ, 0 < z.im → G (-1 / z) = G z)
    (hinf : Tendsto G (comap im atTop) (𝓝 0))
    (h1 : Tendsto (fun z => G (1 - 1 / z)) (comap im atTop) (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → G z = 0 := by
  intro z₀ hz₀
  by_contra hne
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = ‖G z₀‖ := ⟨_, rfl⟩
  have hε : 0 < ε := hε_def ▸ norm_pos_iff.mpr hne
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨A, -, hA⟩ := (atTop_basis.comap Complex.im).eventually_iff.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hinf).eventually (gt_mem_nhds hε))
  obtain ⟨B, -, hB⟩ := (atTop_basis.comap Complex.im).eventually_iff.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp h1).eventually (gt_mem_nhds hε))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * (|B| + 1)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hclass : ∀ w : ℂ, 0 < w.im → 1 ≤ normSq w → |w.re| ≤ 1 →
      (|w.re| ≤ 1 ∧ δ ≤ w.im ∧ w.im ≤ A) ∨ ‖G w‖ < ε := by
    intro w hw hn hre
    by_cases hlo : w.im < δ
    · right
      rw [hδ] at hlo
      have hn' : 1 ≤ w.re ^ 2 + w.im ^ 2 := by rw [normSq_apply] at hn; nlinarith
      rcases le_total 0 w.re with hx | hx
      · have hw1 : (1 : ℂ) - w ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp at this
          linarith
        have hwu : w = 1 - 1 / (1 / (1 - w)) := by field_simp; ring
        have him : (1 / (1 - w)).im = w.im / ((1 - w.re) ^ 2 + w.im ^ 2) := by
          rw [one_div, inv_im, normSq_apply]
          simp
          ring
        have hBu : B ≤ (1 / (1 - w)).im := by
          rw [him]
          exact cusp_ineq B w.re w.im hx (le_of_abs_le hre) hn' hw hlo
        rw [hwu]
        exact hB hBu
      · have hw1 : (1 : ℂ) + w ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp at this
          linarith
        have hwu : w + 2 = 1 - 1 / (-1 / (1 + w)) := by field_simp; ring
        have him : (-1 / (1 + w)).im = w.im / ((1 - -w.re) ^ 2 + w.im ^ 2) := by
          rw [neg_div, one_div, neg_im, inv_im, normSq_apply]
          simp
          ring
        have hBu : B ≤ (-1 / (1 + w)).im := by
          rw [him]
          exact cusp_ineq B (-w.re) w.im (by linarith) (by linarith [neg_abs_le w.re])
            (by nlinarith) hw hlo
        rw [← hT w hw, hwu]
        exact hB hBu
    · by_cases hhi : A ≤ w.im
      · exact Or.inr (hA hhi)
      · exact Or.inl ⟨hre, not_lt.mp hlo, (not_le.mp hhi).le⟩
  let K : Set ℂ := Set.Icc (-1) 1 ×ℂ Set.Icc δ A
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_lt_of_le hδpos hz.2.1
  have hmemK : ∀ w : ℂ, |w.re| ≤ 1 ∧ δ ≤ w.im ∧ w.im ≤ A → w ∈ K := fun w h =>
    ⟨abs_le.mp h.1, h.2.1, h.2.2⟩
  have hred : ∀ z : ℂ, 0 < z.im →
      ∃ w : ℂ, 0 < w.im ∧ 1 ≤ normSq w ∧ |w.re| ≤ 1 ∧ G w = G z := by
    intro z hz
    obtain ⟨g, hg, hn, hre⟩ := exists_smul_mem_thetaFD ⟨z, hz⟩
    exact ⟨((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ), (g • (⟨z, hz⟩ : ℍ)).im_pos, hn, hre,
      invariant_of_mem_thetaGroup hT hS hg _⟩
  obtain ⟨w₀, hw₀, hn₀, hre₀, hG₀⟩ := hred z₀ hz₀
  have hw₀K : w₀ ∈ K := by
    rcases hclass w₀ hw₀ hn₀ hre₀ with h | h
    · exact hmemK w₀ h
    · rw [hG₀] at h
      exfalso
      linarith
  have hcont : ContinuousOn (fun z => ‖G z‖) K := (hG.continuousOn.mono hKU).norm
  obtain ⟨z₁, hz₁K, hmax⟩ := hKc.exists_isMaxOn ⟨w₀, hw₀K⟩ hcont
  have hw₀z₁ : ‖G w₀‖ ≤ ‖G z₁‖ := isMaxOn_iff.mp hmax _ hw₀K
  have hmaxU : IsMaxOn (norm ∘ G) {z : ℂ | 0 < z.im} z₁ := by
    refine isMaxOn_iff.mpr fun z hz => ?_
    obtain ⟨w, hw, hn, hre, hGw⟩ := hred z hz
    change ‖G z‖ ≤ ‖G z₁‖
    rw [← hGw]
    rcases hclass w hw hn hre with h | h
    · exact isMaxOn_iff.mp hmax _ (hmemK w h)
    · rw [hG₀] at hw₀z₁
      linarith
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected hU hG (hKU hz₁K) hmaxU
  have hev : G =ᶠ[comap Complex.im atTop] fun _ => G z₁ := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
    exact hconst hz
  have := comap_im_atTop_neBot
  have h0 : G z₁ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hinf
  rw [h0, norm_zero, hG₀] at hw₀z₁
  linarith

/-- **Theorem (constancy at two cusps).** Let `R` be holomorphic on the upper half-plane `ℍ`,
with `R(τ + 2) = R(τ) = R(-1/τ)` for `τ ∈ ℍ`. If `R(τ) → 1` as `Im τ → ∞`, uniformly in `Re τ`
(the filter `comap im atTop`), and `R(1 - 1/τ)` is bounded for `Im τ` large, then `R ≡ 1` on `ℍ`.

The bound at the cusp `1` is used to produce a limit `c` there (`exists_tendsto_cusp_one`); the
product `(R - 1)(R - c)` then vanishes at both cusps and so identically
(`eq_zero_of_tendsto_cusps`); the limit at `∞` rules out the constant `c ≠ 1`. -/
theorem eq_one_of_invariant_of_tendsto : ∀ (R : ℂ → ℂ), DifferentiableOn ℂ R {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → R (z + 2) = R z) →
    (∀ z : ℂ, 0 < z.im → R (-1 / z) = R z) →
    Filter.Tendsto R (Filter.comap Complex.im Filter.atTop) (nhds 1) →
    (∃ C A : ℝ, ∀ z : ℂ, A < z.im → ‖R (1 - 1 / z)‖ ≤ C) →
    ∀ z : ℂ, 0 < z.im → R z = 1 := by
  intro R hR hT hS hinf hb
  obtain ⟨c, hc⟩ := exists_tendsto_cusp_one hR hT hS hb
  let G : ℂ → ℂ := fun z => (R z - 1) * (R z - c)
  have hG0 : ∀ z : ℂ, 0 < z.im → G z = 0 := by
    refine eq_zero_of_tendsto_cusps ?_ ?_ ?_ ?_ ?_
    · exact (hR.sub_const 1).mul (hR.sub_const c)
    · intro z hz
      simp only [G, hT z hz]
    · intro z hz
      simp only [G, hS z hz]
    · simpa using (hinf.sub_const 1).mul (hinf.sub_const c)
    · simpa using (hc.sub_const 1).mul (hc.sub_const c)
  have hU : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hmaps : Set.MapsTo R {z : ℂ | 0 < z.im} ({1, c} : Set ℂ) := by
    intro z hz
    have := hG0 z hz
    simp only [G, mul_eq_zero, sub_eq_zero] at this
    rcases this with h | h
    · simp [h]
    · simp [h]
  have hI : Complex.I ∈ {z : ℂ | 0 < z.im} := by simp
  have hconst : ∀ z : ℂ, 0 < z.im → R z = R Complex.I := fun z hz =>
    hU.constant_of_mapsTo (Set.toFinite _).isDiscrete hR.continuousOn hmaps hz hI
  have hev : R =ᶠ[comap Complex.im atTop] fun _ => R Complex.I := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
    exact hconst z hz
  have := comap_im_atTop_neBot
  have h1 : R Complex.I = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hinf
  intro z hz
  rw [hconst z hz, h1]

end RicciFlow.Complex.ThetaConstancy
