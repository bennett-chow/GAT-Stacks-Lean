/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ModelSturm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Lower bound for the length of a Jacobi field

Source: `threetheorems/riemannian-geometry/foundations/rauch/` ("Bounds for one angular
derivative", lower half) and `threetheorems/riemannian-geometry/foundations/conjugate/`.

**Setting.** Let `γ` be a unit-speed geodesic and `J` a normal Jacobi field along it with
`J(0) = 0`, `J'(0) = w`. In a parallel orthonormal frame of the normal bundle, `J` becomes a
curve in a real inner product space `E` (the normal space), and the Jacobi equation reads
`J'' = -C(t) J`, where `C(t)u = R(u, γ')γ'` is the curvature operator. For a unit vector `u`,
`⟪C(t)u, u⟫` is the sectional curvature of the plane spanned by `γ'` and `u`. The hypothesis
`⟪C(t)u, u⟫ ≤ k‖u‖²` for all `u ∈ E` is the upper curvature bound `K ≤ k`.

Here `E` must be the *normal* space. On the full tangent space the tangent direction gives
`⟪C γ', γ'⟫ = 0`, and the bound fails for `k < 0`.

**Result.** Let `S_k` be the model function (`sin(√k t)/√k`, `t` or `sinh(√(-k) t)/√(-k)`)
from `RicciFlow.Analysis.ModelSturm`, and let `b ≤ r_k`, where `r_k = π/√k` for `k > 0` and
`r_k = ∞` for `k ≤ 0`. Then `‖J(t)‖ ≥ S_k(t)‖w‖` on `[0,b]`. If `w ≠ 0`, then `J(t) ≠ 0` on
`(0,b)`: there is no conjugate point before `π/√k`, and none at all when `k ≤ 0`.

**Proof.** Where `J ≠ 0`, the length `f = ‖J‖` has `f' = ⟪J,J'⟫/‖J‖`, and the Jacobi equation
gives
`f'' + k f = (‖J'‖²‖J‖² - ⟪J,J'⟫²)/‖J‖³ + (k‖J‖² - ⟪C J, J⟫)/‖J‖ ≥ 0`.
The first term is nonnegative by Cauchy–Schwarz and the second by the curvature bound.
Since `J(0) = 0` and `J'(0) = w`, `f(0) = 0` with right derivative `‖w‖`. The scalar Sturm
comparison (`sturm_lower`) then gives `f ≥ S_k ‖w‖` on any interval `[0,c]` on which `J` has no
zero in `(0,c)`. The length is not differentiable at a zero of `J`, so the zero set is handled
first. If `J` had a zero in `(0,b)`, take the first one, `t₁` (it is positive since `J(t)/t → w`).
The comparison on `[0,t₁]` gives `0 = ‖J(t₁)‖ ≥ S_k(t₁)‖w‖ > 0`, because `t₁ < b ≤ r_k`.

Only the derivatives of `J` and `J'` are used. Continuity or symmetry of `C(t)` is not needed,
and `E` need not be finite-dimensional.
-/

open Filter Topology Set

namespace RicciFlow.Geometry.Comparison.JacobiNormBound

open RicciFlow.Analysis.ModelSturm

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Where a curve `f` does not vanish, its length `‖f‖` is differentiable with derivative
`⟪f, f'⟫/‖f‖`. (Write `‖f‖ = √(‖f‖²)` and use `(‖f‖²)' = 2⟪f, f'⟫`.) -/
lemma hasDerivAt_norm {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have hn : 0 < ‖f t‖ := norm_pos_iff.2 h0
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  have e : (fun s => √(‖f s‖ ^ 2)) = fun s => ‖f s‖ :=
    funext fun s => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp

/-- If `J(0) = 0` and `J` has right derivative `w` at `0`, then `‖J‖` has right derivative
`‖w‖` at `0`: for `t ≥ 0`, `|‖J t‖ - t‖w‖| ≤ ‖J t - t w‖ = o(t)`. -/
lemma hasDerivWithinAt_norm_zero {J : ℝ → E} {w : E} (hJ0 : J 0 = 0)
    (hJw : HasDerivWithinAt J w (Ici 0) 0) :
    HasDerivWithinAt (fun t => ‖J t‖) ‖w‖ (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO] at hJw ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hJw
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) ≤ t)
  simp only [hJ0, norm_zero, sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs]
  have e : t * ‖w‖ = ‖t • w‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  rw [e]
  exact abs_norm_sub_norm_le _ _

/-- If `J(0) = 0` and `J` has right derivative `w ≠ 0` at `0`, then `J(t) ≠ 0` for all small
`t > 0`: the slope `‖J t‖/t` tends to `‖w‖ > 0`. -/
lemma eventually_ne_zero {J : ℝ → E} {w : E} (hw : w ≠ 0) (hJ0 : J 0 = 0)
    (hJw : HasDerivWithinAt J w (Ici 0) 0) : ∀ᶠ t in 𝓝[>] 0, J t ≠ 0 := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_norm_zero hJ0 hJw)
  have h' := h.mono_left (nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => ⟨le_of_lt hx, ne_of_gt hx⟩)
  filter_upwards [h'.eventually (lt_mem_nhds (norm_pos_iff.2 hw)), self_mem_nhdsWithin]
    with t ht (htpos : (0 : ℝ) < t) hJt
  simp [slope_def_field, hJ0, hJt] at ht

end Helpers

/-- **The comparison before the first zero.** Suppose `J ≠ 0` on `(0,c)` with `c ≤ b` and
`c ≤ r_k`. Then `S_k(t)‖w‖ ≤ ‖J(t)‖` on `[0,c]`.

Put `f = ‖J‖/‖w‖`. On `(0,c)`, `‖J‖' = ⟪J,J'⟫/‖J‖`, and with `J'' = -C J`,
`‖J‖'' + k‖J‖ = (‖J'‖²‖J‖² - ⟪J,J'⟫²)/‖J‖³ + (k‖J‖² - ⟪C J, J⟫)/‖J‖ ≥ 0`.
The first term is `≥ 0` by Cauchy–Schwarz and the second by the curvature bound `hC`.
`sturm_lower` then gives `S_k ≤ f`. -/
lemma bound_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ → E →L[ℝ] E} {k b c : ℝ} {J J' : ℝ → E} {w : E} (hw : w ≠ 0) (hcb : c ≤ b)
    (hc : 0 < k → Real.sqrt k * c ≤ Real.pi)
    (hC : ∀ t ∈ Ioo 0 b, ∀ u : E, inner ℝ (C t u) u ≤ k * ‖u‖ ^ 2)
    (hJc : ContinuousOn J (Icc 0 b)) (hJ0 : J 0 = 0) (hJw : HasDerivWithinAt J w (Ici 0) 0)
    (hJ' : ∀ t ∈ Ioo 0 b, HasDerivAt J (J' t) t)
    (hJ'' : ∀ t ∈ Ioo 0 b, HasDerivAt J' (-(C t (J t))) t)
    (hne : ∀ t ∈ Ioo 0 c, J t ≠ 0) : ∀ t ∈ Icc 0 c, S k t * ‖w‖ ≤ ‖J t‖ := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsub : Ioo 0 c ⊆ Ioo 0 b := Ioo_subset_Ioo_right hcb
  have hd1 : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s => ‖J s‖)
      (inner ℝ (J t) (J' t) / ‖J t‖) t := fun t ht =>
    hasDerivAt_norm (hJ' t (hsub ht)) (hne t ht)
  have hd2 : ∀ t ∈ Ioo 0 c, HasDerivAt (fun s => inner ℝ (J s) (J' s) / ‖J s‖)
      (((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
        inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2) t :=
    fun t ht => ((hJ' t (hsub ht)).inner ℝ (hJ'' t (hsub ht))).div (hd1 t ht)
      (norm_pos_iff.2 (hne t ht)).ne'
  obtain ⟨-, hle⟩ := sturm_lower (k := k) (b := c) (f := fun t => ‖J t‖ / ‖w‖)
    (f' := fun t => inner ℝ (J t) (J' t) / ‖J t‖ / ‖w‖)
    (f'' := fun t => ((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
        inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2 / ‖w‖) hc
    ((hJc.mono (Icc_subset_Icc_right hcb)).norm.div_const _)
    (by simp [hJ0])
    (by
      have h := (hasDerivWithinAt_norm_zero hJ0 hJw).div_const ‖w‖
      rwa [div_self hwpos.ne'] at h)
    (fun t ht => (hd1 t ht).div_const _)
    (fun t ht => (hd2 t ht).div_const _)
    (fun t ht => by
      have hn : 0 < ‖J t‖ := norm_pos_iff.2 (hne t ht)
      have hCS : inner ℝ (J t) (J' t) ^ 2 ≤ ‖J t‖ ^ 2 * ‖J' t‖ ^ 2 := by
        have h := abs_real_inner_le_norm (J t) (J' t)
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hk := hC t (hsub ht) (J t)
      have hcomm : inner ℝ (J t) (-(C t (J t))) = -inner ℝ (C t (J t)) (J t) := by
        rw [inner_neg_right, real_inner_comm]
      have hJJ : inner ℝ (J' t) (J' t) = ‖J' t‖ ^ 2 := real_inner_self_eq_norm_sq _
      have key : 0 ≤ ((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2 + k * ‖J t‖ := by
        have e : ((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
            inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2 + k * ‖J t‖ =
            ((‖J t‖ ^ 2 * ‖J' t‖ ^ 2 - inner ℝ (J t) (J' t) ^ 2) +
              (k * ‖J t‖ ^ 2 - inner ℝ (C t (J t)) (J t)) * ‖J t‖ ^ 2) / ‖J t‖ ^ 3 := by
          rw [hcomm, hJJ]
          field_simp
          ring
        rw [e]
        refine div_nonneg (add_nonneg (sub_nonneg.2 hCS) (mul_nonneg (sub_nonneg.2 hk)
          (sq_nonneg _))) (pow_nonneg hn.le 3)
      have e2 : ((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) * ‖J t‖ -
          inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2 / ‖w‖ +
          k * (‖J t‖ / ‖w‖) = (((inner ℝ (J t) (-(C t (J t))) + inner ℝ (J' t) (J' t)) *
            ‖J t‖ - inner ℝ (J t) (J' t) * (inner ℝ (J t) (J' t) / ‖J t‖)) / ‖J t‖ ^ 2 +
            k * ‖J t‖) / ‖w‖ := by ring
      rw [e2]
      exact div_nonneg key hwpos.le)
  intro t ht
  have h := hle t ht
  rwa [le_div_iff₀ hwpos] at h

/-- **Lower bound for the length of a Jacobi field.** Let `C(t)` be operators on a real inner
product space `E` with `⟪C(t)u, u⟫ ≤ k‖u‖²` for `t ∈ (0,b)` (the upper curvature bound `K ≤ k`
on the normal space). Let `J` be continuous on `[0,b]` with `J(0) = 0`, right derivative `w` at
`0`, and on `(0,b)` derivatives `J'` and `J'' = -C(t)J`. If `b ≤ r_k` (that is, `√k b ≤ π`
when `k > 0`), then `S_k(t)‖w‖ ≤ ‖J(t)‖` on `[0,b]`, and if `w ≠ 0` then `J` has no zero in `(0,b)`.

The radius hypothesis is used only to keep `S_k > 0` on `(0,b)`; it is needed for the second
conclusion (`J(t) = sin t · w` with `C = id` vanishes at `π`). -/
theorem norm_jacobi_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ → E →L[ℝ] E) (k b : ℝ) (J J' : ℝ → E) (w : E)
    (hb : 0 < k → Real.sqrt k * b ≤ Real.pi)
    (hC : ∀ t ∈ Ioo 0 b, ∀ u : E, inner ℝ (C t u) u ≤ k * ‖u‖ ^ 2)
    (hJc : ContinuousOn J (Icc 0 b)) (hJ0 : J 0 = 0) (hJw : HasDerivWithinAt J w (Ici 0) 0)
    (hJ' : ∀ t ∈ Ioo 0 b, HasDerivAt J (J' t) t)
    (hJ'' : ∀ t ∈ Ioo 0 b, HasDerivAt J' (-(C t (J t))) t) :
    (∀ t ∈ Icc 0 b, S k t * ‖w‖ ≤ ‖J t‖) ∧ (w ≠ 0 → ∀ t ∈ Ioo 0 b, J t ≠ 0) := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨fun t _ => by simp, fun h => absurd rfl h⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnz : ∀ t ∈ Ioo 0 b, J t ≠ 0 := by
    intro t₀ ht₀ hJt₀
    obtain ⟨u, hu, hIoo⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset).1 (eventually_ne_zero hw hJ0 hJw)
    have hu0 : (0 : ℝ) < u := hu
    have hut : u ≤ t₀ := by
      by_contra h
      exact hIoo ⟨ht₀.1, lt_of_not_ge h⟩ hJt₀
    set K := Icc u t₀ ∩ J ⁻¹' {0} with hK
    have hKc : IsCompact K := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hJc.mono (Icc_subset_Icc hu0.le ht₀.2.le)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    obtain ⟨t₁, ⟨ht₁I, ht₁0⟩, hleast⟩ := hKc.exists_isLeast ⟨t₀, ⟨⟨hut, le_rfl⟩, hJt₀⟩⟩
    have ht₁ : t₁ ∈ Ioo 0 b := ⟨hu0.trans_le ht₁I.1, ht₁I.2.trans_lt ht₀.2⟩
    have hne : ∀ s ∈ Ioo 0 t₁, J s ≠ 0 := by
      intro s hs hJs
      rcases lt_or_ge s u with hsu | hsu
      · exact hIoo ⟨hs.1, hsu⟩ hJs
      · exact absurd (hleast ⟨⟨hsu, hs.2.le.trans ht₁I.2⟩, hJs⟩) (not_le.2 hs.2)
    have h := bound_of_ne_zero hw ht₁.2.le
      (fun hk => (mul_le_mul_of_nonneg_left ht₁.2.le (Real.sqrt_nonneg k)).trans (hb hk))
      hC hJc hJ0 hJw hJ' hJ'' hne t₁ ⟨ht₁.1.le, le_rfl⟩
    have hS := S_pos_of_mem_Ioo hb ht₁
    have h0 : J t₁ = 0 := ht₁0
    rw [h0, norm_zero] at h
    exact absurd h (not_le.2 (mul_pos hS hwpos))
  exact ⟨bound_of_ne_zero hw le_rfl hb hC hJc hJ0 hJw hJ' hJ'' hnz, fun _ => hnz⟩

end RicciFlow.Geometry.Comparison.JacobiNormBound
