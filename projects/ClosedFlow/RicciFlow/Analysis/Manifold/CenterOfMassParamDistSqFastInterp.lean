/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqSeqMinFast
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear
import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteOrder
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The fast-subsequence interpolation: `G2FastInterpStatement` holds

`g2FastInterp` proves `G2FastInterpStatement`. With a cutoff `ψ = 1` on `B̄(q₀, R)` supported in
`B̄(q₀, 2R) ⊆ Ω`, `D j = ψ (G (n (m j)) - Ginf)` (globally `C^∞`, compactly supported), a bump `χ`
at `4` of radius `1`, and `L j (s, τ, x) = 2^{j + 2} τ`,
`H = symPart (Ginf ∘ π + ∑' j, χ (L j ·) • D j ∘ π)`, `π ((s, τ), x) = (s, x)`.
The subsequence `m j ≥ j` is chosen with `‖∂^b D j‖ ≤ ε j` for `b ≤ j` (`C^j` convergence of
`ψ G k → ψ Ginf`, `MapCPConvergenceOn.bilinear`), where `(2^{j + 2})^i ε j ≤ η / 2^j` for `i ≤ j`.
Leibniz (`norm_iteratedFDeriv_smul_le`) gives summable bounds for every order (finitely many
early terms are bounded by compact support), so the series is `C^∞` (`contDiff_tsum`). At
`τ j = 2^{-j}` only the `j`-th bump is nonzero, so `H ((s, τ j), x) = G (n (m j)) (s, x)` on the
ball, and `‖∑'‖ ≤ 2 η = c / 2` keeps `H` positive definite.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

section Bounds

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_comp_clm_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) {f : Y → Z} (hf : ContDiff ℝ ∞ f) (x : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x => f (L x)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  have h := L.iteratedFDeriv_comp_right hf x (i := i) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- Leibniz bound for `x ↦ χ (L x) • Eg (π x)`. -/
theorem norm_iteratedFDeriv_smul_comp_le {χ : ℝ → ℝ} {Eg : Y → F} (hχ : ContDiff ℝ ∞ χ)
    (hE : ContDiff ℝ ∞ Eg) (L : X →L[ℝ] ℝ) (π : X →L[ℝ] Y) {A M : ℕ → ℝ}
    (hA : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ A i) (hM : ∀ b y, ‖iteratedFDeriv ℝ b Eg y‖ ≤ M b)
    (hπ : ‖π‖ ≤ 1) (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (fun x => χ (L x) • Eg (π x)) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * ‖L‖ ^ i) * M (k - i) := by
  refine (norm_iteratedFDeriv_smul_le (hχ.comp L.contDiff) (hE.comp π.contDiff) x
    (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hA0 : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  have hM0 : 0 ≤ M (k - i) := (norm_nonneg _).trans (hM (k - i) (π x))
  have h1 : ‖iteratedFDeriv ℝ i (fun x => χ (L x)) x‖ ≤ A i * ‖L‖ ^ i :=
    (norm_iteratedFDeriv_comp_clm_le L hχ x i).trans
      (mul_le_mul_of_nonneg_right (hA i _) (by positivity))
  have h2 : ‖iteratedFDeriv ℝ (k - i) (fun x => Eg (π x)) x‖ ≤ M (k - i) := by
    refine (norm_iteratedFDeriv_comp_clm_le π hE x (k - i)).trans ?_
    calc ‖iteratedFDeriv ℝ (k - i) Eg (π x)‖ * ‖π‖ ^ (k - i) ≤ M (k - i) * 1 :=
          mul_le_mul (hM _ _) (pow_le_one₀ (norm_nonneg _) hπ) (by positivity) hM0
      _ = M (k - i) := mul_one _
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (by positivity)

end Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `((s, τ), x) ↦ (s, x)`. -/
def projSX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ((ℝ × ℝ) × E) →L[ℝ] (ℝ × E) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E)

theorem projSX_apply (Q : (ℝ × ℝ) × E) : projSX E Q = (Q.1.1, Q.2) := rfl

theorem norm_projSX_le : ‖projSX E‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Q => ?_
  rw [projSX_apply, one_mul, Prod.norm_def, Prod.norm_def Q]
  exact max_le_max (norm_fst_le Q.1) le_rfl

/-- `((s, τ), x) ↦ 2^{j + 2} τ`. -/
def scaleTau (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    ((ℝ × ℝ) × E) →L[ℝ] ℝ :=
  ((2 : ℝ) ^ (j + 2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E))

theorem scaleTau_apply (j : ℕ) (Q : (ℝ × ℝ) × E) : scaleTau E j Q = (2 : ℝ) ^ (j + 2) * Q.1.2 :=
  rfl

theorem norm_scaleTau_le (j : ℕ) : ‖scaleTau E j‖ ≤ (2 : ℝ) ^ (j + 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Q => ?_
  rw [scaleTau_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_snd_le Q.1).trans (norm_fst_le Q)) (by positivity)

/-- The bump at `τ = 2^{-j}`: `L i (2^{-j}) = 4` iff `i = j`, else at distance `≥ 1` from `4`. -/
theorem one_le_dist_scale {i j : ℕ} (h : i ≠ j) :
    1 ≤ dist ((2 : ℝ) ^ (i + 2) * (1 / 2) ^ j) 4 := by
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have he : (2 : ℝ) ^ (i + 2) * (1 / 2) ^ j = 2 ^ (i + 2) / 2 ^ j := by
    rw [one_div_pow, mul_one_div]
  rw [he, Real.dist_eq]
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have hp : (2 : ℝ) ^ (i + 2) ≤ 2 * 2 ^ j := by
      calc (2 : ℝ) ^ (i + 2) ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * 2 ^ j := by ring
    have ha : (2 : ℝ) ^ (i + 2) / 2 ^ j ≤ 2 := by rw [div_le_iff₀ h2j]; linarith
    rw [abs_sub_comm]
    exact le_abs.2 (Or.inl (by linarith))
  · have hp : 8 * (2 : ℝ) ^ j ≤ 2 ^ (i + 2) := by
      calc 8 * (2 : ℝ) ^ j = 2 ^ (j + 3) := by ring
        _ ≤ 2 ^ (i + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have ha : 8 ≤ (2 : ℝ) ^ (i + 2) / 2 ^ j := by rw [le_div_iff₀ h2j]; linarith
    exact le_abs.2 (Or.inl (by linarith))

theorem scale_self (j : ℕ) : (2 : ℝ) ^ (j + 2) * (1 / 2) ^ j = 4 := by
  rw [one_div_pow, mul_one_div, show (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j by ring]
  field_simp

section Series

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Smoothness of the interpolating series.** -/
theorem contDiff_interpSeries {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {A : ℕ → ℝ}
    (hA : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ A i) {D : ℕ → ℝ × E → F}
    (hD : ∀ j, ContDiff ℝ ∞ (D j)) {εj : ℕ → ℝ} {η : ℝ}
    (hsmall : ∀ j b, b ≤ j → ∀ q, ‖iteratedFDeriv ℝ b (D j) q‖ ≤ εj j)
    (hbdd : ∀ j b, ∃ S : ℝ, ∀ q, ‖iteratedFDeriv ℝ b (D j) q‖ ≤ S)
    (hεle : ∀ j i, i ≤ j → ((2 : ℝ) ^ (j + 2)) ^ i * εj j ≤ η / 2 ^ j) :
    ContDiff ℝ ∞ fun Q : (ℝ × ℝ) × E => ∑' j, χ (scaleTau E j Q) • D j (projSX E Q) := by
  choose S hS using hbdd
  obtain ⟨Mb, hMb, hMbe⟩ : ∃ Mb : ℕ → ℕ → ℝ, (∀ b j q, ‖iteratedFDeriv ℝ b (D j) q‖ ≤ Mb b j) ∧
      ∀ b j, b ≤ j → Mb b j = εj j := by
    refine ⟨fun b j => if b ≤ j then εj j else S j b, fun b j q => ?_, fun b j h => by simp [h]⟩
    by_cases h : b ≤ j
    · simp only [h, ↓reduceIte]; exact hsmall j b h q
    · simp only [h, ↓reduceIte]; exact hS j b q
  have hA0 : ∀ i, 0 ≤ A i := fun i => (norm_nonneg _).trans (hA i 0)
  have hMb0 : ∀ b j, 0 ≤ Mb b j := fun b j => (norm_nonneg _).trans (hMb b j 0)
  refine contDiff_tsum (N := ⊤)
    (v := fun k j => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (A i * ((2 : ℝ) ^ (j + 2)) ^ i) * Mb (k - i) j)
    (fun j => (hχ.comp (scaleTau E j).contDiff).smul ((hD j).comp (projSX E).contDiff))
    (fun k _ => ?_) (fun k j Q _ => ?_)
  · have hle : ∀ j, k ≤ j → ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (A i * ((2 : ℝ) ^ (j + 2)) ^ i) * Mb (k - i) j ≤
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i) * (η / 2 ^ j) := by
      intro j hj
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hMbe (k - i) j (by omega)]
      have h := hεle j i (hik.trans hj)
      calc (k.choose i : ℝ) * (A i * ((2 : ℝ) ^ (j + 2)) ^ i) * εj j
          = (k.choose i : ℝ) * A i * (((2 : ℝ) ^ (j + 2)) ^ i * εj j) := by ring
        _ ≤ (k.choose i : ℝ) * A i * (η / 2 ^ j) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (hA0 i))
    have hgeom : Summable fun j : ℕ =>
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i) * (η / 2 ^ (j + k)) := by
      refine (summable_geometric_two.mul_left
        ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i) * (η / 2 ^ k))).congr fun j => ?_
      rw [pow_add, one_div_pow]
      field_simp
    refine (summable_nat_add_iff k).1 (Summable.of_nonneg_of_le (fun j => ?_)
      (fun j => hle (j + k) (by omega)) hgeom)
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA0 i) (by positivity)))
        (hMb0 _ _)
  · refine (norm_iteratedFDeriv_smul_comp_le hχ (hD j) (scaleTau E j) (projSX E) hA
      (fun b y => hMb b j y) norm_projSX_le k Q).trans (Finset.sum_le_sum fun i _ => ?_)
    have hL : ‖scaleTau E j‖ ^ i ≤ ((2 : ℝ) ^ (j + 2)) ^ i :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_scaleTau_le j) i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hL (hA0 i)) (Nat.cast_nonneg _)) (hMb0 _ _)

omit [CompleteSpace F] in
/-- **The series is small.** -/
theorem norm_interpSeries_le {χ : ℝ → ℝ} (hχ1 : ∀ y, |χ y| ≤ 1) {D : ℕ → ℝ × E → F}
    {η : ℝ} (hD : ∀ j q, ‖D j q‖ ≤ η / 2 ^ j) (Q : (ℝ × ℝ) × E) :
    ‖∑' j, χ (scaleTau E j Q) • D j (projSX E Q)‖ ≤ 2 * η := by
  have hb : ∀ j, ‖χ (scaleTau E j Q) • D j (projSX E Q)‖ ≤ 2 * η / 2 / 2 ^ j := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, show 2 * η / 2 / 2 ^ j = η / 2 ^ j by ring]
    have h1 := hχ1 (scaleTau E j Q)
    have h2 := hD j (projSX E Q)
    have h3 : 0 ≤ η / 2 ^ j := (norm_nonneg _).trans h2
    calc |χ (scaleTau E j Q)| * ‖D j (projSX E Q)‖ ≤ 1 * (η / 2 ^ j) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = η / 2 ^ j := one_mul _
  have hs := summable_geometric_two' (2 * η)
  calc ‖∑' j, χ (scaleTau E j Q) • D j (projSX E Q)‖
      ≤ ∑' j, ‖χ (scaleTau E j Q) • D j (projSX E Q)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs)
    _ ≤ ∑' j : ℕ, 2 * η / 2 / 2 ^ j :=
        Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs) hs
    _ = 2 * η := tsum_geometric_two' _

end Series

section Cutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `C^j`-smallness of `ψ (G k - Ginf)` on a compact `K ⊆ Ω` for large `k`. -/
theorem eventually_cutoff_small {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {G : ℕ → ℝ × E → F}
    {Ginf : ℝ × E → F} (hGinf : ContDiffOn ℝ ∞ Ginf Ω)
    (hGs : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q)
    (hconv : MapCInfConvergenceOnCompacts Ω G Ginf) {K : Set (ℝ × E)} (hKc : IsCompact K)
    (hK : K ⊆ Ω) {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k in atTop, (∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) ∧
      ∀ b ≤ j, ∀ q ∈ K, ‖iteratedFDeriv ℝ b (fun y => ψ y • (G k y - Ginf y)) q‖ ≤ e := by
  have hc := MapCPConvergenceOn.bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    hKc (MapCPConvergenceOn.const_seq (K := K) (p := j) ψ) (hconv K hKc hK j)
    (fun x _ => hψ.contDiffAt.of_le (by exact_mod_cast le_top))
    (fun x hx => (hGinf.contDiffAt (hΩ.mem_nhds (hK hx))).of_le (by exact_mod_cast le_top))
    (Eventually.of_forall fun _ x _ => hψ.contDiffAt.of_le (by exact_mod_cast le_top))
    ((hGs K hK hKc).mono fun k hk x hx => (hk x hx).of_le (by exact_mod_cast le_top))
  obtain ⟨k0, hk0⟩ := hc e he
  filter_upwards [hGs K hK hKc, eventually_ge_atTop k0] with k hk1 hk2
  refine ⟨hk1, fun b hb q hq => ?_⟩
  have h := hk0 k hk2 b hb q hq
  have hfun : (fun y => ψ y • (G k y - Ginf y)) = fun y =>
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) (ψ y) (G k y) -
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) (ψ y) (Ginf y) := by
    funext y
    simp [smul_sub]
  rw [hfun]
  exact h

/-- The cut-off difference `ψ (G' - Ginf)` is globally `C^∞`, vanishes to all orders off `K`,
and has bounded derivatives. -/
theorem cutoff_term_props {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {G' Ginf : ℝ × E → F}
    (hGinf : ContDiffOn ℝ ∞ Ginf Ω) {K : Set (ℝ × E)} (hK : K ⊆ Ω) {ψ : ℝ × E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψK : tsupport ψ ⊆ K)
    (hG' : ∀ q ∈ K, ContDiffAt ℝ ∞ G' q) :
    ContDiff ℝ ∞ (fun y => ψ y • (G' y - Ginf y)) ∧
      (∀ b q, q ∉ K → iteratedFDeriv ℝ b (fun y => ψ y • (G' y - Ginf y)) q = 0) ∧
      ∀ b, ∃ S : ℝ, ∀ q, ‖iteratedFDeriv ℝ b (fun y => ψ y • (G' y - Ginf y)) q‖ ≤ S := by
  have hcd : ContDiff ℝ ∞ (fun y => ψ y • (G' y - Ginf y)) := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q ∈ K
    · exact hψ.contDiffAt.smul ((hG' q hq).sub (hGinf.contDiffAt (hΩ.mem_nhds (hK hq))))
    · have h0 : ψ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hq (hψK h))
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  have hts : tsupport (fun y => ψ y • (G' y - Ginf y)) ⊆ tsupport ψ :=
    tsupport_smul_subset_left _ _
  refine ⟨hcd, fun b q hq => ?_, fun b => ?_⟩
  · by_contra hne
    exact hq (hψK (hts (support_iteratedFDeriv_subset b hne)))
  · have hcs : HasCompactSupport (fun y => ψ y • (G' y - Ginf y)) :=
      hψc.mono fun y hy h => hy (by simp [h])
    exact (hcd.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (hcs.iteratedFDeriv b)

end Cutoff

theorem projSX_mem_ball {q₀ : ℝ × E} {R : ℝ} {Q : (ℝ × ℝ) × E}
    (hQ : Q ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R) : projSX E Q ∈ Metric.ball q₀ R := by
  rw [Metric.mem_ball] at hQ ⊢
  rw [Prod.dist_eq] at hQ
  rw [projSX_apply, Prod.dist_eq]
  calc max (dist Q.1.1 q₀.1) (dist Q.2 q₀.2)
      ≤ max (dist Q.1 (q₀.1, (0 : ℝ))) (dist Q.2 q₀.2) :=
        max_le_max (by rw [Prod.dist_eq]; exact le_max_left _ _) le_rfl
    _ < R := hQ

/-- **`G2FastInterpStatement` holds.** -/
theorem g2FastInterp : G2FastInterpStatement := by
  intro E _ _ _ Ω hΩ G Ginf hGinf hGs hconv hsym q₀ hq₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ q₀ hq₀
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 < R ∧ 2 * R < ε := ⟨ε / 4, by positivity, by linarith⟩
  have hK : Metric.closedBall q₀ (2 * R) ⊆ Ω := (Metric.closedBall_subset_ball hR2).trans hball
  have hKc : IsCompact (Metric.closedBall q₀ (2 * R)) := isCompact_closedBall _ _
  obtain ⟨c, hc, hlow⟩ := exists_uniform_lower_of_pos hKc (hGinf.1.continuousOn.mono hK)
    (fun q hq => hGinf.2.2 q (hK hq))
  obtain ⟨ψ, hψ1, hψ2⟩ : ∃ ψ : ContDiffBump q₀, ψ.rIn = R ∧ ψ.rOut = 2 * R :=
    ⟨⟨R, 2 * R, hR, by linarith⟩, rfl, rfl⟩
  obtain ⟨χ, hχ1, hχ2⟩ : ∃ χ : ContDiffBump (4 : ℝ), χ.rIn = 1 / 2 ∧ χ.rOut = 1 :=
    ⟨⟨1 / 2, 1, by norm_num, by norm_num⟩, rfl, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  have hψK : tsupport ψ ⊆ Metric.closedBall q₀ (2 * R) := by rw [ψ.tsupport_eq, hψ2]
  have hAex : ∀ i : ℕ, ∃ A : ℝ, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ A := fun i =>
    (hχs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose A hA using hAex
  obtain ⟨η, hη, hηc⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ c / 2 := ⟨c / 4, by positivity, by linarith⟩
  obtain ⟨εj, hεpos, hεle⟩ : ∃ εj : ℕ → ℝ, (∀ j, 0 < εj j) ∧
      ∀ j i, i ≤ j → ((2 : ℝ) ^ (j + 2)) ^ i * εj j ≤ η / 2 ^ j := by
    refine ⟨fun j => η / (((2 : ℝ) ^ (j + 2)) ^ j * 2 ^ j), fun j => by positivity,
      fun j i hij => ?_⟩
    have hpow : ((2 : ℝ) ^ (j + 2)) ^ i ≤ ((2 : ℝ) ^ (j + 2)) ^ j :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hij
    calc ((2 : ℝ) ^ (j + 2)) ^ i * (η / (((2 : ℝ) ^ (j + 2)) ^ j * 2 ^ j))
        ≤ ((2 : ℝ) ^ (j + 2)) ^ j * (η / (((2 : ℝ) ^ (j + 2)) ^ j * 2 ^ j)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = η / 2 ^ j := by field_simp
  refine ⟨R, hR, fun n hn => ?_⟩
  have hsel : ∀ j : ℕ, ∃ i, j ≤ i ∧ ((∀ q ∈ Metric.closedBall q₀ (2 * R),
      ContDiffAt ℝ ∞ (G (n i)) q) ∧ ∀ b ≤ j, ∀ q ∈ Metric.closedBall q₀ (2 * R),
        ‖iteratedFDeriv ℝ b (fun y => ψ y • (G (n i) y - Ginf y)) q‖ ≤ εj j) := fun j =>
    ((eventually_ge_atTop j).and (hn.eventually (eventually_cutoff_small hΩ hGinf.1 hGs hconv
      hKc hK hψs j (hεpos j)))).exists
  choose m hm hmP using hsel
  have hD := fun j => cutoff_term_props hΩ hGinf.1 hK hψs ψ.hasCompactSupport hψK (hmP j).1
  have hsmall : ∀ j b, b ≤ j → ∀ q,
      ‖iteratedFDeriv ℝ b (fun y => ψ y • (G (n (m j)) y - Ginf y)) q‖ ≤ εj j := by
    intro j b hb q
    by_cases hq : q ∈ Metric.closedBall q₀ (2 * R)
    · exact (hmP j).2 b hb q hq
    · rw [(hD j).2.1 b q hq, norm_zero]; exact (hεpos j).le
  have hser := contDiff_interpSeries hχs hA (fun j => (hD j).1) hsmall
    (fun j b => (hD j).2.2 b) hεle
  have hDη : ∀ j q, ‖ψ q • (G (n (m j)) q - Ginf q)‖ ≤ η / 2 ^ j := fun j q => by
    have h := hsmall j 0 (Nat.zero_le _) q
    rw [norm_iteratedFDeriv_zero] at h
    have h' := hεle j 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h'
    exact h.trans h'
  have hχ1' : ∀ y, |χ y| ≤ 1 := fun y =>
    abs_le.2 ⟨by linarith [χ.nonneg' y], (χ.le_one : χ y ≤ 1)⟩
  have hBΩ : ∀ Q ∈ Metric.ball ((q₀.1, (0 : ℝ)), q₀.2) R,
      projSX E Q ∈ Metric.closedBall q₀ (2 * R) := fun Q hQ =>
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))
      (projSX_mem_ball hQ)
  refine ⟨m, fun j => (1 / 2 : ℝ) ^ j, fun Q => symPart E (Ginf (projSX E Q) +
      ∑' j, χ (scaleTau E j Q) • (fun y => ψ y • (G (n (m j)) y - Ginf y)) (projSX E Q)),
    tendsto_atTop_mono hm tendsto_id,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    ⟨?_, fun Q _ v w => symPart_symm _ v w, fun Q hQ v hv => ?_⟩, fun j s x hQ => ?_⟩
  · exact (symPart E).contDiff.comp_contDiffOn ((hGinf.1.comp (projSX E).contDiff.contDiffOn
      (fun Q hQ => hK (hBΩ Q hQ))).add hser.contDiffOn)
  · set T := ∑' j, χ (scaleTau E j Q) • (fun y => ψ y • (G (n (m j)) y - Ginf y)) (projSX E Q)
      with hT
    rw [symPart_self, add_apply, add_apply]
    have h1 := hlow _ (hBΩ Q hQ) v
    have h2 : ‖T‖ ≤ 2 * η := norm_interpSeries_le hχ1' hDη Q
    have h3 : |T v v| ≤ ‖T‖ * ‖v‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact T.le_opNorm₂ v v
    have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    have h4 : ‖T‖ * ‖v‖ * ‖v‖ ≤ c / 2 * ‖v‖ ^ 2 :=
      calc ‖T‖ * ‖v‖ * ‖v‖ = ‖T‖ * ‖v‖ ^ 2 := by ring
        _ ≤ 2 * η * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2 hv2.le
        _ ≤ c / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hηc hv2.le
    linarith [abs_le.1 h3, mul_pos (half_pos hc) hv2]
  · beta_reduce
    have hzero : ∀ i ≠ j, χ (scaleTau E i ((s, (1 / 2 : ℝ) ^ j), x)) = 0 := fun i hi =>
      χ.zero_of_le_dist (by rw [hχ2, scaleTau_apply]; exact one_le_dist_scale hi)
    have h4 : χ (scaleTau E j ((s, (1 / 2 : ℝ) ^ j), x)) = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [hχ1, Metric.mem_closedBall, scaleTau_apply]
      change dist ((2 : ℝ) ^ (j + 2) * (1 / 2) ^ j) 4 ≤ 1 / 2
      rw [scale_self, dist_self]
      norm_num
    have hψ1' : ψ (s, x) = 1 := ψ.one_of_mem_closedBall (by
      rw [hψ1]; exact Metric.ball_subset_closedBall (projSX_mem_ball hQ))
    rw [tsum_eq_single j (fun i hi => by rw [hzero i hi, zero_smul]), h4, one_smul]
    simp only [projSX_apply]
    rw [hψ1', one_smul, add_sub_cancel, symPart_of_symm (hsym _ _)]

end RicciFlow.Analysis.Manifold
