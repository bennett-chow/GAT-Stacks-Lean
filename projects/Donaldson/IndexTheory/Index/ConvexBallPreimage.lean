import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linter

/-!
# G1a: small preimages of balls under a `C²` embedding are convex

Let `E` be a finite-dimensional real normed space, `F` a real inner product space, `V ⊆ E` open,
and `ψ : E → F` a `C²` map on `V`, injective on `V`, whose derivative is invertible at every point
of a compact set `K ⊆ V`. Then there is `r₀ > 0` such that for every `x ∈ K` and every
`0 < r ≤ r₀`, the set `{z ∈ V | dist (ψ z) (ψ x) < r}` is convex
(`exists_convex_preimage_ball`).

Proof outline.
* `inner_fderiv_le_inner_fderiv` / `convexOn_norm_sub_sq`: on a convex set `U ∋ x` of diameter
  `≤ 2ρ` on which `Dψ` is `L`-Lipschitz, `‖Dψ‖ ≤ M` and `‖v‖ ≤ β ‖Dψ v‖`, the function
  `z ↦ ‖ψ z - ψ x‖²` is convex as soon as `ρ L β (2 + M β) ≤ 1`: along each segment its derivative
  `2 ⟪ψ - ψ x, Dψ w⟫` is monotone (first-order Taylor estimate plus Lipschitz bound).
* `exists_dist_lt_of_dist_image_lt`: by the inverse function theorem
  (`HasStrictFDerivAt.map_nhds_eq_of_equiv`), injectivity and the Lebesgue number lemma, points
  of `V` whose image is uniformly close to `ψ x` (`x ∈ K`) are close to `x`.
* the uniform constants come from compactness of a closed thickening of `K` and continuity of
  `Dψ`, `D²ψ` and of `ContinuousLinearMap.inverse ∘ Dψ` on `K`.

`exists_convex_preimage_ball_of_leftInvOn` replaces injectivity and invertibility of the
derivative by a left inverse differentiable at the image points of `K` (the shape of a chart
transition of a smooth manifold).
-/

noncomputable section

namespace IndexTheory.Index.ConvexBallPreimage

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Monotonicity of the derivative of `z ↦ ‖ψ z - ψ x‖² / 2` along a direction `w`: if
`q - p = h • w` with `h ≥ 0` and `p, q` lie in a convex set `U ∋ x` of radius `ρ` around `x`
on which the uniform bounds hold, then `⟪ψ p - ψ x, Dψ p w⟫ ≤ ⟪ψ q - ψ x, Dψ q w⟫`. -/
theorem inner_fderiv_le_inner_fderiv {ψ : E → F} {U : Set E} {x p q w : E} {h ρ L M β : ℝ}
    (hU : Convex ℝ U) (hx : x ∈ U) (hp : p ∈ U) (hq : q ∈ U)
    (hρ : ∀ y ∈ U, ‖y - x‖ ≤ ρ) (hd : ∀ y ∈ U, DifferentiableAt ℝ ψ y)
    (hM : ∀ y ∈ U, ‖fderiv ℝ ψ y‖ ≤ M)
    (hL : ∀ y ∈ U, ∀ y' ∈ U, ‖fderiv ℝ ψ y - fderiv ℝ ψ y'‖ ≤ L * ‖y - y'‖)
    (hβ : ∀ y ∈ U, ∀ v, ‖v‖ ≤ β * ‖fderiv ℝ ψ y v‖)
    (hsmall : ρ * L * β * (2 + M * β) ≤ 1) (hL0 : 0 ≤ L) (hβ0 : 0 ≤ β)
    (hh : 0 ≤ h) (hqp : q - p = h • w) :
    ⟪ψ p - ψ x, fderiv ℝ ψ p w⟫ ≤ ⟪ψ q - ψ x, fderiv ℝ ψ q w⟫ := by
  set D := fderiv ℝ ψ with hD_def
  have hρ0 : 0 ≤ ρ := by simpa using hρ x hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  set u := ‖w‖ with hu
  set c := ‖D q w‖ with hc_def
  have hu0 : 0 ≤ u := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have huc : u ≤ β * c := hβ q hq w
  have hqp_norm : ‖q - p‖ = h * u := by rw [hqp, norm_smul, Real.norm_of_nonneg hh]
  set e := ψ q - ψ p - D q (q - p) with he_def
  have he : ‖e‖ ≤ 2 * L * ρ * (h * u) := by
    rw [← hqp_norm]
    refine hU.norm_image_sub_le_of_norm_fderiv_le' hd (fun y hy => ?_) hp hq
    calc ‖D y - D q‖ ≤ L * ‖y - q‖ := hL y hy q hq
      _ ≤ L * (‖y - x‖ + ‖q - x‖) := by
          gcongr
          calc ‖y - q‖ ≤ ‖y - x‖ + ‖x - q‖ := norm_sub_le_norm_sub_add_norm_sub y x q
            _ = ‖y - x‖ + ‖q - x‖ := by rw [norm_sub_rev x q]
      _ ≤ L * (ρ + ρ) := by gcongr <;> [exact hρ y hy; exact hρ q hq]
      _ = 2 * L * ρ := by ring
  have hψp : ‖ψ p - ψ x‖ ≤ M * ρ := by
    calc ‖ψ p - ψ x‖ ≤ M * ‖p - x‖ := hU.norm_image_sub_le_of_norm_fderiv_le hd hM hx hp
      _ ≤ M * ρ := by gcongr; exact hρ p hp
  have hDqp : ‖(D q - D p) w‖ ≤ L * (h * u) * u := by
    calc ‖(D q - D p) w‖ ≤ ‖D q - D p‖ * u := (D q - D p).le_opNorm w
      _ ≤ L * (h * u) * u := by
          gcongr
          rw [← hqp_norm]
          exact hL q hq p hp
  have hdecomp : ψ q - ψ p = h • D q w + e := by
    rw [he_def, hqp, map_smul]
    abel
  have hdiff : ⟪ψ q - ψ x, D q w⟫ - ⟪ψ p - ψ x, D p w⟫
      = h * c ^ 2 + ⟪e, D q w⟫ + ⟪ψ p - ψ x, (D q - D p) w⟫ := by
    have h1 : ψ q - ψ x = (ψ q - ψ p) + (ψ p - ψ x) := by abel
    rw [h1, inner_add_left, hdecomp, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sub_apply, inner_sub_right]
    ring
  have h2 : -(‖e‖ * c) ≤ ⟪e, D q w⟫ := by
    have := abs_real_inner_le_norm e (D q w)
    linarith [neg_abs_le ⟪e, D q w⟫]
  have h3 : -(‖ψ p - ψ x‖ * ‖(D q - D p) w‖) ≤ ⟪ψ p - ψ x, (D q - D p) w⟫ := by
    have := abs_real_inner_le_norm (ψ p - ψ x) ((D q - D p) w)
    linarith [neg_abs_le ⟪ψ p - ψ x, (D q - D p) w⟫]
  have h4 : ‖e‖ * c ≤ 2 * L * ρ * (h * u) * c := mul_le_mul_of_nonneg_right he hc0
  have h5 : ‖ψ p - ψ x‖ * ‖(D q - D p) w‖ ≤ M * ρ * (L * (h * u) * u) :=
    mul_le_mul hψp hDqp (norm_nonneg _) (by positivity)
  have key : 2 * L * ρ * u * c + M * ρ * L * u * u ≤ c ^ 2 := by
    have k1 : 2 * L * ρ * u * c ≤ 2 * L * ρ * β * c ^ 2 := by
      have := mul_le_mul_of_nonneg_left huc (by positivity : 0 ≤ 2 * L * ρ * c)
      nlinarith
    have k2 : M * ρ * L * u * u ≤ M * ρ * L * β ^ 2 * c ^ 2 := by
      have h6 : u * u ≤ (β * c) * (β * c) := mul_le_mul huc huc hu0 (by positivity)
      have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ M * ρ * L)
      nlinarith
    have k3 : (2 * L * ρ * β + M * ρ * L * β ^ 2) * c ^ 2 ≤ 1 * c ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    nlinarith
  have hfin : 0 ≤ ⟪ψ q - ψ x, D q w⟫ - ⟪ψ p - ψ x, D p w⟫ := by
    rw [hdiff]
    have := mul_le_mul_of_nonneg_left key hh
    nlinarith
  linarith

/-- Convexity of `z ↦ ‖ψ z - ψ x‖²` on a small convex set around `x`, under uniform first-order
bounds and a Lipschitz bound on `Dψ`. -/
theorem convexOn_norm_sub_sq {ψ : E → F} {U : Set E} {x : E} {ρ L M β : ℝ}
    (hU : Convex ℝ U) (hx : x ∈ U) (hρ : ∀ y ∈ U, ‖y - x‖ ≤ ρ)
    (hd : ∀ y ∈ U, DifferentiableAt ℝ ψ y) (hM : ∀ y ∈ U, ‖fderiv ℝ ψ y‖ ≤ M)
    (hL : ∀ y ∈ U, ∀ y' ∈ U, ‖fderiv ℝ ψ y - fderiv ℝ ψ y'‖ ≤ L * ‖y - y'‖)
    (hβ : ∀ y ∈ U, ∀ v, ‖v‖ ≤ β * ‖fderiv ℝ ψ y v‖)
    (hsmall : ρ * L * β * (2 + M * β) ≤ 1) (hL0 : 0 ≤ L) (hβ0 : 0 ≤ β) :
    ConvexOn ℝ U (fun z => ‖ψ z - ψ x‖ ^ 2) := by
  refine ⟨hU, fun a ha b hb s t hs ht hst => ?_⟩
  set w := b - a with hw
  let γ : ℝ → E := fun τ => a + τ • w
  have hγU : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U := fun τ hτ => hU.add_smul_sub_mem ha hb hτ
  let φ : ℝ → ℝ := fun τ => ‖ψ (γ τ) - ψ x‖ ^ 2
  let φ' : ℝ → ℝ := fun τ => 2 * ⟪ψ (γ τ) - ψ x, fderiv ℝ ψ (γ τ) w⟫
  have hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    have hγ : HasDerivAt γ w τ := by
      simpa [γ] using ((hasDerivAt_id τ).smul_const w).const_add a
    exact (((hd _ (hγU τ hτ)).hasFDerivAt.comp_hasDerivAt τ hγ).sub_const (ψ x)).norm_sq
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ => (hφ τ (Ioo_subset_Icc_self hτ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro σ hσ τ hτ hστ
      rw [(hφ σ (Ioo_subset_Icc_self hσ)).deriv, (hφ τ (Ioo_subset_Icc_self hτ)).deriv]
      have := inner_fderiv_le_inner_fderiv (w := w) hU hx (hγU σ (Ioo_subset_Icc_self hσ))
        (hγU τ (Ioo_subset_Icc_self hτ)) hρ hd hM hL hβ hsmall hL0 hβ0 (sub_nonneg.2 hστ)
        (by simp only [γ]; rw [sub_smul]; abel)
      simp only [φ']
      linarith
  have hmain := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hs ht hst
  have e1 : s • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  have e2 : s • a + t • b = γ t := by
    simp only [γ, hw]
    rw [eq_sub_of_add_eq hst, sub_smul, one_smul, smul_sub]
    abel
  have e3 : γ 0 = a := by simp [γ]
  have e4 : γ 1 = b := by simp [γ, hw]
  rw [e1] at hmain
  simp only [φ, e3, e4] at hmain
  simp only [e2]
  exact hmain

/-- Uniform localization: if `ψ` is injective on the open set `V` and has an invertible strict
derivative at every point of the compact set `K ⊆ V`, then points of `V` whose images are close
enough to `ψ x` (`x ∈ K`) are uniformly close to `x`. -/
theorem exists_dist_lt_of_dist_image_lt [CompleteSpace E] {ψ : E → F} {V K : Set E}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hinj : InjOn ψ V)
    (hstrict : ∀ y ∈ K, ∃ A : E ≃L[ℝ] F, HasStrictFDerivAt ψ (A : E →L[ℝ] F) y)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ x ∈ K, ∀ z ∈ V, dist (ψ z) (ψ x) < r → dist z x < ρ := by
  have hcont : ContinuousOn ψ K := fun y hy =>
    (hstrict y hy).choose_spec.continuousAt.continuousWithinAt
  have hnhds : ∀ y ∈ K, ψ '' (V ∩ ball y (ρ / 2)) ∈ 𝓝 (ψ y) := by
    intro y hy
    obtain ⟨A, hA⟩ := hstrict y hy
    rw [← hA.map_nhds_eq_of_equiv]
    exact image_mem_map (inter_mem (hV.mem_nhds (hKV hy)) (ball_mem_nhds y (half_pos hρ)))
  let c : K → Set F := fun y => interior (ψ '' (V ∩ ball (y : E) (ρ / 2)))
  have hcover : ψ '' K ⊆ ⋃ i, c i := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hnhds y hy)⟩
  obtain ⟨r, hr, hrc⟩ := lebesgue_number_lemma_of_metric (hK.image_of_continuousOn hcont)
    (fun _ => isOpen_interior) hcover
  refine ⟨r, hr, fun x hx z hz hzx => ?_⟩
  obtain ⟨⟨y, hy⟩, hball⟩ := hrc (ψ x) (mem_image_of_mem ψ hx)
  have key : ∀ z' ∈ V, ψ z' ∈ ball (ψ x) r → dist z' y < ρ / 2 := by
    intro z' hz' hmem
    obtain ⟨w, ⟨hwV, hwball⟩, hw⟩ := interior_subset (hball hmem)
    rw [← hinj hwV hz' hw]
    exact hwball
  have h1 := key z hz (mem_ball.2 hzx)
  have h2 := key x (hKV hx) (mem_ball_self hr)
  calc dist z x ≤ dist z y + dist x y := dist_triangle_right z x y
    _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
    _ = ρ := add_halves ρ

/-- **Convexity of small preimages of balls.** Let `ψ` be `C²` and injective on the open set `V`,
with invertible derivative at every point of the compact set `K ⊆ V`. Then there is `r₀ > 0` such
that for all `x ∈ K` and `0 < r ≤ r₀`, the set `{z ∈ V | dist (ψ z) (ψ x) < r}` is convex. -/
theorem exists_convex_preimage_ball [FiniteDimensional ℝ E] {ψ : E → F} {V K : Set E}
    (hV : IsOpen V) (hψ : ContDiffOn ℝ 2 ψ V) (hinj : InjOn ψ V)
    (hinv : ∀ z ∈ K, (fderiv ℝ ψ z).IsInvertible) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ r₀ > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → Convex ℝ {z ∈ V | dist (ψ z) (ψ x) < r} := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hN : IsCompact (cthickening δ K) := hK.cthickening
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ ψ) V := hψ.fderiv_of_isOpen hV (by norm_num)
  have hD1 : ContinuousOn (fderiv ℝ ψ) V := hC1.continuousOn
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) V :=
    hC1.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨M₀, hM₀⟩ := hN.exists_bound_of_continuousOn (hD1.mono hδV)
  obtain ⟨L₀, hL₀⟩ := hN.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ ψ)) (hD2.mono hδV)
  have hinvc : ContinuousOn (fun z => (fderiv ℝ ψ z).inverse) K := fun z hz =>
    (((hinv z hz).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (hD1.continuousAt (hV.mem_nhds (hKV hz)))).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hinvc
  set M := max M₀ 1 with hM_def
  set L := max L₀ 1 with hL_def
  set B := max B₀ 1 with hB_def
  have hM1 : 1 ≤ M := le_max_right _ _
  have hL1 : 1 ≤ L := le_max_right _ _
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBK : ∀ z ∈ K, ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ ψ z v‖ := by
    intro z hz v
    obtain ⟨A, hA⟩ := hinv z hz
    have hAinv : (fderiv ℝ ψ z).inverse = (A.symm : F →L[ℝ] E) := by
      rw [← hA, ContinuousLinearMap.inverse_equiv]
    have hAv : fderiv ℝ ψ z v = A v := by rw [← hA]; rfl
    calc ‖v‖ = ‖(A.symm : F →L[ℝ] E) (A v)‖ := by simp
      _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖fderiv ℝ ψ z v‖ := by
          rw [hAv]
          gcongr
          rw [← hAinv]
          exact (hB₀ z hz).trans (le_max_left _ _)
  set β := 2 * B with hβ_def
  set X := L * β * (2 + M * β) with hX_def
  have hX : 0 < X := by positivity
  set ρ := min δ (1 / X) with hρ_def
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  have hsmall : ρ * L * β * (2 + M * β) ≤ 1 := by
    have : ρ ≤ 1 / X := min_le_right _ _
    calc ρ * L * β * (2 + M * β) = ρ * X := by rw [hX_def]; ring
      _ ≤ 1 / X * X := by gcongr
      _ = 1 := by field_simp
  have hstrict : ∀ y ∈ K, ∃ A : E ≃L[ℝ] F, HasStrictFDerivAt ψ (A : E →L[ℝ] F) y := by
    intro y hy
    obtain ⟨A, hA⟩ := hinv y hy
    exact ⟨A, hA ▸ (hψ.contDiffAt (hV.mem_nhds (hKV hy))).hasStrictFDerivAt (by norm_num)⟩
  obtain ⟨r₀, hr₀, hloc⟩ := exists_dist_lt_of_dist_image_lt hV hK hKV hinj hstrict hρ
  refine ⟨r₀, hr₀, fun x hx r hr hrr₀ => ?_⟩
  have hUN : ball x ρ ⊆ cthickening δ K :=
    (ball_subset_ball (min_le_left _ _)).trans
      (ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ))
  have hUV : ball x ρ ⊆ V := hUN.trans hδV
  have hd : ∀ y ∈ ball x ρ, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (hV.mem_nhds (hUV hy))).differentiableAt (by norm_num)
  have hM : ∀ y ∈ ball x ρ, ‖fderiv ℝ ψ y‖ ≤ M := fun y hy =>
    (hM₀ y (hUN hy)).trans (le_max_left _ _)
  have hL : ∀ y ∈ ball x ρ, ∀ y' ∈ ball x ρ,
      ‖fderiv ℝ ψ y - fderiv ℝ ψ y'‖ ≤ L * ‖y - y'‖ := fun y hy y' hy' =>
    (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hC1.contDiffAt (hV.mem_nhds (hUV hz))).differentiableAt (by norm_num))
      (fun z hz => (hL₀ z (hUN hz)).trans (le_max_left _ _)) hy' hy
  have hβ : ∀ y ∈ ball x ρ, ∀ v, ‖v‖ ≤ β * ‖fderiv ℝ ψ y v‖ := by
    intro y hy v
    have h1 := hBK x hx v
    have h2 : ‖fderiv ℝ ψ x v‖ ≤ ‖fderiv ℝ ψ y v‖ + L * ρ * ‖v‖ := by
      calc ‖fderiv ℝ ψ x v‖ = ‖fderiv ℝ ψ y v + (fderiv ℝ ψ x - fderiv ℝ ψ y) v‖ := by
              rw [sub_apply, add_sub_cancel]
        _ ≤ ‖fderiv ℝ ψ y v‖ + ‖(fderiv ℝ ψ x - fderiv ℝ ψ y) v‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ ψ y v‖ + L * ρ * ‖v‖ := by
            gcongr
            calc ‖(fderiv ℝ ψ x - fderiv ℝ ψ y) v‖
                  ≤ ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ L * ρ * ‖v‖ := by
                  gcongr
                  calc ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ L * ‖x - y‖ :=
                        hL x (mem_ball_self hρ) y hy
                    _ ≤ L * ρ := by
                        gcongr
                        rw [← dist_eq_norm, dist_comm]
                        exact (mem_ball.1 hy).le
    have h3 : B * (L * ρ) ≤ 1 / 2 := by
      have : 0 ≤ M * β := by positivity
      nlinarith
    have h4 : 0 ≤ ‖v‖ := norm_nonneg _
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ B)
    nlinarith
  have hconv := convexOn_norm_sub_sq (convex_ball x ρ) (mem_ball_self hρ)
    (fun y hy => (mem_ball_iff_norm.1 hy).le) hd hM hL hβ hsmall (by positivity) (by positivity)
  convert hconv.convex_lt (r ^ 2) using 1
  ext z
  constructor
  · rintro ⟨hzV, hz⟩
    refine ⟨mem_ball.2 (hloc x hx z hzV (hz.trans_le hrr₀)), ?_⟩
    rw [← dist_eq_norm]
    exact pow_lt_pow_left₀ hz dist_nonneg two_ne_zero
  · rintro ⟨hzU, hz⟩
    refine ⟨hUV hzU, ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hz

/-- A map with a left inverse differentiable at `ψ z` (on a neighbourhood of `z`) has invertible
derivative at `z`, in finite dimension. -/
theorem isInvertible_fderiv_of_leftInvOn [FiniteDimensional ℝ F] {ψ φ : F → F} {V : Set F}
    {z : F} (hV : V ∈ 𝓝 z) (hleft : LeftInvOn φ ψ V) (hψ : DifferentiableAt ℝ ψ z)
    (hφ : DifferentiableAt ℝ φ (ψ z)) : (fderiv ℝ ψ z).IsInvertible := by
  have hcomp : (fderiv ℝ φ (ψ z)).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ F := by
    have h1 : HasFDerivAt (φ ∘ ψ) ((fderiv ℝ φ (ψ z)).comp (fderiv ℝ ψ z)) z :=
      hφ.hasFDerivAt.comp z hψ.hasFDerivAt
    have h2 : HasFDerivAt (φ ∘ ψ) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (Filter.eventually_of_mem hV fun y hy => hleft hy)
    exact h1.unique h2
  have hinj : Function.Injective (fderiv ℝ ψ z) := by
    intro v w hvw
    have := congrArg (fderiv ℝ φ (ψ z)) hvw
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at this
  let e : F ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ z : F →ₗ[ℝ] F) hinj
  exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩

/-- **Chart-transition form.** If `ψ` is `C²` on the open set `V` and has a left inverse `φ` on `V`
which is differentiable at `ψ z` for every `z` in the compact set `K ⊆ V`, then small preimages
of balls centred at images of points of `K` are convex. -/
theorem exists_convex_preimage_ball_of_leftInvOn [FiniteDimensional ℝ F] {ψ φ : F → F}
    {V K : Set F} (hV : IsOpen V) (hψ : ContDiffOn ℝ 2 ψ V) (hleft : LeftInvOn φ ψ V)
    (hφ : ∀ z ∈ K, DifferentiableAt ℝ φ (ψ z)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ r₀ > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → Convex ℝ {z ∈ V | dist (ψ z) (ψ x) < r} :=
  exists_convex_preimage_ball hV hψ hleft.injOn
    (fun z hz => isInvertible_fderiv_of_leftInvOn (hV.mem_nhds (hKV hz)) hleft
      ((hψ.contDiffAt (hV.mem_nhds (hKV hz))).differentiableAt (by norm_num)) (hφ z hz))
    hK hKV

/-- Sanity check (`ψ = id`): for `K ⊆ V` compact and `V` open, small balls around points of `K`
intersected with `V` are convex. -/
theorem exists_convex_inter_ball [FiniteDimensional ℝ F] {V K : Set F} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ r₀ > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r₀ → Convex ℝ (V ∩ ball x r) := by
  obtain ⟨r₀, hr₀, h⟩ := exists_convex_preimage_ball (ψ := id) hV contDiffOn_id (injOn_id V)
    (fun z _ => by rw [fderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩) hK hKV
  exact ⟨r₀, hr₀, fun x hx r hr hrr₀ => h x hx r hr hrr₀⟩

end IndexTheory.Index.ConvexBallPreimage

#lint- only unusedArguments simpNF checkType synTaut
