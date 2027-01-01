/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE2

/-! # Child (E2′): Euclidean derivative bounds of order `≥ 2`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7295. The statement is `WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement`
(`WeakBckwdsDevChartsDevelopChildrenProofE2.lean`).

Write `G = DF`, `A = G(z₀)`, `g_{a,c}(z) = ⟨G(z) a, G(z) c⟩`. Pointwise
`g_{a,c} = ⟨A c, G a⟩ + ⟨A a, G c⟩ - ⟨A a, A c⟩ + ⟨(G - A) a, (G - A) c⟩`, so at `z₀`
`Dʳ g_{a,c} = ⟨A c, DʳG · a⟩ + ⟨A a, DʳG · c⟩ + Dʳ Q`, where Leibniz bounds `Dʳ Q` by the
orders `1, …, r - 1` of `G` (`quad_bound`), since `G - A` vanishes at `z₀`. The tensor
`DʳG(w, b) a` is symmetric in `(b, a)` (`sym`), so Koszul's formula recovers
`⟨A c, DʳG(w, b) a⟩` from three values of the symmetrised expression, and `|A y| ≥ μ |y|`
bounds `DʳG` (`koszul_bound`, `dual_bound`). Induction on the order closes the proof.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace WbdHigherDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A natural order of smoothness is below `∞`. -/
theorem nat_le_infty (r : ℕ) : (r : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

/-- **A directional derivative of an operator-valued map.** -/
theorem norm_iteratedFDeriv_apply_le {G : E → E →L[ℝ] E} {x : E} {i : ℕ}
    (hG : ContDiffAt ℝ i G x) (v : E) :
    ‖iteratedFDeriv ℝ i (fun y => G y v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ i G x‖ := by
  have hc := (ContinuousLinearMap.apply ℝ E v).iteratedFDeriv_comp_left hG le_rfl
  have hfun : (fun y => G y v) = (ContinuousLinearMap.apply ℝ E v) ∘ G := rfl
  rw [hfun, hc]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  gcongr
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact L.le_opNorm v

/-- **Slices.** The `z`-derivatives of `f(z, a, c)` are bounded by the full derivatives. -/
theorem slice_le {f : E × E × E → ℝ} {z a c : E} {r : ℕ} (hf : ContDiffAt ℝ r f (z, a, c)) :
    ‖iteratedFDeriv ℝ r (fun x => f (x, a, c)) z‖ ≤ ‖iteratedFDeriv ℝ r f (z, a, c)‖ := by
  let Λ : E →L[ℝ] E × E × E := ContinuousLinearMap.inl ℝ E (E × E)
  let p : E × E × E := (0, a, c)
  have hΛ : ∀ x, Λ x + p = (x, a, c) := fun x => by simp [Λ, p]
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOu, hO, hzO⟩ := mem_nhds_iff.1 hu
  let s : Set (E × E × E) := (fun q => q + p) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ r (fun q => f (q + p)) s :=
    (hfu.mono hOu).comp ((contDiff_id.add contDiff_const).contDiffOn) fun q hq => hq
  have hΛs : IsOpen (Λ ⁻¹' s) := hs.preimage Λ.continuous
  have hz : Λ z ∈ s := by
    change Λ z + p ∈ O
    rw [hΛ]
    exact hzO
  have hcomp := Λ.iteratedFDerivWithin_comp_right hf' hs.uniqueDiffOn hΛs.uniqueDiffOn hz
    (i := r) le_rfl
  rw [iteratedFDerivWithin_of_isOpen r hΛs hz, iteratedFDerivWithin_of_isOpen r hs hz]
    at hcomp
  have hfun : (fun x => f (x, a, c)) = (fun q => f (q + p)) ∘ Λ := by
    funext x
    simp only [Function.comp_apply, hΛ]
  rw [hfun, hcomp, iteratedFDeriv_comp_add_right, hΛ]
  calc ‖(iteratedFDeriv ℝ r f (z, a, c)).compContinuousLinearMap fun _ => Λ‖
      ≤ ‖iteratedFDeriv ℝ r f (z, a, c)‖ * ∏ _i : Fin r, ‖Λ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r f (z, a, c)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E (E × E))
    _ = ‖iteratedFDeriv ℝ r f (z, a, c)‖ := mul_one _

/-- The coefficient map is smooth wherever the map is. -/
theorem coord_contDiffAt {F : E → E} {z a c : E} (hF : ContDiffAt ℝ ∞ F z) (r : ℕ) :
    ContDiffAt ℝ r (fun q : E × E × E => inner ℝ (fderiv ℝ F q.1 q.2.1) (fderiv ℝ F q.1 q.2.2))
      (z, a, c) := by
  have hG : ContDiffAt ℝ r (fderiv ℝ F) z :=
    hF.fderiv_right (by exact_mod_cast nat_le_infty (r + 1))
  have hG' : ContDiffAt ℝ r (fun q : E × E × E => fderiv ℝ F q.1) (z, a, c) :=
    hG.comp (z, a, c) contDiffAt_fst
  have h1 : ContDiffAt ℝ r (fun q : E × E × E => fderiv ℝ F q.1 q.2.1) (z, a, c) :=
    hG'.clm_apply (contDiffAt_fst.comp _ contDiffAt_snd)
  have h2 : ContDiffAt ℝ r (fun q : E × E × E => fderiv ℝ F q.1 q.2.2) (z, a, c) :=
    hG'.clm_apply (contDiffAt_snd.comp _ contDiffAt_snd)
  exact h1.inner ℝ h2

/-- **Symmetry.** `D^k (D² F)(z₀)(w) b a` is symmetric in `(b, a)`. -/
theorem sym {F : E → E} {z0 : E} (hF : ContDiffAt ℝ ∞ F z0) (k : ℕ) (w : Fin k → E)
    (x y : E) :
    iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ F)) z0 w x y =
      iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ F)) z0 w y x := by
  let e := (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv
  have hev : ∀ᶠ z in 𝓝 z0, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) F z :=
    (hF.of_le (nat_le_infty 2)).eventually (by simp)
  have heq : fderiv ℝ (fderiv ℝ F) =ᶠ[𝓝 z0] e ∘ fderiv ℝ (fderiv ℝ F) := by
    filter_upwards [hev] with z hz
    ext u v
    simp only [Function.comp_apply, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.coe_flipₗᵢ, ContinuousLinearMap.flip_apply]
    exact hz.isSymmSndFDerivAt (by simp) u v
  have h1 := (heq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left] at h1
  calc iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ F)) z0 w x y
      = (e.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ F)) z0)) w x y := by rw [← h1]
    _ = _ := by simp [e]

/-- **Expansion.** `Dʳ g_{a,c} = ⟨A c, DʳG · a⟩ + ⟨A a, DʳG · c⟩ + Dʳ Q` at `z₀`, `r ≠ 0`. -/
theorem expand {F : E → E} {z0 : E} (hF : ContDiffAt ℝ ∞ F z0) {r : ℕ} (hr : r ≠ 0)
    (a c : E) (m : Fin r → E) :
    iteratedFDeriv ℝ r (fun q => inner ℝ (fderiv ℝ F q a) (fderiv ℝ F q c)) z0 m =
      inner ℝ (fderiv ℝ F z0 c) (iteratedFDeriv ℝ r (fderiv ℝ F) z0 m a) +
      inner ℝ (fderiv ℝ F z0 a) (iteratedFDeriv ℝ r (fderiv ℝ F) z0 m c) +
      iteratedFDeriv ℝ r (fun q => inner ℝ (fderiv ℝ F q a - fderiv ℝ F z0 a)
        (fderiv ℝ F q c - fderiv ℝ F z0 c)) z0 m := by
  have hG : ContDiffAt ℝ r (fderiv ℝ F) z0 :=
    hF.fderiv_right (by exact_mod_cast nat_le_infty (r + 1))
  let L1 : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ (fderiv ℝ F z0 c)).comp (ContinuousLinearMap.apply ℝ E a)
  let L2 : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (innerSL ℝ (fderiv ℝ F z0 a)).comp (ContinuousLinearMap.apply ℝ E c)
  let κ : ℝ := inner ℝ (fderiv ℝ F z0 a) (fderiv ℝ F z0 c)
  have hL1 : ContDiffAt ℝ r (L1 ∘ fderiv ℝ F) z0 := L1.contDiff.contDiffAt.comp z0 hG
  have hL2 : ContDiffAt ℝ r (L2 ∘ fderiv ℝ F) z0 := L2.contDiff.contDiffAt.comp z0 hG
  have h12 : ContDiffAt ℝ r ((L1 ∘ fderiv ℝ F) + (L2 ∘ fderiv ℝ F)) z0 := hL1.add hL2
  have h123 : ContDiffAt ℝ r ((L1 ∘ fderiv ℝ F) + (L2 ∘ fderiv ℝ F) - fun _ => κ) z0 :=
    h12.sub contDiffAt_const
  have hGa : ContDiffAt ℝ r (fun q => fderiv ℝ F q a) z0 := hG.clm_apply contDiffAt_const
  have hGc : ContDiffAt ℝ r (fun q => fderiv ℝ F q c) z0 := hG.clm_apply contDiffAt_const
  have hQ : ContDiffAt ℝ r (fun q => inner ℝ (fderiv ℝ F q a - fderiv ℝ F z0 a)
      (fderiv ℝ F q c - fderiv ℝ F z0 c)) z0 :=
    (hGa.sub contDiffAt_const).inner ℝ (hGc.sub contDiffAt_const)
  have hfun : (fun q => inner ℝ (fderiv ℝ F q a) (fderiv ℝ F q c)) =
      ((L1 ∘ fderiv ℝ F) + (L2 ∘ fderiv ℝ F) - fun _ => κ) +
        fun q => inner ℝ (fderiv ℝ F q a - fderiv ℝ F z0 a)
          (fderiv ℝ F q c - fderiv ℝ F z0 c) := by
    funext q
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, L1, L2, κ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      inner_sub_left, inner_sub_right]
    linear_combination -(real_inner_comm (fderiv ℝ F q a) (fderiv ℝ F z0 c))
  rw [hfun, iteratedFDeriv_add_apply h123 hQ, iteratedFDeriv_sub_apply h12 contDiffAt_const,
    iteratedFDeriv_add_apply hL1 hL2, iteratedFDeriv_const_of_ne hr,
    L1.iteratedFDeriv_comp_left hG le_rfl, L2.iteratedFDeriv_comp_left hG le_rfl]
  simp only [add_apply, Pi.zero_apply, sub_zero,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, L1, L2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]

/-- **The quadratic remainder.** Its `r`-th derivative at `z₀` only sees orders `1, …, r - 1`
of `G = DF`, because `G - G(z₀)` vanishes at `z₀`. -/
theorem quad_bound {F : E → E} {z0 : E} (hF : ContDiffAt ℝ ∞ F z0) (r : ℕ) {a c : E}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hlow : ∀ i, 1 ≤ i → i < r → ‖iteratedFDeriv ℝ i (fderiv ℝ F) z0‖ ≤ Cl) :
    ‖iteratedFDeriv ℝ r (fun q => inner ℝ (fderiv ℝ F q a - fderiv ℝ F z0 a)
      (fderiv ℝ F q c - fderiv ℝ F z0 c)) z0‖ ≤ 2 ^ r * Cl ^ 2 := by
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn (m := ((r + 1 : ℕ) : WithTop ℕ∞)) (nat_le_infty _)
    (by simp)
  have hs : IsOpen (interior u) := isOpen_interior
  have hz : z0 ∈ interior u := mem_interior_iff_mem_nhds.2 hu
  have hGs : ContDiffOn ℝ r (fderiv ℝ F) (interior u) :=
    (hFu.mono interior_subset).fderiv_of_isOpen hs (by exact_mod_cast le_rfl)
  have hψ : ∀ v : E, ContDiffOn ℝ r (fun q => fderiv ℝ F q v - fderiv ℝ F z0 v) (interior u) :=
    fun v => (hGs.clm_apply contDiffOn_const).sub contDiffOn_const
  have e1 : ∀ (f : E → E) (i : ℕ), iteratedFDerivWithin ℝ i f (interior u) z0 =
      iteratedFDeriv ℝ i f z0 := fun f i => iteratedFDerivWithin_of_isOpen i hs hz
  have hψ0 : ∀ v : E,
      ‖iteratedFDeriv ℝ 0 (fun q => fderiv ℝ F q v - fderiv ℝ F z0 v) z0‖ = 0 := by
    intro v
    simp [norm_iteratedFDeriv_zero]
  have hψi : ∀ v : E, ‖v‖ ≤ 1 → ∀ i, 1 ≤ i → i < r →
      ‖iteratedFDeriv ℝ i (fun q => fderiv ℝ F q v - fderiv ℝ F z0 v) z0‖ ≤ Cl := by
    intro v hv i hi1 hir
    have hG : ContDiffAt ℝ i (fderiv ℝ F) z0 :=
      hF.fderiv_right (by exact_mod_cast nat_le_infty (i + 1))
    have hGv : ContDiffAt ℝ i (fun q => fderiv ℝ F q v) z0 := hG.clm_apply contDiffAt_const
    have hsub : (fun q => fderiv ℝ F q v - fderiv ℝ F z0 v) =
        (fun q => fderiv ℝ F q v) - fun _ => fderiv ℝ F z0 v := rfl
    rw [hsub, iteratedFDeriv_sub_apply hGv contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]
    refine (norm_iteratedFDeriv_apply_le hG v).trans ?_
    calc ‖v‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ F) z0‖ ≤ 1 * Cl :=
          mul_le_mul hv (hlow i hi1 hir) (norm_nonneg _) zero_le_one
      _ = Cl := one_mul _
  have hB := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hψ a) (hψ c) hs.uniqueDiffOn hz (n := r) le_rfl (norm_innerSL_le ℝ)
  rw [← iteratedFDerivWithin_of_isOpen r hs hz]
  refine hB.trans ((Finset.sum_le_sum (g := fun i => (r.choose i : ℝ) * Cl ^ 2)
    fun i hi => ?_).trans_eq ?_)
  · try dsimp only
    rw [e1, e1]
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) ≤ r.choose i := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hψ0 a, mul_zero, zero_mul]
      positivity
    rcases Nat.eq_or_lt_of_le hi' with rfl | hir
    · rw [Nat.sub_self, hψ0 c, mul_zero]
      positivity
    · have h1 := hψi a ha i hi0 hir
      have h2 := hψi c hc (r - i) (by omega) (by omega)
      calc (r.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q => fderiv ℝ F q a - fderiv ℝ F z0 a) z0‖ *
            ‖iteratedFDeriv ℝ (r - i) (fun q => fderiv ℝ F q c - fderiv ℝ F z0 c) z0‖
          ≤ (r.choose i : ℝ) * Cl * Cl :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hch) h2 (norm_nonneg _)
              (mul_nonneg hch hCl)
        _ = (r.choose i : ℝ) * Cl ^ 2 := by ring
  · rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose r

variable [FiniteDimensional ℝ E]

/-- **Duality.** If `|A y| ≥ μ |y|` and `|⟨A c, X⟩| ≤ M` on the unit ball, then `|X| ≤ M / μ`. -/
theorem dual_bound {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ) (hA : ∀ y, μ * ‖y‖ ≤ ‖A y‖)
    {X : E} {M : ℝ} (hX : ∀ c : E, ‖c‖ ≤ 1 → |inner ℝ (A c) X| ≤ M) : ‖X‖ ≤ M / μ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hX 0 (by simp))
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy' : A y = 0 := hy
    have h := hA y
    rw [hy', norm_zero] at h
    have h0 : ‖y‖ ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact h) hμ
    exact norm_le_zero_iff.1 h0
  obtain ⟨c0, hc0⟩ := (LinearMap.injective_iff_surjective.1 hinj) X
  have hc0' : A c0 = X := hc0
  rcases eq_or_ne c0 0 with rfl | hne
  · rw [map_zero] at hc0'
    rw [← hc0', norm_zero]
    exact div_nonneg hM hμ.le
  have hn : 0 < ‖c0‖ := norm_pos_iff.2 hne
  have hu : ‖‖c0‖⁻¹ • c0‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := hX _ hu
  rw [map_smul, real_inner_smul_left, hc0', real_inner_self_eq_norm_sq] at h1
  have h2 : ‖X‖ ^ 2 ≤ ‖c0‖ * M := by
    have := (le_abs_self _).trans h1
    rwa [inv_mul_le_iff₀ hn] at this
  have h3 : μ * ‖c0‖ ≤ ‖X‖ := hc0' ▸ hA c0
  rw [le_div_iff₀ hμ]
  rcases eq_or_lt_of_le (norm_nonneg X) with h0 | hpos
  · rw [← h0, zero_mul]
    exact hM
  · have h4 : ‖X‖ * (‖X‖ * μ) ≤ ‖X‖ * M := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hμ.le, mul_le_mul_of_nonneg_right h3 hM]
    exact le_of_mul_le_mul_left h4 hpos

/-- **Koszul.** A tensor symmetric in its last two slots is bounded by its symmetrisation
against an injective `A`. -/
theorem koszul_bound {k : ℕ} (A : E →L[ℝ] E)
    (Bm : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] E))
    (hsym : ∀ w x y, Bm w x y = Bm w y x) {μ : ℝ} (hμ : 0 < μ)
    (hA : ∀ y, μ * ‖y‖ ≤ ‖A y‖) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ w x y v, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖v‖ ≤ 1 →
      |inner ℝ (A v) (Bm w x y) + inner ℝ (A y) (Bm w x v)| ≤ M * ∏ i, ‖w i‖) :
    ‖Bm‖ ≤ 3 * M / (2 * μ) := by
  have hK0 : 0 ≤ 3 * M / (2 * μ) := div_nonneg (by linarith) (by linarith)
  have hT : ∀ w (a b c : E), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      |inner ℝ (A c) (Bm w b a)| ≤ 3 / 2 * (M * ∏ i, ‖w i‖) := by
    intro w a b c ha hb hc
    have e1 := hS w b a c hb ha hc
    have e2 := hS w a b c ha hb hc
    have e3 := hS w c b a hc hb ha
    rw [hsym w a b] at e2
    rw [hsym w c b, hsym w c a] at e3
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hX : ∀ w (a b : E), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖Bm w b a‖ ≤ 3 * M / (2 * μ) * ∏ i, ‖w i‖ := by
    intro w a b ha hb
    have h := dual_bound hμ hA (X := Bm w b a) (M := 3 / 2 * (M * ∏ i, ‖w i‖))
      fun c hc => hT w a b c ha hb hc
    calc ‖Bm w b a‖ ≤ 3 / 2 * (M * ∏ i, ‖w i‖) / μ := h
      _ = 3 * M / (2 * μ) * ∏ i, ‖w i‖ := by ring
  refine ContinuousMultilinearMap.opNorm_le_bound hK0 fun w => ?_
  have hKP : 0 ≤ 3 * M / (2 * μ) * ∏ i, ‖w i‖ :=
    mul_nonneg hK0 (Finset.prod_nonneg fun i _ => norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hKP fun b hb => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hKP fun a ha => ?_
  exact hX w a b ha.le hb.le

/-- **One step of the induction.** Order `k + 2` of `F` at `z₀` from order `k + 1` of the
coefficients and orders `2, …, k + 1` of `F`. -/
theorem core {F : E → E} {z0 : E} (hF : ContDiffAt ℝ ∞ F z0) (k : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hA : ∀ y, μ * ‖y‖ ≤ ‖fderiv ℝ F z0 y‖) {Cg Cl : ℝ} (hCl : 0 ≤ Cl)
    (hg : ∀ a c : E, ‖a‖ ≤ 1 → ‖c‖ ≤ 1 → ‖iteratedFDeriv ℝ (k + 1)
      (fun q => inner ℝ (fderiv ℝ F q a) (fderiv ℝ F q c)) z0‖ ≤ Cg)
    (hlow : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (fderiv ℝ F) z0‖ ≤ Cl) :
    ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) z0‖ ≤
      3 * (Cg + 2 ^ (k + 1) * Cl ^ 2) / (2 * μ) := by
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans (hg 0 0 (by simp) (by simp))
  have hM : 0 ≤ Cg + 2 ^ (k + 1) * Cl ^ 2 := add_nonneg hCg (by positivity)
  have hsplit : ∀ m : Fin (k + 1) → E, iteratedFDeriv ℝ (k + 1) (fderiv ℝ F) z0 m =
      iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ F)) z0 (Fin.init m) (m (Fin.last k)) :=
    fun m => iteratedFDeriv_succ_apply_right m
  rw [← norm_iteratedFDeriv_fderiv]
  refine koszul_bound (fderiv ℝ F z0) _ (sym hF k) hμ hA hM fun w x y v hx hy hv => ?_
  have he := expand hF (r := k + 1) (Nat.succ_ne_zero k) y v (Fin.snoc w x)
  rw [hsplit, Fin.init_snoc, Fin.snoc_last] at he
  have hP0 : 0 ≤ ∏ i, ‖(Fin.snoc w x : Fin (k + 1) → E) i‖ :=
    Finset.prod_nonneg fun i _ => norm_nonneg _
  have hPw : ∏ i, ‖(Fin.snoc w x : Fin (k + 1) → E) i‖ ≤ ∏ i, ‖w i‖ := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => norm_nonneg _) hx
  have hb1 : |iteratedFDeriv ℝ (k + 1) (fun q => inner ℝ (fderiv ℝ F q y) (fderiv ℝ F q v)) z0
      (Fin.snoc w x)| ≤ Cg * ∏ i, ‖(Fin.snoc w x : Fin (k + 1) → E) i‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg y v hy hv) hP0)
  have hb2 : |iteratedFDeriv ℝ (k + 1) (fun q => inner ℝ (fderiv ℝ F q y - fderiv ℝ F z0 y)
      (fderiv ℝ F q v - fderiv ℝ F z0 v)) z0 (Fin.snoc w x)| ≤
        2 ^ (k + 1) * Cl ^ 2 * ∏ i, ‖(Fin.snoc w x : Fin (k + 1) → E) i‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (quad_bound hF (k + 1) hy hv hCl fun i h1 h2 => hlow i h1 (by omega)) hP0)
  have hMP := mul_le_mul_of_nonneg_left hPw hM
  rw [abs_le] at hb1 hb2 ⊢
  constructor <;> nlinarith [he, hb1.1, hb1.2, hb2.1, hb2.2, hMP]

end WbdHigherDeriv

open WbdHigherDeriv in
/-- **Child (E2′), proved.** -/
theorem weakBckwdsDevEuclidPullbackHigherDerivBound :
    WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement := by
  intro n F h K hK hsm hh hpos hconv m hm
  set Q := K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hQ : IsCompact Q := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hHex : ∀ r : ℕ, ∃ Hr : ℝ, ∀ q ∈ Q, ‖iteratedFDeriv ℝ r h q‖ ≤ Hr := fun r =>
    hQ.exists_bound_of_continuousOn fun q hq =>
      ((hh q hq).continuousAt_iteratedFDeriv (nat_le_infty r)).continuousWithinAt
  choose H hH using hHex
  obtain ⟨lam, hlam, hlamh⟩ := hpos
  obtain ⟨k1, hk1⟩ := hconv 0 (lam / 2) (half_pos hlam)
  have hcoer : ∀ j, k1 ≤ j → ∀ z ∈ K, ∀ y : EuclideanSpace ℝ (Fin n),
      Real.sqrt (lam / 2) * ‖y‖ ≤ ‖fderiv ℝ (F j) z y‖ := by
    intro j hj z hz y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hq : (z, ‖y‖⁻¹ • y, ‖y‖⁻¹ • y) ∈ Q :=
      ⟨hz, mem_closedBall_zero_iff.2 hv.le, mem_closedBall_zero_iff.2 hv.le⟩
    have hb := hk1 j hj 0 le_rfl _ hq
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    have hc : weakBckwdsDevEuclidPullbackCoord (F j) (z, ‖y‖⁻¹ • y, ‖y‖⁻¹ • y) =
        ‖fderiv ℝ (F j) z (‖y‖⁻¹ • y)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hl : lam ≤ h (z, ‖y‖⁻¹ • y, ‖y‖⁻¹ • y) := by
      have := hlamh z hz _ hv.le
      rwa [hv, one_pow, mul_one] at this
    have h3 : lam / 2 ≤ ‖fderiv ℝ (F j) z (‖y‖⁻¹ • y)‖ ^ 2 := by
      rw [hc] at hb
      linarith [(abs_le.1 hb).1]
    have h4 : Real.sqrt (lam / 2) ≤ ‖fderiv ℝ (F j) z (‖y‖⁻¹ • y)‖ :=
      (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hyv : fderiv ℝ (F j) z y = ‖y‖ • fderiv ℝ (F j) z (‖y‖⁻¹ • y) := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [hyv, norm_smul, norm_norm, mul_comm (Real.sqrt (lam / 2))]
    exact mul_le_mul_of_nonneg_left h4 hn.le
  have hgb : ∀ r : ℕ, ∀ᶠ j in atTop, ∀ z ∈ K, ∀ a c : EuclideanSpace ℝ (Fin n),
      ‖a‖ ≤ 1 → ‖c‖ ≤ 1 → ‖iteratedFDeriv ℝ r
        (fun q => inner ℝ (fderiv ℝ (F j) q a) (fderiv ℝ (F j) q c)) z‖ ≤ H r + 1 := by
    intro r
    obtain ⟨k0, hk0⟩ := hconv r 1 one_pos
    filter_upwards [hsm, eventually_ge_atTop k0] with j hj hjk z hz a c ha hc
    have hq : (z, a, c) ∈ Q :=
      ⟨hz, mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 hc⟩
    have hcd : ContDiffAt ℝ r (weakBckwdsDevEuclidPullbackCoord (F j)) (z, a, c) :=
      coord_contDiffAt (hj z hz) r
    have hhd : ContDiffAt ℝ r h (z, a, c) := (hh _ hq).of_le (nat_le_infty r)
    have h1 := hk0 j hjk r le_rfl _ hq
    unfold mapDerivNorm at h1
    have hsplit : weakBckwdsDevEuclidPullbackCoord (F j) =
        (fun y => weakBckwdsDevEuclidPullbackCoord (F j) y - h y) + h := by
      funext y
      simp only [Pi.add_apply, sub_add_cancel]
    have h2 : ‖iteratedFDeriv ℝ r (weakBckwdsDevEuclidPullbackCoord (F j)) (z, a, c)‖ ≤
        H r + 1 := by
      rw [hsplit, iteratedFDeriv_add_apply (hcd.sub hhd) hhd]
      refine (norm_add_le _ _).trans ?_
      linarith [hH r _ hq]
    exact (slice_le hcd).trans h2
  have key : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z ∈ K, ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDeriv ℝ i (fderiv ℝ (F j)) z‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, le_rfl, Eventually.of_forall fun _ _ _ i h1 h2 => (by omega : False).elim⟩
    | succ k ih =>
      obtain ⟨C, hC0, hC⟩ := ih
      have hμ : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (half_pos hlam)
      refine ⟨max C (3 * ((H (k + 1) + 1) + 2 ^ (k + 1) * C ^ 2) / (2 * Real.sqrt (lam / 2))),
        le_max_of_le_left hC0, ?_⟩
      filter_upwards [hC, hsm, hgb (k + 1), eventually_ge_atTop k1]
        with j hj hjs hjg hjk z hz i hi1 hi2
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · exact (hj z hz i hi1 (by omega)).trans (le_max_left _ _)
      · obtain rfl : i = k + 1 := by omega
        refine le_trans ?_ (le_max_right _ _)
        exact core (hjs z hz) k hμ (hcoer j hjk z hz) hC0 (hjg z hz)
          fun i h1 h2 => hj z hz i h1 h2
  obtain ⟨C, -, hC⟩ := key (m - 1)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with j hj z hz
  have h1 := hj z hz (m - 1) (by omega) le_rfl
  rwa [norm_iteratedFDeriv_fderiv, Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1

end RicciFlow.Bamler.Structure
