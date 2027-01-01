/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometryDerivBounds

/-! # The isometry bootstrap with two limit metrics and compact values

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4, in the form
used by Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31)
and Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838.

`isometryDerivBounds` (`IsometryDerivBounds.lean`) bounds the derivatives of isometries
`f_k : (U, b_k) → (V, a_k)` when both coordinate metrics tend to one limit `m` and `f_k → id`.
Here (`isometryDerivBounds_of_mapsTo`) the two families have their own limits, `a_k → m_a` on
`V` and `b_k → m_b` on `U`, and `f_k → id` is replaced by: every compact `K ⊆ U` is mapped
by `f_k`, for large `k`, into one compact `K₂ ⊆ V`. The proof is the same bootstrap: `f_k` is
bounded by `K₂`, `Df_k` by the coercivity of `a_k` near `K₂` and the bound on `b_k`, and higher
derivatives by the Christoffel transformation law (`fderiv_fderiv_eq_christoffelMap`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- **Derivative bounds for isometries between `C^∞`-convergent coordinate metrics, with two
limit metrics and compact values.** Let `U`, `V` be open in `ℝⁿ`, `a_k → m_a` on compacta of `V`
and `b_k → m_b` on compacta of `U` in `C^∞` (coordinate metrics, bilinear in the two vector
slots), `m_a`, `m_b` smooth and positive definite, `a_k`, `b_k` eventually smooth near compacta.
If `f_k` is eventually smooth on compacta of `U` with `f_k^* a_k = b_k` there, and maps each
compact `K ⊆ U` eventually into one compact `K₂ ⊆ V`, then every derivative of `f_k` is
eventually bounded on every compact subset of `U`. -/
theorem isometryDerivBounds_of_mapsTo (n : ℕ) (U V : Set 𝔼[n]) (f : ℕ → 𝔼[n] → 𝔼[n])
    (a b : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ) (ma mb : 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hma : ContDiffOn ℝ ∞ ma (V ×ˢ univ))
    (hposa : ∀ z ∈ V, ∀ v : 𝔼[n], v ≠ 0 → 0 < ma (z, v, v))
    (hmaB : ∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, ma (z, v, w) = B v w)
    (hmb : ContDiffOn ℝ ∞ mb (U ×ˢ univ))
    (hposb : ∀ z ∈ U, ∀ v : 𝔼[n], v ≠ 0 → 0 < mb (z, v, v))
    (hmbB : ∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, mb (z, v, w) = B v w)
    (haB : ∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, a k (z, v, w) = B v w)
    (hbB : ∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ, ∀ v w, b k (z, v, w) = B v w)
    (ha : ∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p a ma)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p b mb)
    (hasm : ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (z, v, w))
    (hbsm : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (z, v, w))
    (hiso : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z ∧
      ∀ v w, b k (z, v, w) = a k (f k z, fderiv ℝ (f k) z v, fderiv ℝ (f k) z w))
    (hmaps : ∀ K ⊆ U, IsCompact K → ∃ K₂ ⊆ V, IsCompact K₂ ∧
      ∀ᶠ k in atTop, MapsTo (f k) K K₂) :
    ∀ K ⊆ U, IsCompact K → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (f k) z‖ ≤ C := by
  intro K hKU hK r
  obtain ⟨B, hb1⟩ : ∃ B : Module.Basis (Fin n) ℝ 𝔼[n], ∀ i, ‖B i‖ ≤ 1 :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis, fun i => by simp⟩
  obtain ⟨s, hs, hKs, hsU, hsc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨K₂, hK₂V, hK₂, hfK₂⟩ := hmaps _ hsU hsc
  obtain ⟨t, ht, hK₂t, htV, htc⟩ := exists_open_between_and_isCompact_closure hK₂ hV hK₂V
  -- the limit forms
  have hmaAt : ∀ y ∈ V, ∀ v w, ContDiffAt ℝ ∞ ma (y, v, w) := fun y hy v w =>
    hma.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hmbAt : ∀ y ∈ U, ∀ v w, ContDiffAt ℝ ∞ mb (y, v, w) := fun y hy v w =>
    hmb.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hMac : ContinuousOn (symCoordForm B ma) V := fun y hy =>
    (contDiffAt_symCoordForm B (hmaAt y hy)).continuousAt.continuousWithinAt
  have hMbc : ContinuousOn (symCoordForm B mb) U := fun y hy =>
    (contDiffAt_symCoordForm B (hmbAt y hy)).continuousAt.continuousWithinAt
  have hMapos : ∀ y ∈ V, ∀ x : 𝔼[n], x ≠ 0 → 0 < symCoordForm B ma y x x :=
    fun y hy x hx => by
      rw [symCoordForm_apply B (hmaB y)]
      have := hposa y hy x hx
      linarith
  have hMbpos : ∀ y ∈ U, ∀ x : 𝔼[n], x ≠ 0 → 0 < symCoordForm B mb y x x :=
    fun y hy x hx => by
      rw [symCoordForm_apply B (hmbB y)]
      have := hposb y hy x hx
      linarith
  -- jet bounds of the forms
  have hAjet : ∀ j, EventualJetBound t (fun k => symCoordForm B (a k)) j := fun j =>
    eventualJetBound_symCoordForm B hV htc htV hb1 hma (fun p => ha _ htV htc p)
      (hasm _ htV htc) j
  have hHjet : ∀ j, EventualJetBound s (fun k => symCoordForm B (b k)) j := fun j =>
    eventualJetBound_symCoordForm B hU hsc hsU hb1 hmb (fun p => hb _ hsU hsc p)
      (hbsm _ hsU hsc) j
  -- uniform coercivity of `A_k` on `closure t`
  obtain ⟨c, hc, hcoer⟩ :=
    exists_coercive_of_pos htc (hMac.mono htV) fun y hy => hMapos y (htV hy)
  have hAcoer : ∀ᶠ k in atTop, ∀ y ∈ closure t, ∀ x : 𝔼[n],
      c / 2 * ‖x‖ ^ 2 ≤ symCoordForm B (a k) y x x := by
    filter_upwards [symCoordForm_uniform B hb1 (ha _ htV htc 0) (half_pos hc)] with k hk y hy x
    have h1 := hcoer y hy x
    have h2 : |(symCoordForm B (a k) y - symCoordForm B ma y) x x| ≤ c / 2 * ‖x‖ ^ 2 := by
      calc |(symCoordForm B (a k) y - symCoordForm B ma y) x x|
          = ‖(symCoordForm B (a k) y - symCoordForm B ma y) x x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖symCoordForm B (a k) y - symCoordForm B ma y‖ * ‖x‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ c / 2 * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hk y hy) (norm_nonneg _)) (norm_nonneg _)
        _ = c / 2 * ‖x‖ ^ 2 := by ring
    simp only [sub_apply] at h2
    linarith [(abs_le.1 h2).1]
  -- `H_k` stays in a relatively compact open set of isomorphisms
  set Inv : Set (𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) :=
    range ((↑) : (𝔼[n] ≃L[ℝ] (𝔼[n] →L[ℝ] ℝ)) → 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ)
  have hInv : IsOpen Inv := ContinuousLinearEquiv.isOpen
  have hMK : IsCompact (symCoordForm B mb '' closure s) :=
    hsc.image_of_continuousOn (hMbc.mono hsU)
  have hMInv : symCoordForm B mb '' closure s ⊆ Inv := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_of_pos (hMbpos z (hsU hz))
    exact ⟨e, he⟩
  obtain ⟨W, hW, hMW, hWInv, hWc⟩ := exists_open_between_and_isCompact_closure hMK hInv hMInv
  obtain ⟨δ, hδ, hδW⟩ := hMK.exists_thickening_subset_open hW hMW
  have hHW : ∀ᶠ k in atTop, MapsTo (symCoordForm B (b k)) s W := by
    filter_upwards [symCoordForm_uniform B hb1 (hb _ hsU hsc 0) (half_pos hδ)] with k hk z hz
    apply hδW
    rw [Metric.mem_thickening_iff]
    refine ⟨_, ⟨z, subset_closure hz, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    linarith [hk z (subset_closure hz)]
  have hinvC : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse :
      (𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) → ((𝔼[n] →L[ℝ] ℝ) →L[ℝ] 𝔼[n])) Inv := by
    rintro _ ⟨e, rfl⟩
    exact (contDiffAt_map_inverse e).contDiffWithinAt
  have hPjet : ∀ j, EventualJetBound s
      (fun k z => ContinuousLinearMap.inverse (symCoordForm B (b k) z)) j := fun j =>
    EventualJetBound.comp hs hW (hHjet j) (EventualJetBound.const hInv hinvC hWc hWInv j) hHW
  -- `f_k` maps `s` into `t` and is bounded there
  obtain ⟨R, hR⟩ := hK₂.exists_bound_of_continuousOn continuousOn_id
  have hft : ∀ᶠ k in atTop, MapsTo (f k) s t := by
    filter_upwards [hfK₂] with k hk z hz
    exact hK₂t (hk (subset_closure hz))
  -- the isometry equation in form-valued terms
  have hpull : ∀ᶠ k in atTop, ∀ z ∈ closure s, ContDiffAt ℝ ∞ (f k) z ∧
      symCoordForm B (b k) z = isoPullForm (fderiv ℝ (f k) z) (symCoordForm B (a k) (f k z)) := by
    filter_upwards [hiso _ hsU hsc] with k hk z hz
    refine ⟨(hk z hz).1, ?_⟩
    ext v w
    rw [symCoordForm_apply B (hbB k z), isoPullForm_apply, symCoordForm_apply B (haB k _),
      (hk z hz).2 v w, (hk z hz).2 w v]
  -- order `0`
  have hf0 : EventualJetBound s f 0 := by
    refine ⟨R, ?_⟩
    filter_upwards [hpull, hfK₂] with k hk hkK
    refine ⟨fun z hz => ((hk z (subset_closure hz)).1).contDiffWithinAt, fun z hz i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    exact hR _ (hkK (subset_closure hz))
  -- order `1`
  obtain ⟨CH, hCH⟩ := (hHjet 0).norm_le
  have hf1 : EventualJetBound s f 1 := by
    refine hf0.of_fderiv ⟨Real.sqrt (2 * CH / c), ?_⟩
    filter_upwards [hpull, hft, hAcoer, hCH] with k hk hkt hkc hkH
    have hsm : ContDiffOn ℝ ∞ (f k) s := fun z hz =>
      ((hk z (subset_closure hz)).1).contDiffWithinAt
    refine ⟨hsm.fderiv_of_isOpen hs (m := ∞) (by simp), fun z hz i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hq : symCoordForm B (b k) z v v = symCoordForm B (a k) (f k z)
        (fderiv ℝ (f k) z v) (fderiv ℝ (f k) z v) := by
      rw [(hk z (subset_closure hz)).2, isoPullForm_apply]
    have hlow := hkc (f k z) (subset_closure (hkt hz)) (fderiv ℝ (f k) z v)
    rw [← hq] at hlow
    have hup : symCoordForm B (b k) z v v ≤ CH * ‖v‖ ^ 2 := by
      calc symCoordForm B (b k) z v v ≤ ‖symCoordForm B (b k) z v v‖ :=
            (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
        _ ≤ ‖symCoordForm B (b k) z‖ * ‖v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ CH * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hkH z hz) (norm_nonneg _)) (norm_nonneg _)
        _ = CH * ‖v‖ ^ 2 := by ring
    have hsq : ‖fderiv ℝ (f k) z v‖ ^ 2 ≤ (2 * CH / c) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    calc ‖fderiv ℝ (f k) z v‖ = Real.sqrt (‖fderiv ℝ (f k) z v‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * CH / c) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 * CH / c) * ‖v‖ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  -- the inductive step via the Christoffel law
  have hstep : ∀ j, EventualJetBound s f (j + 1) → EventualJetBound s f (j + 2) := by
    intro j hfj
    have hG : EventualJetBound s (fun k => fderiv ℝ (f k)) j := hfj.fderiv hs
    have hR' : EventualJetBound s
        (fun k z => fderiv ℝ (symCoordForm B (a k)) (f k z)) j :=
      EventualJetBound.comp hs ht (hfj.mono (Nat.le_succ j)) ((hAjet (j + 1)).fderiv ht) hft
    have hQ : EventualJetBound s (fun k => fderiv ℝ (symCoordForm B (b k))) j :=
      (hHjet (j + 1)).fderiv hs
    have hT := (hPjet j).prodMk hs (hQ.prodMk hs (hR'.prodMk hs hG))
    obtain ⟨Ct, hCt⟩ := hT.norm_le
    have : ProperSpace (((𝔼[n] →L[ℝ] ℝ) →L[ℝ] 𝔼[n]) × (𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) ×
        (𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ) × (𝔼[n] →L[ℝ] 𝔼[n])) :=
      FiniteDimensional.proper_real _
    have hΓ := EventualJetBound.comp hs isOpen_ball hT
      (EventualJetBound.const_ball (contDiff_christoffelMap (E := 𝔼[n])) (Ct + 1) j)
      (by
        filter_upwards [hCt] with k hk z hz
        rw [mem_ball_zero_iff]
        linarith [hk z hz])
    have hD2 : EventualJetBound s (fun k => fderiv ℝ (fderiv ℝ (f k))) j := by
      refine hΓ.congr hs ?_
      filter_upwards [hpull, hft, hAcoer, hHW, (hAjet 0).contDiffOn, (hHjet 0).contDiffOn]
        with k hk hkt hkc hkW hAs hHs z hz
      have hfz : f k z ∈ t := hkt hz
      obtain ⟨e, he⟩ := hWInv (subset_closure (hkW hz))
      refine fderiv_fderiv_eq_christoffelMap (hs.mem_nhds hz)
        (fun z' hz' => (hk z' (subset_closure hz')).2) (hk z (subset_closure hz)).1
        ((hAs.contDiffAt (ht.mem_nhds hfz)).differentiableAt (by simp))
        ((hHs.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp))
        (symCoordForm_symm B (a k) (f k z)) (fun p hp => ?_) he
      have h1 := hkc (f k z) (subset_closure hfz) p
      rw [hp, zero_apply] at h1
      have hp2 : ‖p‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hp2)
    exact hf0.of_fderiv (EventualJetBound.of_fderiv (hf1.fderiv hs) hD2)
  have hpair : ∀ j, EventualJetBound s f j ∧ EventualJetBound s f (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨hf0, hf1⟩
    | succ j ih => exact ⟨ih.2, hstep j ih.2⟩
  obtain ⟨C, hC⟩ := (hpair r).1
  exact ⟨C, hC.mono fun k hk z hz => hk.2 z (hKs hz) r le_rfl⟩

end RicciFlow.Analysis
