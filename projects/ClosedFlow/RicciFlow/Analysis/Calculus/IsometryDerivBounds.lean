/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.IsometryCInfConvergence
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsForms

/-! # The isometry bootstrap: derivative bounds for isometries

Proof of `IsometryDerivBoundsStatement` (Hamilton, *A compactness property for solutions of the
Ricci flow* (1995), §4). Fix a compact `K ⊆ U`, an open `s ⊇ K` with compact closure in `U`
and an open `t ⊇ closure s` with compact closure in `V`. Replace the coordinate metrics by their
symmetrized form-valued maps `A_k = symCoordForm (a k)`, `H_k = symCoordForm (b k)`; the
isometry equation becomes `H_k = (Df_k)^* A_k(f_k)` on `closure s`. Then:

* `f_k` is bounded on `s` (uniform convergence to the identity);
* `Df_k` is bounded on `s` (uniform coercivity of `A_k` on `closure t`);
* on `s`, `D²f_k = christoffelMap (H_k⁻¹) (DH_k) (DA_k ∘ f_k) (Df_k)`
  (`fderiv_fderiv_eq_christoffelMap`), a fixed smooth function of maps with jet bounds of the
  orders already controlled, so a jet bound of order `j + 1` of `f_k` gives one of order `j + 2`
  (`EventualJetBound.comp`).

`isometryCInfConvergence` then follows from `isometryCInfConvergence_of_bounds`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- **Derivative bounds for isometries between `C^∞`-convergent coordinate metrics**
(Hamilton's isometry bootstrap). -/
theorem isometryDerivBounds : IsometryDerivBoundsStatement := by
  intro n U V f a b m hU hV hUV hm hpos hmB haB hbB ha hb hasm hbsm hiso h0 K hKU hK r
  obtain ⟨B, hb1⟩ : ∃ B : Module.Basis (Fin n) ℝ 𝔼[n], ∀ i, ‖B i‖ ≤ 1 :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis, fun i => by simp⟩
  obtain ⟨s, hs, hKs, hsU, hsc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨t, ht, hst, htV, htc⟩ :=
    exists_open_between_and_isCompact_closure hsc hV (hsU.trans hUV)
  -- the limit form
  have hmAt : ∀ y ∈ V, ∀ v w, ContDiffAt ℝ ∞ m (y, v, w) := fun y hy v w =>
    hm.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hMc : ContinuousOn (symCoordForm B m) V := fun y hy =>
    (contDiffAt_symCoordForm B (hmAt y hy)).continuousAt.continuousWithinAt
  have hMpos : ∀ y ∈ V, ∀ x : 𝔼[n], x ≠ 0 → 0 < symCoordForm B m y x x := fun y hy x hx => by
    rw [symCoordForm_apply B (hmB y)]
    have := hpos y hy x hx
    linarith
  -- jet bounds of the forms
  have hAjet : ∀ j, EventualJetBound t (fun k => symCoordForm B (a k)) j := fun j =>
    eventualJetBound_symCoordForm B hV htc htV hb1 hm (fun p => ha _ htV htc p)
      (hasm _ htV htc) j
  have hHjet : ∀ j, EventualJetBound s (fun k => symCoordForm B (b k)) j := fun j =>
    eventualJetBound_symCoordForm B hV hsc (hsU.trans hUV) hb1 hm (fun p => hb _ hsU hsc p)
      (hbsm _ hsU hsc) j
  -- uniform coercivity of `A_k` on `closure t`
  obtain ⟨c, hc, hcoer⟩ :=
    exists_coercive_of_pos htc (hMc.mono htV) fun y hy => hMpos y (htV hy)
  have hAcoer : ∀ᶠ k in atTop, ∀ y ∈ closure t, ∀ x : 𝔼[n],
      c / 2 * ‖x‖ ^ 2 ≤ symCoordForm B (a k) y x x := by
    filter_upwards [symCoordForm_uniform B hb1 (ha _ htV htc 0) (half_pos hc)] with k hk y hy x
    have h1 := hcoer y hy x
    have h2 : |(symCoordForm B (a k) y - symCoordForm B m y) x x| ≤ c / 2 * ‖x‖ ^ 2 := by
      calc |(symCoordForm B (a k) y - symCoordForm B m y) x x|
          = ‖(symCoordForm B (a k) y - symCoordForm B m y) x x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖symCoordForm B (a k) y - symCoordForm B m y‖ * ‖x‖ * ‖x‖ :=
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
  have hMK : IsCompact (symCoordForm B m '' closure s) :=
    hsc.image_of_continuousOn (hMc.mono (hsU.trans hUV))
  have hMInv : symCoordForm B m '' closure s ⊆ Inv := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_of_pos (hMpos z (hUV (hsU hz)))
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
  obtain ⟨R, hR⟩ := hsc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨δ', hδ', hδ't⟩ := hsc.exists_thickening_subset_open ht hst
  have hfu := Metric.tendstoUniformlyOn_iff.1 (h0 _ hsU hsc)
  have hft : ∀ᶠ k in atTop, MapsTo (f k) s t := by
    filter_upwards [hfu δ' hδ'] with k hk z hz
    refine hδ't (Metric.mem_thickening_iff.2 ⟨z, subset_closure hz, ?_⟩)
    rw [dist_comm]
    exact hk z (subset_closure hz)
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
    refine ⟨R + 1, ?_⟩
    filter_upwards [hpull, hfu 1 one_pos] with k hk hk1
    refine ⟨fun z hz => ((hk z (subset_closure hz)).1).contDiffWithinAt, fun z hz i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    have h1 : ‖z - f k z‖ < 1 := by
      have := hk1 z (subset_closure hz)
      rwa [dist_eq_norm] at this
    have h2 : ‖z‖ ≤ R := hR z (subset_closure hz)
    calc ‖f k z‖ = ‖z - (z - f k z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + ‖z - f k z‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith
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

/-- **Isometries between `C^∞`-convergent coordinate metrics converge in `C^∞`**, from the
isometry bootstrap `isometryDerivBounds` and Arzelà–Ascoli. -/
theorem isometryCInfConvergence : IsometryCInfConvergenceStatement :=
  isometryCInfConvergence_of_bounds isometryDerivBounds

end RicciFlow.Analysis
