/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProof

/-! # Child (J) of the varying-target transfer: the normalisation and the assembly

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. See `WeakBckwdsDevVaryingTargetJetBoundProof.lean` for the route.
`VtjJet.pointwise` normalises at one point `z₀`: with `T = DAⱼ(z₀)` and `L = T⁻¹`, the map
`Φ = Aⱼ(z₀ + L ·)` is near `0` an isometry from `((Aⱼ^* Hⱼ)ˢ)(z₀ + L ·)(L ·, L ·)` to the
symmetrisation of `Hⱼ`, the local isometry bound (L) bounds the jets of `Φ` at `0`, and
`Aⱼ = Φ ∘ T(· - z₀)`. `weakBckwdsDevVaryingTargetJetBound_of_children` proves (J) over (L),
(DA) and (BJ).
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace VtjJet

/-- An endomorphism of `ℝⁿ` bounded below by `c₂ > 0` has an inverse of norm `≤ c₂⁻¹`. -/
theorem inv_exists {n : ℕ} {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {c2 : ℝ} (hc2 : 0 < c2) (hlow : ∀ u, c2 * ‖u‖ ≤ ‖T u‖) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ q, T (L q) = q) ∧ (∀ q, L (T q) = q) ∧ ‖L‖ ≤ c2⁻¹ := by
  have hinj : Function.Injective T := by
    intro u v huv
    have h1 := hlow (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h1
    have h2 : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ u, e u = T u :=
    ⟨(LinearEquiv.ofInjectiveEndo (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) hinj).toContinuousLinearEquiv, fun u => by
        rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_ofInjectiveEndo]
        rfl⟩
  have hTL : ∀ q, T (e.symm q) = q := fun q => by
    rw [← he]
    exact e.apply_symm_apply q
  refine ⟨(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)), hTL,
    fun q => ?_, ?_⟩
  · rw [← he]
    exact e.symm_apply_apply q
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc2.le) fun q => ?_
    have h1 := hlow (e.symm q)
    rw [hTL] at h1
    change ‖e.symm q‖ ≤ c2⁻¹ * ‖q‖
    rw [inv_mul_eq_div, le_div_iff₀ hc2]
    linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The normalised isometry identity.** Near `0`, the precomposed symmetrised pullback is the
pullback of the symmetrised target by `Φ = A(z₀ + L ·)`. -/
theorem iso_eq {A : X → X} {H : X → X →L[ℝ] X →L[ℝ] ℝ} {W : Set X} (hW : IsOpen W)
    (hAW : ContDiffOn ℝ ∞ A W) {z0 : X} (hz0 : z0 ∈ W) (L : X →L[ℝ] X) :
    ∀ᶠ y in 𝓝 (0 : X), ∀ u v : X,
      ((psi L ∘ (sym ∘ pull A H)) ∘ fun x => z0 + L x) y u v =
        (sym ∘ H) ((A ∘ fun x => z0 + L x) y)
          (fderiv ℝ (A ∘ fun x => z0 + L x) y u) (fderiv ℝ (A ∘ fun x => z0 + L x) y v) := by
  have haffc : Continuous fun x : X => z0 + L x := continuous_const.add L.continuous
  have hmem : (fun x : X => z0 + L x) ⁻¹' W ∈ 𝓝 (0 : X) :=
    haffc.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hz0)
  filter_upwards [hmem] with y hy u v
  have hd : DifferentiableAt ℝ A (z0 + L y) :=
    (hAW.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hfa : fderiv ℝ (fun x : X => z0 + L x) y = L := by
    rw [fderiv_const_add]
    exact L.fderiv
  have hfd : fderiv ℝ (A ∘ fun x => z0 + L x) y = (fderiv ℝ A (z0 + L y)).comp L := by
    rw [fderiv_comp y hd (L.differentiableAt.const_add z0), hfa]
  rw [hfd]
  simp only [Function.comp_apply, psi_apply, sym_apply, pull_apply,
    ContinuousLinearMap.comp_apply]

/-- **The jets of the normalised domain form.** -/
theorem dom_jets {A : X → X} {H : X → X →L[ℝ] X →L[ℝ] ℝ} {z0 : X} (L : X →L[ℝ] X)
    (hpull : ContDiffAt ℝ ∞ (pull A H) z0) {N : ℕ} {Dl Cb D : ℝ} (hDl1 : 1 ≤ Dl)
    (hLDl : ‖L‖ ≤ Dl) (hCb : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (pull A H) z0‖ ≤ Cb)
    (hD1 : 1 ≤ D) (hDb : (N.factorial : ℝ) * (Dl ^ 2 * Cb) * Dl ^ N ≤ D) :
    ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i ((psi L ∘ (sym ∘ pull A H)) ∘ fun x => z0 + L x) 0‖ ≤ D ^ i := by
  intro i hi1 hiN
  have hinf := WbdHigherDeriv.nat_le_infty
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 (Nat.zero_le _))
  have hsp : ContDiffAt ℝ ∞ (sym ∘ pull A H) z0 :=
    (sym (X := X)).contDiff.contDiffAt.comp z0 hpull
  have hgc : ContDiffAt ℝ ∞ (psi L ∘ (sym ∘ pull A H)) ((fun x : X => z0 + L x) 0) := by
    simp only [map_zero, add_zero]
    exact (psi L).contDiff.contDiffAt.comp z0 hsp
  have haffc : ContDiff ℝ ∞ fun x : X => z0 + L x := contDiff_const.add L.contDiff
  have hgl : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (psi L ∘ (sym ∘ pull A H))
      ((fun x : X => z0 + L x) 0)‖ ≤ Dl ^ 2 * Cb := by
    intro l hl
    simp only [map_zero, add_zero]
    have h1 := (psi L).norm_iteratedFDeriv_comp_left (f := sym ∘ pull A H) (x := z0)
      hsp (hinf l)
    have h2 := (sym (X := X)).norm_iteratedFDeriv_comp_left (f := pull A H) (x := z0)
      hpull (hinf l)
    have h3 := hCb l (by omega)
    have h4 : ‖psi L‖ ≤ Dl ^ 2 := (norm_psi_le L).trans (by gcongr)
    have h5 : ‖sym (X := X)‖ ≤ 1 := norm_sym_le
    have h6 : ‖iteratedFDeriv ℝ l (sym ∘ pull A H) z0‖ ≤ Cb := by
      refine h2.trans ?_
      calc ‖sym (X := X)‖ * ‖iteratedFDeriv ℝ l (pull A H) z0‖ ≤ 1 * Cb := by gcongr
        _ = Cb := one_mul _
    refine h1.trans ?_
    gcongr
  have h := VttDiff.comp_bound (g := psi L ∘ (sym ∘ pull A H)) (f := fun x : X => z0 + L x)
    (x := 0) (k := i) (hgc.of_le (hinf i)) (haffc.contDiffAt.of_le (hinf i)) hgl
    (fun l hl1 _ => (aff_bound z0 L 0 hl1).trans (hLDl.trans (le_self_pow₀ hDl1 (by omega))))
  refine h.trans ?_
  have hf : (i.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hiN
  have hp : Dl ^ i ≤ Dl ^ N := pow_le_pow_right₀ hDl1 hiN
  calc (i.factorial : ℝ) * (Dl ^ 2 * Cb) * Dl ^ i
      ≤ N.factorial * (Dl ^ 2 * Cb) * Dl ^ N := by gcongr
    _ ≤ D := hDb
    _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

/-- **The jets of the symmetrised target.** -/
theorem tgt_jets {n N : ℕ}
    {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hH : ContDiffAt ℝ ∞ H y) {D : ℝ} (hD1 : 1 ≤ D)
    (hHδ : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun z => H z - vttDelta n) y‖ ≤ 1 / 4) :
    ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i (sym ∘ H) y‖ ≤ D ^ i := by
  intro i hi1 hiN
  have h1 := (sym (X := EuclideanSpace ℝ (Fin n))).norm_iteratedFDeriv_comp_left (f := H)
    (x := y) hH (WbdHigherDeriv.nat_le_infty i)
  rw [jet_sub_const H _ hi1] at h1
  have h2 := hHδ i hiN
  have h3 : (1 : ℝ) ≤ D ^ i := one_le_pow₀ hD1
  have h5 : ‖sym (X := EuclideanSpace ℝ (Fin n))‖ ≤ 1 := norm_sym_le
  refine h1.trans ?_
  calc ‖sym (X := EuclideanSpace ℝ (Fin n))‖ *
        ‖iteratedFDeriv ℝ i (fun z => H z - vttDelta n) y‖ ≤ 1 * (1 / 4) := by gcongr
    _ ≤ D ^ i := by linarith

/-- **The normalisation at one point.** With `T = DA(z₀)`, `|T| ≤ c₁`, `|T u| ≥ c₂ |u|`, the
`m`-jet of `A` at `z₀` is bounded through the local isometry bound for `Φ = A(z₀ + T⁻¹ ·)`. -/
theorem pointwise {n N : ℕ} {D M c1 c2 Cb ρ : ℝ} (hiso : VtjIsoJetBound n N D M)
    (hc2 : 0 < c2) (hD1 : 1 ≤ D)
    (hDb : (N.factorial : ℝ) * (max 1 c2⁻¹ ^ 2 * Cb) * max 1 c2⁻¹ ^ N ≤ D)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hAW : ContDiffOn ℝ ∞ A W)
    {z0 : EuclideanSpace ℝ (Fin n)} (hz0 : z0 ∈ W) (hH : ContDiffAt ℝ ∞ H (A z0))
    (hAρ : ‖A z0‖ ≤ ρ) (hc1 : ‖fderiv ℝ A z0‖ ≤ c1)
    (hlow : ∀ u, c2 * ‖u‖ ≤ ‖fderiv ℝ A z0 u‖)
    (hCb : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (pull A H) z0‖ ≤ Cb)
    (hHδ : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun y => H y - vttDelta n) (A z0)‖ ≤ 1 / 4)
    {m : ℕ} (hmN : m ≤ N + 1) :
    ‖iteratedFDeriv ℝ m A z0‖ ≤ m.factorial * max ρ M * max 1 c1 ^ m := by
  have hinf := WbdHigherDeriv.nat_le_infty
  have hAz : ContDiffAt ℝ ∞ A z0 := hAW.contDiffAt (hW.mem_nhds hz0)
  obtain ⟨L, hTL, hLT, hLn⟩ := inv_exists hc2 hlow
  have hLDl : ‖L‖ ≤ max 1 c2⁻¹ := hLn.trans (le_max_right _ _)
  have haffc : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => z0 + L x :=
    contDiff_const.add L.contDiff
  have hpull : ContDiffAt ℝ ∞ (pull A H) z0 := pull_contDiffAt hAz hH
  have hAz' : ContDiffAt ℝ ∞ A ((fun x : EuclideanSpace ℝ (Fin n) => z0 + L x) 0) := by
    simp only [map_zero, add_zero]
    exact hAz
  have hΦc : ContDiffAt ℝ ∞ (A ∘ fun x => z0 + L x) 0 := hAz'.comp 0 haffc.contDiffAt
  have hgc : ContDiffAt ℝ ∞ (psi L ∘ (sym ∘ pull A H))
      ((fun x : EuclideanSpace ℝ (Fin n) => z0 + L x) 0) := by
    simp only [map_zero, add_zero]
    exact (psi L).contDiff.contDiffAt.comp z0
      ((sym (X := EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt.comp z0 hpull)
  have hB'c : ContDiffAt ℝ ∞ ((psi L ∘ (sym ∘ pull A H)) ∘ fun x => z0 + L x) 0 :=
    hgc.comp 0 haffc.contDiffAt
  have hCc : ContDiffAt ℝ ∞ (sym ∘ H) ((A ∘ fun x => z0 + L x) 0) := by
    simp only [Function.comp_apply, map_zero, add_zero]
    exact (sym (X := EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt.comp _ hH
  have hH0 : ‖H (A z0) - vttDelta n‖ ≤ 1 / 4 := by
    have h := hHδ 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h
  have hB0 : ∀ q, ((psi L ∘ (sym ∘ pull A H)) ∘ fun x => z0 + L x) 0 q q = H (A z0) q q := by
    intro q
    simp only [Function.comp_apply, map_zero, add_zero, psi_apply, sym_apply, pull_apply, hTL]
    ring
  have hC0 : ∀ q, (sym ∘ H) ((A ∘ fun x => z0 + L x) 0) q q = H (A z0) q q := by
    intro q
    simp only [Function.comp_apply, map_zero, add_zero, sym_apply]
    ring
  have hΦj := hiso _ _ _ 0 hB'c hCc hΦc (iso_eq hW hAW hz0 L)
    (fun y a b => by simp only [Function.comp_apply, sym_apply]; ring)
    (fun q => by rw [hB0]; exact quad_near _ hH0 q)
    (fun q => by rw [hC0]; exact (quad_near _ hH0 q).1)
    (dom_jets L hpull (le_max_left _ _) hLDl hCb hD1 hDb)
    (by simp only [Function.comp_apply, map_zero, add_zero]; exact tgt_jets hH hD1 hHδ)
  -- back to `A`
  have hAeq : A = (A ∘ fun x => z0 + L x) ∘ fun z => -(fderiv ℝ A z0 z0) + fderiv ℝ A z0 z := by
    funext z
    simp only [Function.comp_apply, map_add, map_neg, hLT]
    congr 1
    abel
  have hΦc' : ContDiffAt ℝ ∞ (A ∘ fun x => z0 + L x)
      ((fun z => -(fderiv ℝ A z0 z0) + fderiv ℝ A z0 z) z0) := by
    simp only [neg_add_cancel]
    exact hΦc
  have hg2c : ContDiff ℝ ∞ fun z => -(fderiv ℝ A z0 z0) + fderiv ℝ A z0 z :=
    contDiff_const.add (fderiv ℝ A z0).contDiff
  have h := VttDiff.comp_bound (g := A ∘ fun x => z0 + L x)
    (f := fun z => -(fderiv ℝ A z0 z0) + fderiv ℝ A z0 z) (x := z0) (k := m)
    (hΦc'.of_le (hinf m)) (hg2c.contDiffAt.of_le (hinf m)) (c := max ρ M) (D := max 1 c1)
    (fun l hl => by
      simp only [neg_add_cancel]
      rcases Nat.eq_zero_or_pos l with rfl | hl1
      · simp only [Function.comp_apply, map_zero, add_zero, norm_iteratedFDeriv_zero]
        exact hAρ.trans (le_max_left _ _)
      · exact (hΦj l hl1 (by omega)).trans (le_max_right _ _))
    (fun l hl1 _ => (aff_bound (-(fderiv ℝ A z0 z0)) (fderiv ℝ A z0) z0 hl1).trans
      ((hc1.trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by omega))))
  calc ‖iteratedFDeriv ℝ m A z0‖
      = ‖iteratedFDeriv ℝ m ((A ∘ fun x => z0 + L x) ∘
          fun z => -(fderiv ℝ A z0 z0) + fderiv ℝ A z0 z) z0‖ := by rw [← hAeq]
    _ ≤ m.factorial * max ρ M * max 1 c1 ^ m := h

end VtjJet

/-- **(J) over (L), (DA) and (BJ).** -/
theorem weakBckwdsDevVaryingTargetJetBound_of_children
    (hL : VtjLocalIsometryJetStatement) (hDA : VtjFirstDerivStatement)
    (hBJ : VtjPullbackJetStatement) : WeakBckwdsDevVaryingTargetJetBoundStatement := by
  intro n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv m _hm
  obtain ⟨c1, c2, hc2, hDAev⟩ := hDA n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv
  have hBJ' := hBJ n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv
  choose Cf hCf using hBJ'
  set Cb : ℝ := ∑ i ∈ Finset.range (m + 1), |Cf i| with hCbdef
  have hCbev : ∀ᶠ j in atTop, ∀ z ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (VtjJet.pull (A j) (H j)) z‖ ≤ Cb := by
    filter_upwards [(eventually_all_finset (Finset.range (m + 1))).2 fun i _ => hCf i]
      with j hj z hz i hi
    exact (hj i (Finset.mem_range.2 (by omega)) z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Cf k|) (fun k _ => abs_nonneg (Cf k))
        (Finset.mem_range.2 (by omega))))
  set D : ℝ := max 1 ((m.factorial : ℝ) * (max 1 c2⁻¹ ^ 2 * Cb) * max 1 c2⁻¹ ^ m) with hDdef
  obtain ⟨M, hM⟩ := hL n m D (le_max_left _ _)
  have hG : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (m + 1), ∀ y ∈ Metric.closedBall 0 ρ,
      ‖iteratedFDeriv ℝ i (fun z => H j z - vttDelta n) y‖ ≤ 1 / 4 :=
    (eventually_all_finset _).2 fun i _ =>
      weakBckwdsDevVaryingTargetOperatorJet n H ρ hH hHδ i _ (by norm_num)
  refine ⟨m.factorial * max ρ M * max 1 c1 ^ m, ?_⟩
  filter_upwards [hDAev, hCbev, hG, hA, hmap, hH] with j hDAj hCbj hGj hAj hmj hHj z hz
  have hzW := hKW hz
  have hAzρ := hmj hzW
  have hHz : ContDiffAt ℝ ∞ (H j) (A j z) := by
    refine hHj.contDiffAt (Metric.isOpen_ball.mem_nhds ?_)
    have h0 := mem_closedBall_zero_iff.1 hAzρ
    exact mem_ball_zero_iff.2 (by linarith)
  exact VtjJet.pointwise (N := m) hM hc2 (le_max_left _ _) (le_max_right _ _) hW hAj hzW hHz
    (mem_closedBall_zero_iff.1 hAzρ) (hDAj z hz).1 (hDAj z hz).2 (fun i hi => hCbj z hz i hi)
    (fun i hi => hGj i (Finset.mem_range.2 (by omega)) _ hAzρ) (by omega)

end RicciFlow.Bamler.Structure
