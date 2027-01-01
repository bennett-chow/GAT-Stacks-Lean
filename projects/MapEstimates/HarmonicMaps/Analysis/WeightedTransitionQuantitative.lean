/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.WeightedTransitionDerivative
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphInverseBounds
import Mathlib.Analysis.Convex.Combination

/-! # Quantitative first-order comparison under one controlled transition

One near-isometry on the actual convex source gives the inverse and affine
bounds. The transported center residual, endpoint derivative budget and
fixed-coordinate cutoff budget yield the explicit first-order estimate.
No second derivative or finite-dimensionality assumption is used.
Source: Chow--Jiang--Naber, Chapter6, weighted_transition_near_isometry, V190.
-/

noncomputable section

open Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

namespace WeightedTransition

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem subpartition_sum_mem_convex
    (s : Finset ι) (a : ι → ℝ) (y : ι → E) {U : Set E}
    (hU : Convex ℝ U) (hzero : (0 : E) ∈ U)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1)
    (hy : ∀ i ∈ s, y i ∈ U) : (∑ i ∈ s, a i • y i) ∈ U := by
  have hnonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  by_cases hz : ∑ i ∈ s, a i = 0
  · have haz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hz
    have hsumz : (∑ i ∈ s, a i • y i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [haz i hi, zero_smul]
    rw [hsumz]
    exact hzero
  · have hpos : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne hnonneg (Ne.symm hz)
    have hmass := hU.centerMass_mem ha hpos hy
    have hscaled := hU.smul_mem_of_zero_mem hzero hmass ⟨hnonneg, hsum⟩
    simpa only [Finset.centerMass, smul_smul, mul_inv_cancel₀ hz, one_smul] using hscaled

/-- One controlled transition transports the actual center residual and the
literal weighted comparator. All inverse estimates follow from the supplied
partial diffeomorphism. `M` bounds the displacement-weighted cutoff budget
in the fixed coordinates, so its contribution has no inverse factor. -/
theorem norm_fderiv_transition_weighted_update_sub_le_of_near_isometry
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : E ≃ₗᵢ[ℝ] E) {U : Set E} (hU : Convex ℝ U)
    (hsource : U ⊆ T.source) (hzero : (0 : E) ∈ U)
    (s : Finset ι) (a : ι → E → ℝ) (p : ι → E → E) (S : E → E)
    {η ell B M ec : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (hB : 1 ≤ B)
    (hD : ∀ u ∈ U, ‖fderiv ℝ T u -
      A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) 0)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (p i) 0)
    (hweight : ∀ i ∈ s, 0 ≤ a i 0) (hsum : ∑ i ∈ s, a i 0 ≤ 1)
    (hpoint : ∀ i ∈ s, p i 0 ∈ U) (hlength : ∀ i ∈ s, ‖p i 0‖ ≤ ell)
    (hS : DifferentiableAt ℝ S 0) (hS0 : S 0 = ∑ i ∈ s, a i 0 • p i 0)
    (hcenter : ‖fderiv ℝ S 0 -
      fderiv ℝ (fun x => x + ∑ i ∈ s, a i x • (p i x - x)) 0‖ ≤ ec)
    (hendpoint : ∀ i ∈ s,
      ‖fderiv ℝ (fun x => T (p i (T.symm x))) (T 0)‖ ≤ B)
    (hcutoff : ell * (∑ i ∈ s, ‖fderiv ℝ (fun x => a i (T.symm x)) (T 0)‖) ≤ M) :
    let z := T (0 : E)
    let sigmaB := fun x => x + ∑ i ∈ s,
      a i (T.symm x) • (T (p i (T.symm x)) - x)
    let SB := fun x => T (S (T.symm x))
    ‖fderiv ℝ SB z - fderiv ℝ sigmaB z‖ ≤
      ((1 + η) * ec + 2 * η * B) / (1 - η) + 2 * η * M := by
  classical
  let z := T (0 : E)
  let ybar := ∑ i ∈ s, a i 0 • p i 0
  let K := fderiv ℝ T ybar
  let H := fderiv ℝ T.symm z
  let Ac := A.toContinuousLinearEquiv.toContinuousLinearMap
  let Ai := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let mu := 1 / (1 - η)
  let theta := ∑ i ∈ s, a i 0
  let sigma := fun x => x + ∑ i ∈ s, a i x • (p i x - x)
  let pB := fun i x => T (p i (T.symm x))
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hmu : 0 ≤ mu := div_nonneg zero_le_one hpos.le
  have hec : 0 ≤ ec := (norm_nonneg _).trans hcenter
  have htheta₁ : theta ≤ 1 := hsum
  have hybar : ybar ∈ U :=
    subpartition_sum_mem_convex s (fun i => a i 0) (fun i => p i 0)
      hU hzero hweight hsum hpoint
  have hdiff (u : E) (hu : u ∈ U) : DifferentiableAt ℝ T u :=
    (T.mdifferentiableAt (by simp) (hsource hu)).differentiableAt
  have haffine (u : E) (hu : u ∈ U) :
      ‖T u - T 0 - A (u - 0)‖ ≤ η * ‖u - 0‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le' hdiff hD hzero hu
  obtain ⟨hz, hback, hinverse⟩ :=
    T.inverse_bounds_on_image A hsource hzero rfl hη₀ hη hD haffine
  have hGamma : DifferentiableAt ℝ T.symm z :=
    (T.symm.mdifferentiableAt (by simp) hz).differentiableAt
  have hAc : ‖Ac‖ ≤ 1 := A.toLinearIsometry.norm_toContinuousLinearMap_le
  have hAi : ‖Ai‖ ≤ 1 := A.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hinvnorm (u : E) (hu : u ∈ U) : ‖fderiv ℝ T.symm (T u)‖ ≤ mu := by
    have herr := (hinverse (T u) ⟨u, hu, rfl⟩).2.2.1
    calc
      _ = ‖(fderiv ℝ T.symm (T u) - Ai) + Ai‖ := by rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ T.symm (T u) - Ai‖ + ‖Ai‖ := norm_add_le _ _
      _ ≤ η / (1 - η) + 1 := add_le_add herr hAi
      _ = (η + (1 - η)) / (1 - η) := by rw [add_div, div_self hpos.ne']
      _ = mu := by
        dsimp only [mu]
        congr 1
        ring
  have hH : ‖H‖ ≤ mu := hinvnorm 0 hzero
  have hK : ‖K‖ ≤ 1 + η := by
    calc
      _ = ‖(K - Ac) + Ac‖ := by rw [sub_add_cancel]
      _ ≤ ‖K - Ac‖ + ‖Ac‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add (hD ybar hybar) hAc
      _ = _ := add_comm _ _
  have hspread (u : E) (hu : u ∈ U) : ‖K - fderiv ℝ T u‖ ≤ 2 * η := by
    have heq : K - fderiv ℝ T u = (K - Ac) - (fderiv ℝ T u - Ac) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add (hD ybar hybar) (hD u hu)).trans_eq
      (by ring))
  have hright : (fderiv ℝ T 0).comp H = ContinuousLinearMap.id ℝ E := by
    have heq : (T ∘ T.symm) =ᶠ[𝓝 z] (id : E → E) := by
      filter_upwards [T.open_target.mem_nhds hz] with w hw
      exact T.apply_symm_apply hw
    have hTback : DifferentiableAt ℝ T (T.symm z) := by
      rw [hback]
      exact hdiff 0 hzero
    have hcomp := fderiv_comp z hTback hGamma
    rw [hback] at hcomp
    have hsame : fderiv ℝ (T ∘ T.symm) z = ContinuousLinearMap.id ℝ E := by
      simpa only [fderiv_id] using heq.fderiv_eq (𝕜 := ℝ)
    exact hcomp.symm.trans hsame
  have hidentity : ‖K.comp H - ContinuousLinearMap.id ℝ E‖ ≤ 2 * η * mu := by
    rw [← hright, ← ContinuousLinearMap.sub_comp]
    exact ((K - fderiv ℝ T 0).opNorm_comp_le H).trans
      (mul_le_mul (hspread 0 hzero) hH (norm_nonneg H) (by positivity))
  have hendpointChain (i : ι) (hi : i ∈ s) :
      (fderiv ℝ (p i) 0).comp H =
        (fderiv ℝ T.symm (T (p i 0))).comp (fderiv ℝ (pB i) z) := by
    let c := fun x => p i (T.symm x)
    have hpi : DifferentiableAt ℝ (p i) (T.symm z) := by
      rw [hback]
      exact hp i hi
    have hc : DifferentiableAt ℝ c z := hpi.comp z hGamma
    have hc0 : c z = p i 0 := by dsimp only [c]; rw [hback]
    have hcin : c z ∈ T.source := hc0.symm ▸ hsource (hpoint i hi)
    have hnear : ∀ᶠ x in 𝓝 z, c x ∈ T.source :=
      hc.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds hcin)
    have heq : (T.symm ∘ pB i) =ᶠ[𝓝 z] c := by
      filter_upwards [hnear] with x hx
      exact T.symm_apply_apply hx
    have hpBd : DifferentiableAt ℝ (pB i) z :=
      (T.mdifferentiableAt (by simp) hcin).differentiableAt.comp z hc
    have hpB0 : pB i z = T (p i 0) := congrArg T hc0
    have hTi : DifferentiableAt ℝ T.symm (pB i z) :=
      (T.symm.mdifferentiableAt (by simp) (T.map_source hcin)).differentiableAt
    have hleft := fderiv_comp z hTi hpBd
    rw [hpB0] at hleft
    have hsame := heq.fderiv_eq (𝕜 := ℝ)
    have hDc : fderiv ℝ c z = (fderiv ℝ (p i) 0).comp H := by
      change fderiv ℝ (p i ∘ T.symm) z = _
      rw [fderiv_comp z hpi hGamma, hback]
    exact hDc.symm.trans (hsame.symm.trans hleft)
  have hendpointNorm (i : ι) (hi : i ∈ s) :
      ‖(fderiv ℝ (p i) 0).comp H‖ ≤ B * mu := by
    rw [hendpointChain i hi]
    calc
      _ ≤ ‖fderiv ℝ T.symm (T (p i 0))‖ * ‖fderiv ℝ (pB i) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ mu * B :=
        mul_le_mul (hinvnorm (p i 0) (hpoint i hi)) (hendpoint i hi)
          (norm_nonneg _) hmu
      _ = _ := mul_comm _ _
  have hrem (i : ι) (hi : i ∈ s) :
      ‖K (p i 0) - (T (p i 0) - T 0)‖ ≤ 2 * η * ell := by
    have hlin : ‖(K - Ac) (p i 0)‖ ≤ η * ‖p i 0‖ :=
      ((K - Ac).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hD ybar hybar) (norm_nonneg _))
    have hmean : ‖T (p i 0) - T 0 - Ac (p i 0)‖ ≤ η * ‖p i 0‖ := by
      simpa only [Ac, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, sub_zero] using
        haffine (p i 0) (hpoint i hi)
    have heq : K (p i 0) - (T (p i 0) - T 0) =
        (K - Ac) (p i 0) - (T (p i 0) - T 0 - Ac (p i 0)) := by
      simp only [sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖(K - Ac) (p i 0)‖ + ‖T (p i 0) - T 0 - Ac (p i 0)‖ := norm_sub_le _ _
      _ ≤ η * ‖p i 0‖ + η * ‖p i 0‖ := add_le_add hlin hmean
      _ = 2 * η * ‖p i 0‖ := by ring
      _ ≤ 2 * η * ell := mul_le_mul_of_nonneg_left (hlength i hi) (by positivity)
  have hcut : (∑ i ∈ s, ‖fderiv ℝ (fun x => a i (T.symm x)) z‖ *
      ‖K (p i 0) - (T (p i 0) - T 0)‖) ≤ 2 * η * M := by
    calc
      _ ≤ ∑ i ∈ s, ‖fderiv ℝ (fun x => a i (T.symm x)) z‖ * (2 * η * ell) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hrem i hi) (norm_nonneg _)
      _ = 2 * η * (ell * ∑ i ∈ s, ‖fderiv ℝ (fun x => a i (T.symm x)) z‖) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ 2 * η * M := mul_le_mul_of_nonneg_left hcutoff (by positivity)
  have hend : (∑ i ∈ s, |a i 0| * ‖K - fderiv ℝ T (p i 0)‖ *
      ‖(fderiv ℝ (p i) 0).comp H‖) ≤ theta * (2 * η * B * mu) := by
    calc
      _ ≤ ∑ i ∈ s, a i 0 * (2 * η * B * mu) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_of_nonneg (hweight i hi)]
        have hm := mul_le_mul (hspread (p i 0) (hpoint i hi))
          (hendpointNorm i hi) (norm_nonneg _) (by positivity : 0 ≤ 2 * η)
        calc
          _ = a i 0 * (‖K - fderiv ℝ T (p i 0)‖ *
              ‖(fderiv ℝ (p i) 0).comp H‖) := mul_assoc _ _ _
          _ ≤ a i 0 * ((2 * η) * (B * mu)) :=
            mul_le_mul_of_nonneg_left hm (hweight i hi)
          _ = _ := by ring
      _ = theta * (2 * η * B * mu) := (Finset.sum_mul ..).symm
  have hc : ‖K‖ * ‖fderiv ℝ S 0 - fderiv ℝ sigma 0‖ * ‖H‖ ≤
      (1 + η) * ec * mu :=
    mul_le_mul (mul_le_mul hK hcenter (norm_nonneg _) (by positivity)) hH
      (norm_nonneg H) (mul_nonneg (by positivity) hec)
  have hi : |1 - theta| * ‖K.comp H - ContinuousLinearMap.id ℝ E‖ ≤
      (1 - theta) * (2 * η * mu) := by
    rw [abs_of_nonneg (sub_nonneg.mpr htheta₁)]
    exact mul_le_mul_of_nonneg_left hidentity (sub_nonneg.mpr htheta₁)
  have hcombine : (1 - theta) * (2 * η * mu) +
      theta * (2 * η * B * mu) ≤ 2 * η * B * mu := by
    have hfactor : (1 - theta) + theta * B ≤ B := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htheta₁) (sub_nonneg.mpr hB)]
    calc
      _ = (2 * η * mu) * ((1 - theta) + theta * B) := by ring
      _ ≤ (2 * η * mu) * B := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by ring
  have hraw := norm_fderiv_transition_weighted_update_sub_le
    s a p T T.symm S z hback rfl hGamma ha hp
    (fun i hi => hdiff (p i 0) (hpoint i hi)) hS hS0 (hdiff ybar hybar)
  dsimp only at hraw ⊢
  calc
    _ ≤ ‖K‖ * ‖fderiv ℝ S 0 - fderiv ℝ sigma 0‖ * ‖H‖ +
        |1 - theta| * ‖K.comp H - ContinuousLinearMap.id ℝ E‖ +
        (∑ i ∈ s, ‖fderiv ℝ (fun x => a i (T.symm x)) z‖ *
          ‖K (p i 0) - (T (p i 0) - T 0)‖) +
        ∑ i ∈ s, |a i 0| * ‖K - fderiv ℝ T (p i 0)‖ *
          ‖(fderiv ℝ (p i) 0).comp H‖ := hraw
    _ ≤ (1 + η) * ec * mu + (1 - theta) * (2 * η * mu) +
        2 * η * M + theta * (2 * η * B * mu) :=
      add_le_add (add_le_add (add_le_add hc hi) hcut) hend
    _ = (1 + η) * ec * mu +
        ((1 - theta) * (2 * η * mu) + theta * (2 * η * B * mu)) + 2 * η * M := by ring
    _ ≤ (1 + η) * ec * mu + 2 * η * B * mu + 2 * η * M := by
      exact add_le_add (add_le_add le_rfl hcombine) le_rfl
    _ = ((1 + η) * ec + 2 * η * B) / (1 - η) + 2 * η * M := by
      dsimp only [mu]
      ring

end WeightedTransition

end
