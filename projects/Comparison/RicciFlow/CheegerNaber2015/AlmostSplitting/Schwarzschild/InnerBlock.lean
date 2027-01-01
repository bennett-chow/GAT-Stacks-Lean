/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.AxialDistance

/-! # A Cartesian product block inside the original geodesic ball -/

noncomputable section

open Manifold Set Filter
open scoped Manifold Topology ENNReal RealInnerProductSpace ContDiff

namespace DifferentialGeometry.Schwarzschild

theorem metric_inner_le_blocks {m : ℝ} (hm : 0 < m) (z : chartDomain)
    (hr₁ : cartRadius m z.val ≤ 1) (v : Model) :
    (metric m hm).inner z v v ≤ (cartRadius m z.val / m) * ‖planeL v‖^2 +
      ‖polarL v‖^2 / polarSq z.val := by
  let r := cartRadius m z.val
  let s := polarSq z.val
  have hr : 0 < r := cartRadius_pos hm _
  have hs : 0 < s := z.property
  have hX : ‖planeL z.val‖ ^ 2 = 4*m*(r-m) := by
    dsimp [r]; rw [cartRadius_eq]; field_simp; ring
  have inner_le (a b : E2) : ⟪a,b⟫^2 ≤ ‖a‖^2 * ‖b‖^2 := by
    simpa only [sq,real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le a b
  have hX' := inner_le (planeL z.val) (planeL v)
  rw [hX] at hX'
  have hc : 0 ≤ (r+m)/(4*m^2*r) := by positivity
  have hplane : m/r * ‖planeL v‖^2 + ((r+m)/(4*m^2*r))*⟪planeL z.val,planeL v⟫^2 ≤
      (r/m)*‖planeL v‖^2 := by
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hX' hc) _).trans_eq
    field_simp; ring
  have hrem : 0 ≤ s*‖polarL v‖^2 - ⟪polarL z.val,polarL v⟫^2 := by
    rw [sub_nonneg]
    change _ ≤ polarSq z.val * _
    rw [polarSq_eq]
    simpa only [sq,real_inner_self_eq_norm_sq]
      using real_inner_mul_inner_self_le (polarL z.val) (polarL v)
  have hr₂ : r^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have hcoeff : r^2/s^2 ≤ 1/s^2 := div_le_div_of_nonneg_right hr₂ (by positivity)
  have hpol : r^2/s^2 * (s*‖polarL v‖^2-⟪polarL z.val,polarL v⟫^2) +
      (⟪polarL z.val,polarL v⟫/s)^2 ≤ ‖polarL v‖^2/s := by
    apply (add_le_add_left (mul_le_mul_of_nonneg_right hcoeff hrem) _).trans_eq
    field_simp; ring
  rw [metric_inner_decompose]
  exact (add_assoc ..).le.trans (add_le_add hplane hpol)

private theorem segment_edist {m C : ℝ} (hm : 0 < m) (p z : chartDomain)
    (d : Model) (hend : p.val + d = z.val)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, p.val + t • d ∈ chartDomain)
    (hspeed : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1),
      (metric m hm).inner ⟨p.val + t • d, hmem t (Ioo_subset_Icc_self ht)⟩ d d ≤ C ^ 2)
    (hC : 0 ≤ C) : riemannianEDistOf (metric m hm) p z ≤ ENNReal.ofReal C := by
  classical
  let raw (t : ℝ) := p.val + t • d
  let γ (t : ℝ) : chartDomain := if h : raw t ∈ chartDomain then ⟨raw t,h⟩ else p
  have hc : ContDiff ℝ ∞ raw := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hEq {t : ℝ} (ht : raw t ∈ chartDomain) : Subtype.val ∘ γ =ᶠ[𝓝 t] raw := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (chartDomain.isOpen.mem_nhds ht)]
      with s hs
    simp only [γ,Function.comp_apply,dite_eq_left (show raw s ∈ chartDomain from hs)]
  have hγ {t : ℝ} (ht : raw t ∈ chartDomain) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,Model) ∞ γ t :=
    (ContMDiffAt.subtypeVal_comp_iff chartDomain γ t).mp
      (hc.contMDiff.contMDiffAt.congr_of_eventuallyEq (hEq ht))
  have h0 : γ 0 = p := Subtype.ext ((hEq (hmem 0 ⟨le_rfl,zero_le_one⟩)).self_of_nhds.trans
    (by simp [raw]))
  have h1 : γ 1 = z := Subtype.ext ((hEq (hmem 1 ⟨zero_le_one,le_rfl⟩)).self_of_nhds.trans
    (by simpa only [raw,one_smul] using hend))
  have hb := Geometry.riemannianEDistOf_le_of_curve_speed_bound (metric m hm) zero_le_one
    (γ := γ) (fun t ht => ((hγ (hmem t ht)).of_le (by simp)).contMDiffWithinAt)
    (C := C) (fun t ht => ?_)
  · simpa only [h0,h1,sub_zero,ENNReal.ofReal_one,mul_one] using hb
  have hmem' := hmem t (Ioo_subset_Icc_self ht)
  have hd := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Model)) (U := chartDomain) (n := 1)).mdifferentiableAt
      one_ne_zero) ((hγ hmem').mdifferentiableAt (by simp)))
  change mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) (Subtype.val ∘ γ) t 1 =
    mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Model) Subtype.val (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) γ t 1) at hd
  rw [mfderiv_subtype_val_apply (I := 𝓘(ℝ,Model)) chartDomain] at hd
  have hder : HasDerivAt raw d t := by
    simpa only [raw,id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add p.val
  have ha := hder.congr_of_eventuallyEq (hEq hmem')
  have hv : mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) (Subtype.val ∘ γ) t 1 = d := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (Subtype.val ∘ γ) t 1 = _
    rw [fderiv_apply_one_eq_deriv,ha.deriv]
  rw [← hd,hv]
  have hgpt : γ t = ⟨_,hmem'⟩ := Subtype.ext (hEq hmem').self_of_nhds
  exact Real.sqrt_le_iff.mpr ⟨hC,hgpt.symm ▸ hspeed t ht⟩

theorem mem_ball_of_cartesian_block {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 64) (e : Direction)
    (z : chartDomain) (hX : ‖planeL z.val‖ ^ 2 ≤ m / 16)
    (hY : ‖polarL z.val - e.val‖ ≤ 1 / 64) :
    z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1/4) := by
  let p := boltLine e 0
  let d := z.val-p.val
  have hX₀ : planeL p.val = 0 := rfl
  have hY₀ : polarL p.val = e.val := by
    change Real.exp 0 • e.val = _; simp
  have hXd : planeL d = planeL z.val := by simp [d,hX₀]
  have hYd : polarL d = polarL z.val-e.val := by simp [d,hY₀]
  have hYt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1/2 ≤ ‖polarL (p.val + t • d)‖ := by
    rw [map_add,map_smul,hY₀,hYd]
    have he : ‖e.val‖ = 1 := by simp
    have h := norm_sub_le_norm_add e.val (t • (polarL z.val-e.val))
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (polarL z.val-e.val)),hY]
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p.val + t • d ∈ chartDomain := by
    change 0 < polarSq _
    rw [polarSq_eq]
    exact sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (hYt t ht))
  have hspeed (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (metric m hm).inner ⟨p.val + t • d, hmem t (Ioo_subset_Icc_self ht)⟩ d d ≤ (1/8:ℝ)^2 := by
    let q : chartDomain := ⟨p.val + t • d, hmem t (Ioo_subset_Icc_self ht)⟩
    have htX : ‖planeL q.val‖^2 ≤ m/16 := by
      change ‖planeL (p.val + t • d)‖^2 ≤ _
      rw [map_add,map_smul,hX₀,zero_add,hXd,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,mul_pow]
      apply le_trans _ hX
      have hts : t^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ht.2.le ht.1.le]
      exact mul_le_of_le_one_left (sq_nonneg _) hts
    have hr : cartRadius m q.val ≤ 1/32 := by
      rw [cartRadius_eq]
      have hdiv : ‖planeL q.val‖^2/(4*m) ≤ 1/64 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hplane : (cartRadius m q.val / m)*‖planeL d‖^2 ≤ 1/512 := by
      rw [hXd]
      have h := mul_le_mul_of_nonneg_left hX (div_nonneg (cartRadius_pos hm q.val).le hm.le)
      apply h.trans
      field_simp
      linarith only [hr]
    have hs : 1/4 ≤ polarSq q.val := by
      rw [polarSq_eq]
      have h := hYt t (Ioo_subset_Icc_self ht)
      change 1/2 ≤ ‖polarL q.val‖ at h
      nlinarith [sq_nonneg (‖polarL q.val‖-1/2)]
    have hpolar : ‖polarL d‖^2 / polarSq q.val ≤ 1/1024 := by
      rw [hYd,div_le_iff₀ (show 0 < polarSq q.val from q.property)]
      have hh := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/64)).mpr hY
      linarith
    exact (metric_inner_le_blocks hm q (hr.trans (by norm_num)) d).trans (by linarith)
  have h := segment_edist hm p z d (by simp [d]) hmem hspeed (by norm_num)
  change riemannianEDistOf (metric m hm) p z < ENNReal.ofReal (1/4:ℝ)
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num))

end DifferentialGeometry.Schwarzschild
