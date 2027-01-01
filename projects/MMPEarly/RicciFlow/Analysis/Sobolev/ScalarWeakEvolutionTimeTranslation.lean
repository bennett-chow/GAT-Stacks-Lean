/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalEstimate
import DifferentialGeometry.Analysis.Integration.Lp.Steklov

/-!
# Localized time translations of scalar weak evolution

The native dual mass and the actual moving physical mass control the squared
spatial L² increments of the original trajectory on the truncated time slab.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section Restriction
variable {Y : Type*} [NormedAddCommGroup Y]

private lemma norm_toLp_mono_measure {f : ℝ → Y} {μ ν : Measure ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) (hν : ν ≤ μ) :
    ‖hg.toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hν)

private lemma zero_extension_norm {f : ℝ → Y} {lo hi : ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc lo hi))) :
    ∃ hz : MemLp ((Icc lo hi).indicator f) 2 volume,
      ‖hz.toLp ((Icc lo hi).indicator f)‖ = ‖hf.toLp f‖ := by
  refine ⟨(memLp_indicator_iff_restrict measurableSet_Icc).mpr hf, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc]

private lemma shifted_ae {f g : ℝ → Y} {lo hi h : ℝ} (hh : 0 ≤ h)
    (he : f =ᵐ[volume.restrict (Icc lo hi)] g) :
    (fun r => f (r + h)) =ᵐ[volume.restrict (Icc lo (hi - h))] (fun r => g (r + h)) := by
  have hz := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp he
  have hs := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hz
  filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_Icc] with r hr hri
  have ht : r + h ∈ Icc lo hi := ⟨by linarith [hri.1], by linarith [hri.2]⟩
  simpa only [Function.comp_def, indicator_of_mem ht] using hr

private lemma shifted_memLp {f : ℝ → Y} {lo hi h : ℝ} (hh : 0 ≤ h)
    (hf : MemLp f 2 (volume.restrict (Icc lo hi))) :
    ∃ hs : MemLp (fun r => f (r + h)) 2 (volume.restrict (Icc lo (hi - h))),
      ‖hs.toLp (fun r => f (r + h))‖ ≤ ‖hf.toLp f‖ := by
  obtain ⟨hz, hn⟩ := zero_extension_norm hf
  let z := (Icc lo hi).indicator f
  have ht : MemLp (fun r => z (r + h)) 2 volume :=
    hz.comp_measurePreserving (measurePreserving_add_right volume h)
  have he : (fun r => z (r + h)) =ᵐ[volume.restrict (Icc lo (hi - h))] (fun r => f (r + h)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have ht : r + h ∈ Icc lo hi := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact indicator_of_mem ht f
  have hs := (ht.restrict (Icc lo (hi - h))).ae_eq he
  refine ⟨hs, ?_⟩
  have heq := MemLp.toLp_congr (ht.restrict (Icc lo (hi - h))) hs he
  rw [← heq]
  calc
    _ ≤ ‖ht.toLp (fun r => z (r + h))‖ :=
      norm_toLp_mono_measure ht _ Measure.restrict_le_self
    _ = ‖hz.toLp z‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      exact eLpNorm_comp_measurePreserving hz.aestronglyMeasurable
        (measurePreserving_add_right volume h)
    _ = ‖hf.toLp f‖ := hn

private lemma slab_restrict_memLp {f : ℝ → Y} {lo hi h : ℝ} (hh : 0 ≤ h)
    (hf : MemLp f 2 (volume.restrict (Icc lo hi))) :
    ∃ hs : MemLp f 2 (volume.restrict (Icc lo (hi - h))),
      ‖hs.toLp f‖ ≤ ‖hf.toLp f‖ := by
  have hμ : volume.restrict (Icc lo (hi - h)) ≤ volume.restrict (Icc lo hi) :=
    Measure.restrict_mono (show Icc lo (hi - h) ⊆ Icc lo hi from
      fun r hr => ⟨hr.1, by linarith [hr.2]⟩) le_rfl
  exact ⟨hf.mono_measure hμ, norm_toLp_mono_measure hf _ hμ⟩

end Restriction

section Primitive
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma primitive_increment_memLp {lo hi h : ℝ} (hh : 0 ≤ h)
    (p q : ℝ → Y) (hq : MemLp q 2 (volume.restrict (Icc lo hi)))
    (hp : ∀ r ∈ Icc lo (hi - h), p (r + h) - p r = ∫ s in r..r + h, q s) :
    ∃ hd : MemLp (fun r => p (r + h) - p r) 2 (volume.restrict (Icc lo (hi - h))),
      ‖hd.toLp (fun r => p (r + h) - p r)‖ ≤ h * ‖hq.toLp q‖ := by
  obtain ⟨hz, hzn⟩ := zero_extension_norm hq
  let Q : Lp Y 2 (volume : Measure ℝ) := hz.toLp ((Icc lo hi).indicator q)
  let S : Lp Y 2 (volume : Measure ℝ) := h • Lp.steklovAverage h Q
  have hSn : ‖S‖ ≤ h * ‖hq.toLp q‖ := by
    calc
      _ = h * ‖Lp.steklovAverage h Q‖ := by
        change ‖h • Lp.steklovAverage h Q‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      _ ≤ h * ‖Q‖ := mul_le_mul_of_nonneg_left (Lp.norm_steklovAverage_le h Q) hh
      _ = _ := by rw [show ‖Q‖ = ‖hq.toLp q‖ from hzn]
  have hS : S =ᵐ[volume] (fun r => ∫ s in r..r + h, Q s) := by
    by_cases he : h = 0
    · subst h
      filter_upwards [Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure ℝ))] with r hr
      simpa only [S, zero_smul, add_zero, intervalIntegral.integral_same, Pi.zero_apply] using hr
    filter_upwards [Lp.coeFn_smul h (Lp.steklovAverage h Q),
      Lp.coeFn_steklovAverage h Q] with r hs ha
    rw [show S r = h • (Lp.steklovAverage h Q) r from hs, ha]
    simp only [TimeSobolev.steklovAverage, smul_smul, mul_inv_cancel₀ he, one_smul]
  have hQi (r : ℝ) (hr : r ∈ Icc lo (hi - h)) :
      (∫ s in r..r + h, Q s) = ∫ s in r..r + h, q s := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae hz.coeFn_toLp,
      ae_restrict_mem measurableSet_uIoc] with s hs hsi
    have hsi' : s ∈ Ioc r (r + h) := by
      simpa only [uIoc_of_le (le_add_of_nonneg_right hh)] using hsi
    have hsk : s ∈ Icc lo hi := ⟨by linarith [hr.1, hsi'.1], by linarith [hr.2, hsi'.2]⟩
    exact hs.trans (indicator_of_mem hsk q)
  have he : S =ᵐ[volume.restrict (Icc lo (hi - h))] fun r => p (r + h) - p r := by
    filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem measurableSet_Icc] with r hs hr
    exact hs.trans ((hQi r hr).trans (hp r hr).symm)
  have hd := ((Lp.memLp S).restrict (Icc lo (hi - h))).ae_eq he
  refine ⟨hd, ?_⟩
  rw [← MemLp.toLp_congr ((Lp.memLp S).restrict (Icc lo (hi - h))) hd he]
  exact (norm_toLp_mono_measure (Lp.memLp S) _ Measure.restrict_le_self).trans
    (by simpa only [Lp.toLp_coeFn] using hSn)

end Primitive

section Norms
variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private lemma realization_memLp {μ : Measure ℝ} (i : X →L[ℝ] L)
    (hi : ∀ x, ‖i x‖ ≤ ‖x‖) (V : Lp X 2 μ) (u : ℝ → L)
    (ha : u =ᵐ[μ] fun r => i (V r)) :
    ∃ hu : MemLp u 2 μ, ‖hu.toLp u‖ ≤ ‖V‖ := by
  have hu := (i.comp_memLp V).ae_eq ha.symm
  refine ⟨hu, Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hu.coeFn_toLp, ha] with r hr he
  rw [hr, he]
  exact hi _

private lemma increment_memLp {Y : Type*} [NormedAddCommGroup Y]
    {lo hi h : ℝ} (hh : 0 ≤ h) {u : ℝ → Y}
    (hu : MemLp u 2 (volume.restrict (Icc lo hi))) :
    ∃ hd : MemLp (fun r => u (r + h) - u r) 2 (volume.restrict (Icc lo (hi - h))),
      ‖hd.toLp (fun r => u (r + h) - u r)‖ ≤ 2 * ‖hu.toLp u‖ := by
  obtain ⟨hs, hsn⟩ := shifted_memLp hh hu
  obtain ⟨hr, hrn⟩ := slab_restrict_memLp hh hu
  refine ⟨hs.sub hr, ?_⟩
  change ‖hs.toLp (fun r => u (r + h)) - hr.toLp u‖ ≤ _
  exact (norm_sub_le _ _).trans (by linarith)

private lemma bilinear_integral_bound {μ : Measure ℝ}
    (B : ℝ → X →L[ℝ] L →L[ℝ] ℝ)
    (hB : ∀ x y, AEStronglyMeasurable (fun r => B r x y) μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ r ∂μ, ‖B r‖ ≤ C)
    {f : ℝ → X} {g : ℝ → L} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ r, B r (f r) (g r) ∂μ‖ ≤ C * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have he : (∫ r, B r (f r) (g r) ∂μ) =
      ∫ r, B r (hf.toLp f r) (hg.toLp g r) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with r hr hs
    rw [hr, hs]
  rw [he]
  exact norm_integral_bilinear_le_lp_norm B hB hC hb _ _

end Norms

section MovingIncrement
variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private lemma moving_increment_estimate {lo hi h : ℝ} (hlt : lo < hi) (hh : 0 ≤ h)
    (i : X →L[ℝ] L) (hiNorm : ∀ x, ‖i x‖ ≤ ‖x‖)
    (J : Icc lo hi → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    {NJ : ℝ} (hNJ : 0 ≤ NJ) (hJb : ∀ t, ‖J t‖ ≤ NJ)
    (hJlip : ∀ s t, ‖J t - J s‖ ≤ NJ * |(t : ℝ) - (s : ℝ)|)
    (V : Lp X 2 (volume.restrict (Icc lo hi))) (u : Icc lo hi → L)
    (ha : (fun r => u (projIcc lo hi hlt.le r)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => i (V r)))
    (p : Icc lo hi → X →L[ℝ] ℝ) (q : ℝ → X →L[ℝ] ℝ)
    (hq : MemLp q 2 (volume.restrict (Icc lo hi)))
    (hp : ∀ t b, p t b = J t (u t) (i b))
    (hFTC : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi,
      p (projIcc lo hi hlt.le b) - p (projIcc lo hi hlt.le a) = ∫ r in a..b, q r) :
    let pt := projIcc lo hi hlt.le
    let ν := volume.restrict (Icc lo (hi - h))
    let δ := fun r => u (pt (r + h)) - u (pt r)
    ∃ hδ : MemLp δ 2 ν,
      ‖hδ.toLp δ‖ ≤ 2 * ‖V‖ ∧
      Integrable (fun r => J (pt r) (δ r) (δ r)) ν ∧
      (∫ r, J (pt r) (δ r) (δ r) ∂ν) ≤
        2 * h * (‖hq.toLp q‖ * ‖V‖ + NJ * ‖V‖ ^ 2) := by
  dsimp only
  let pt := projIcc lo hi hlt.le
  let ν := volume.restrict (Icc lo (hi - h))
  let U := fun r => u (pt r)
  let δ := fun r => U (r + h) - U r
  let dV := fun r => V (r + h) - V r
  let dP := fun r => p (pt (r + h)) - p (pt r)
  have hsubset : Icc lo (hi - h) ⊆ Icc lo hi := fun r hr =>
    ⟨hr.1, by linarith [hr.2]⟩
  have hshift (r : ℝ) (hr : r ∈ Icc lo (hi - h)) : r + h ∈ Icc lo hi :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨hU, hUn⟩ := realization_memLp i hiNorm V U ha
  obtain ⟨hδ, hδn⟩ := increment_memLp hh hU
  have hδn' : ‖hδ.toLp δ‖ ≤ 2 * ‖V‖ := hδn.trans (by gcongr)
  obtain ⟨hdV, hdVn⟩ := increment_memLp hh (Lp.memLp V)
  have hdVn' : ‖hdV.toLp dV‖ ≤ 2 * ‖V‖ := by
    simpa only [Lp.toLp_coeFn] using hdVn
  obtain ⟨hUs, hUsn⟩ := shifted_memLp hh hU
  have hUsn' : ‖hUs.toLp (fun r => U (r + h))‖ ≤ ‖V‖ := hUsn.trans hUn
  obtain ⟨hdP, hdPn⟩ := primitive_increment_memLp hh (fun r => p (pt r)) q hq
    (fun r hr => hFTC r (hsubset hr) (r + h) (hshift r hr))
  let B : (X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)
  have hBc (x : X →L[ℝ] ℝ) (y : X) :
      AEStronglyMeasurable (fun _ : ℝ => B x y) ν := aestronglyMeasurable_const
  have hBb : ∀ᵐ r ∂ν, ‖B‖ ≤ (1 : ℝ) := ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le
  have hPi : Integrable (fun r => dP r (dV r)) ν :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B) hBc hBb hdP hdV
  have hPb : ‖∫ r, dP r (dV r) ∂ν‖ ≤ ‖hdP.toLp dP‖ * ‖hdV.toLp dV‖ := by
    simpa only [B, ContinuousLinearMap.id_apply, one_mul] using
      bilinear_integral_bound (fun _ => B) hBc zero_le_one hBb hdP hdV
  let Q := fun r => J (pt (r + h)) - J (pt r)
  have hQc : Continuous Q :=
    (hJ.comp (continuous_projIcc.comp (continuous_id.add continuous_const))).sub
      (hJ.comp continuous_projIcc)
  have hQmeas (x y : L) : AEStronglyMeasurable (fun r => Q r x y) ν :=
    ((hQc.clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable
  have hQb : ∀ᵐ r ∂ν, ‖Q r‖ ≤ NJ * h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hbound := hJlip (pt r) (pt (r + h))
    simpa only [Q, pt, projIcc_of_mem hlt.le (hsubset hr),
      projIcc_of_mem hlt.le (hshift r hr), add_sub_cancel_left, abs_of_nonneg hh] using hbound
  have hQi : Integrable (fun r => Q r (U (r + h)) (δ r)) ν :=
    integrable_bilinear_of_apply_aestronglyMeasurable Q hQmeas hQb hUs hδ
  have hQbound : ‖∫ r, Q r (U (r + h)) (δ r) ∂ν‖ ≤
      (NJ * h) * (‖hUs.toLp (fun r => U (r + h))‖ * ‖hδ.toLp δ‖) :=
    bilinear_integral_bound Q hQmeas (mul_nonneg hNJ hh) hQb hUs hδ
  have hJmeas (x y : L) : AEStronglyMeasurable (fun r => J (pt r) x y) ν :=
    (((hJ.comp continuous_projIcc).clm_apply continuous_const).clm_apply
      continuous_const).aestronglyMeasurable
  have hEi : Integrable (fun r => J (pt r) (δ r) (δ r)) ν :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun r => J (pt r)) hJmeas
      (ae_of_all _ fun r => hJb (pt r)) hδ hδ
  have he : (fun r => J (pt r) (δ r) (δ r)) =ᵐ[ν]
      (fun r => dP r (dV r) - Q r (U (r + h)) (δ r)) := by
    have ha0 := ae_mono (Measure.restrict_mono hsubset le_rfl) ha
    filter_upwards [ha0, shifted_ae hh ha] with r hr hs
    have hid : i (dV r) = δ r := by
      change i (V (r + h) - V r) = U (r + h) - U r
      rw [map_sub, ← hs, ← hr]
    change J (pt r) (U (r + h) - U r) (δ r) =
      (p (pt (r + h)) - p (pt r)) (dV r) -
        (J (pt (r + h)) - J (pt r)) (U (r + h)) (δ r)
    simp only [sub_apply, hp, hid, map_sub]
    ring
  refine ⟨hδ, hδn', hEi, ?_⟩
  calc
    _ = (∫ r, dP r (dV r) ∂ν) - ∫ r, Q r (U (r + h)) (δ r) ∂ν :=
      (integral_congr_ae he).trans (integral_sub hPi hQi)
    _ ≤ ‖∫ r, dP r (dV r) ∂ν‖ + ‖∫ r, Q r (U (r + h)) (δ r) ∂ν‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [le_abs_self (∫ r, dP r (dV r) ∂ν),
        neg_abs_le (∫ r, Q r (U (r + h)) (δ r) ∂ν)]
    _ ≤ (h * ‖hq.toLp q‖) * (2 * ‖V‖) +
        (NJ * h) * (‖V‖ * (2 * ‖V‖)) := by
      apply add_le_add
      · exact hPb.trans (mul_le_mul hdPn hdVn' (norm_nonneg _) (by positivity))
      · exact hQbound.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hUsn' hδn' (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hNJ hh))
    _ = _ := by ring

end MovingIncrement

private lemma rate_algebra {h f v Nq NJ q : ℝ} (hh : 0 ≤ h)
    (hv : 0 ≤ v) (hNq : 1 ≤ Nq) (hNJ : 0 ≤ NJ) (hqn : q ≤ Nq * (f + v)) :
    2 * h * (q * v + NJ * v ^ 2) ≤ 4 * (Nq + NJ + 1) * h * (f ^ 2 + v ^ 2) := by
  have hprod := mul_le_mul_of_nonneg_right hqn hv
  have hfv : 2 * f * v ≤ f ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (f - v)]
  have hsum : q * v + NJ * v ^ 2 ≤ 2 * (Nq + NJ + 1) * (f ^ 2 + v ^ 2) := by
    nlinarith [mul_nonneg (show 0 ≤ Nq by linarith) (sub_nonneg.mpr hfv),
      mul_nonneg hNJ (sq_nonneg f), sq_nonneg f, sq_nonneg v]
  have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hh)
  nlinarith

private lemma right_rate_limit {T N D : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hb : ∀ h ∈ Icc (0 : ℝ) T, 0 ≤ f h ∧ f h ≤ N * h * D) :
    Tendsto f (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [Ico_mem_nhdsGE hT] with h hh
    exact (hb h ⟨hh.1, hh.2.le⟩).1
  · filter_upwards [Ico_mem_nhdsGE hT] with h hh
    exact (hb h ⟨hh.1, hh.2.le⟩).2
  · have ht := ((tendsto_const_nhds.mul (tendsto_id.mono_left inf_le_left)).mul_const D :
      Tendsto (fun h : ℝ => N * h * D) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (N * 0 * D)))
    convert ht using 1 <;> first | rfl | simp only [mul_zero, zero_mul]

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma weighted_mem (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : Continuous ρ) {A : ℝ} (ha : ∀ x, |ρ x| ≤ A)
    {f : M → ℝ} (hf : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => ρ x * f x) 2 (riemannianVolumeMeasure I M g) :=
  (memLp_top_of_bound hρ.aestronglyMeasurable A
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul hf

omit [T2Space M] [SigmaCompactSpace M] in
private lemma weighted_sq_integrable {μ : Measure M} {ρ f : M → ℝ}
    (hf : MemLp (fun x => ρ x * f x) 2 μ) :
    Integrable (fun x => (ρ x) ^ 2 * (f x) ^ 2) μ := by
  simpa only [mul_pow] using hf.integrable_sq

private lemma cutoff_core_mass (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ K : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ a, ‖K a‖ ^ 2 = ∫ x, (ρ x) ^ 2 * (scalarH1ToL2 g a x) ^ 2
        ∂riemannianVolumeMeasure I M g := by
  obtain ⟨A, B, hA, hB, ha, hb⟩ := exists_scalarH1Mul_bounds_of_compactSupport g ρ hρ hc
  let K := (scalarH1ToL2 g).comp (scalarH1Mul g ρ hρ A B hA hB ha hb)
  refine ⟨K, fun a => ?_⟩
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g ρ hρ A B hA hB ha hb a
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have hae : K a =ᵐ[riemannianVolumeMeasure I M g] fun x => ρ x * scalarH1ToL2 g a x := by
    change scalarH1ToL2 g (scalarH1Mul g ρ hρ A B hA hB ha hb a) =ᵐ[_] _
    rw [he]
    exact hp.coeFn_toLp
  filter_upwards [hae] with x hx
  simp only [Real.inner_apply, hx]
  ring

private lemma base_increment_integrable (g₀ : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ)
    {lo hi h : ℝ} (hlt : lo < hi) (hh : 0 ≤ h)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (u : Icc lo hi → Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (ha : (fun r => u (projIcc lo hi hlt.le r)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => scalarH1ToL2 g₀ (V r))) :
    Integrable (fun r => ∫ x, (ρ x) ^ 2 *
      (u (projIcc lo hi hlt.le (r + h)) x - u (projIcc lo hi hlt.le r) x) ^ 2
        ∂riemannianVolumeMeasure I M g₀) (volume.restrict (Icc lo (hi - h))) := by
  obtain ⟨K, hK⟩ := cutoff_core_mass g₀ ρ hρ hc
  obtain ⟨hd, _⟩ := increment_memLp hh (Lp.memLp V)
  have hKi := (K.comp_memLp (hd.toLp (fun r => V (r + h) - V r))).norm.integrable_sq
  apply hKi.congr
  have hsub : Icc lo (hi - h) ⊆ Icc lo hi := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  filter_upwards [hd.coeFn_toLp, ae_mono (Measure.restrict_mono hsub le_rfl) ha,
    shifted_ae hh ha] with r hr h0 h1
  simp only [Function.comp_apply]
  rw [hr, hK]
  apply integral_congr_ae
  have he := Lp.coeFn_sub (scalarH1ToL2 g₀ (V (r + h))) (scalarH1ToL2 g₀ (V r))
  rw [map_sub]
  filter_upwards [he] with x hx
  rw [hx, h0, h1]
  rfl

omit [I.Boundaryless] in
private lemma weighted_volume_bound (g₀ g : SmoothRiemannianMetric I M)
    {C : ℝ} (he : MetricUniformEquivalentOn (univ : Set M) g₀ g C)
    {f : M → ℝ} (hf : Integrable f (riemannianVolumeMeasure I M g))
    (hpos : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g₀) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  have hs := metricUniformEquivalentOn_symm he
  have hm := volumeMeasure_le g g₀ (lt_of_lt_of_le zero_lt_one he.1)
    (fun x v => (hs.2 x (mem_univ x) v).2)
  have hb := integral_mono_measure hm (ae_of_all _ hpos)
    (hf.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul] using hb

/- The transparent abbreviation scopes the full dependent L² family during elaboration. -/
private abbrev timeTranslationConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (_hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (_hρc : HasCompactSupport ρ) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (F : Lp L 2 ν) (V : Lp X 2 ν) (u : K → L),
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) →
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) →
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      let Δ := fun h r => u (pt (r + h)) - u (pt r)
      let δ := fun h r x => u (pt (r + h)) x - u (pt r) x
      let Kₕ := fun h => Icc lo (hi - h)
      let νₕ := fun h => volume.restrict (Kₕ h)
      let Err₀ := fun h r => ∫ x, (ρ x) ^ 2 * (δ h r x) ^ 2 ∂μ₀
      let Err := fun h r => ∫ x, (ρ x) ^ 2 * (δ h r x) ^ 2 ∂μ r
      (∀ h ∈ Icc (0 : ℝ) (hi - lo),
        (∀ r : ℝ,
          MemLp (fun x => ρ x * δ h r x) 2 μ₀ ∧
          MemLp (fun x => ρ x * δ h r x) 2 (μ r) ∧
          Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) μ₀ ∧
          Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) (μ r) ∧
          0 ≤ Err₀ h r ∧ 0 ≤ Err h r) ∧
        ∃ hΔ : MemLp (Δ h) 2 (νₕ h),
          ‖hΔ.toLp (Δ h)‖ ≤ 2 * ‖V‖ ∧
          Integrable (Err₀ h) (νₕ h) ∧ Integrable (Err h) (νₕ h) ∧
          0 ≤ (∫ r in Kₕ h, Err₀ h r) ∧
          0 ≤ (∫ r in Kₕ h, Err h r) ∧
          (∫ r in Kₕ h, Err₀ h r) ≤ N * h * (‖F‖ ^ 2 + ‖V‖ ^ 2) ∧
          (∫ r in Kₕ h, Err h r) ≤ N * h * (‖F‖ ^ 2 + ‖V‖ ^ 2)) ∧
      Tendsto (fun h => ∫ r in Kₕ h, Err₀ h r) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) ∧
      Tendsto (fun h => ∫ r in Kₕ h, Err h r) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0)

/-- Compact spatial localization of a native weak evolution has squared time-translation
errors of order the time step, in both the fixed and actual moving volume measures. -/
theorem scalarWeakEvolutionTimeTranslation
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
    timeTranslationConclusion g₀ hg hlt hKD hb hpde ρ hρ hρc
 := by
  unfold timeTranslationConclusion
  dsimp only
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let χ := fun x => (ρ x) ^ 2
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hρ.pow 2
  have hχc : HasCompactSupport χ := by
    have he : χ = ρ * ρ := by funext x; exact pow_two _
    rw [he]
    exact hρc.mul_right
  obtain ⟨A, B, hA, hB, ha, hgrad, Nq, hNq, hdual⟩ :=
    scalarWeakEvolutionLocalDual g₀ hg hlt hKD hb χ hχ hχc
  obtain ⟨NJ, J, R, hNJ, hJR, hJRB, hJ, _, _, _, hJlip, _, _⟩ :=
    scalarMetricCompactMassDerivative g₀ hg hlt hKD hb hpde χ hχ hχc
  let c := Real.sqrt (C ^ Module.finrank ℝ E)
  let Dq := 4 * (Nq + NJ + 1)
  let N := (1 + c) * Dq
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hDq : 1 ≤ Dq := by dsimp [Dq]; linarith
  have hN : 1 ≤ N := by dsimp [N]; nlinarith
  refine ⟨N, hN, ?_⟩
  intro F V u huc hae hw
  let Δ := fun h r => u (pt (r + h)) - u (pt r)
  let δ := fun h r x => u (pt (r + h)) x - u (pt r) x
  let Kₕ := fun h => Icc lo (hi - h)
  let νₕ := fun h => volume.restrict (Kₕ h)
  let Err₀ := fun h r => ∫ x, (ρ x) ^ 2 * (δ h r x) ^ 2 ∂μ₀
  let Err := fun h r => ∫ x, (ρ x) ^ 2 * (δ h r x) ^ 2 ∂μ r
  obtain ⟨p, q, hpp, _, _, _, _, hp, hq, _, hqn, w, _, _, _, _, hFTC⟩ :=
    hdual F V u huc hae hw
  have hpJ (t : K) (b : X) : p t b = J t (u t) (scalarH1ToL2 g₀ b) := by
    rw [(hpp t b).2, (hJR t (u t) (scalarH1ToL2 g₀ b)).2.2.1]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hvol (r : ℝ) : μ r ≤ ENNReal.ofReal c • μ₀ :=
    volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
      (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
  have habs (r : ℝ) : μ r ≪ μ₀ := Measure.absolutelyContinuous_of_le_smul (hvol r)
  obtain ⟨Ar, _, _, _, har, _⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ ρ hρ hρc
  have hsp (h r : ℝ) :
      MemLp (fun x => ρ x * δ h r x) 2 μ₀ ∧
      MemLp (fun x => ρ x * δ h r x) 2 (μ r) ∧
      Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) μ₀ ∧
      Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) (μ r) ∧
      0 ≤ Err₀ h r ∧ 0 ≤ Err h r := by
    have hf := (Lp.memLp (u (pt (r + h)))).sub (Lp.memLp (u (pt r)))
    have hm := weighted_mem g₀ ρ hρ.continuous har hf
    have hn := hm.of_measure_le_smul ENNReal.ofReal_ne_top (hvol r)
    refine ⟨hm, hn, weighted_sq_integrable hm, weighted_sq_integrable hn, ?_, ?_⟩ <;>
      exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hEJ (h r : ℝ) : Err h r = J (pt r) (Δ h r) (Δ h r) := by
    rw [(hJR (pt r) (Δ h r) (Δ h r)).2.2.1]
    apply integral_congr_ae
    filter_upwards [habs r (Lp.coeFn_sub (u (pt (r + h))) (u (pt r)))] with x hx
    change (ρ x) ^ 2 * (δ h r x) ^ 2 = χ x * (Δ h r) x * (Δ h r) x
    rw [show (Δ h r) x = δ h r x from hx]
    dsimp only [χ]
    ring
  have hcompare (h r : ℝ) : Err₀ h r ≤ c * Err h r :=
    weighted_volume_bound g₀ (g (pt r)) (hb _ (pt r).property) (hsp h r).2.2.2.1
      (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmain : (∀ h ∈ Icc (0 : ℝ) (hi - lo),
        (∀ r : ℝ,
          MemLp (fun x => ρ x * δ h r x) 2 μ₀ ∧
          MemLp (fun x => ρ x * δ h r x) 2 (μ r) ∧
          Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) μ₀ ∧
          Integrable (fun x => (ρ x) ^ 2 * (δ h r x) ^ 2) (μ r) ∧
          0 ≤ Err₀ h r ∧ 0 ≤ Err h r) ∧
        ∃ hΔ : MemLp (Δ h) 2 (νₕ h),
          ‖hΔ.toLp (Δ h)‖ ≤ 2 * ‖V‖ ∧
          Integrable (Err₀ h) (νₕ h) ∧ Integrable (Err h) (νₕ h) ∧
          0 ≤ (∫ r in Kₕ h, Err₀ h r) ∧
          0 ≤ (∫ r in Kₕ h, Err h r) ∧
          (∫ r in Kₕ h, Err₀ h r) ≤ N * h * (‖F‖ ^ 2 + ‖V‖ ^ 2) ∧
          (∫ r in Kₕ h, Err h r) ≤ N * h * (‖F‖ ^ 2 + ‖V‖ ^ 2)) := by
    intro h hh
    refine ⟨hsp h, ?_⟩
    obtain ⟨hΔ, hΔn, hEi, hEb⟩ := moving_increment_estimate hlt hh.1
      (scalarH1ToL2 g₀) (norm_scalarH1ToL2_apply_le g₀) J hJ hNJ
      (fun t => (hJRB t).1) hJlip V u hae p q hq hpJ hFTC
    have hEi' : Integrable (Err h) (νₕ h) := hEi.congr (ae_of_all _ fun r => (hEJ h r).symm)
    have hE0i : Integrable (Err₀ h) (νₕ h) :=
      base_increment_integrable g₀ ρ hρ hρc hlt hh.1 V u hae
    have hEb' : (∫ r in Kₕ h, Err h r) ≤ Dq * h * (‖F‖ ^ 2 + ‖V‖ ^ 2) := by
      rw [show (∫ r in Kₕ h, Err h r) =
          ∫ r in Kₕ h, J (pt r) (Δ h r) (Δ h r) from
        integral_congr_ae (ae_of_all _ (hEJ h))]
      apply hEb.trans
      exact rate_algebra hh.1 (norm_nonneg V) hNq hNJ hqn
    have h0b : (∫ r in Kₕ h, Err₀ h r) ≤ c * ∫ r in Kₕ h, Err h r := by
      rw [← integral_const_mul]
      exact integral_mono hE0i (hEi'.const_mul c) (hcompare h)
    refine ⟨hΔ, hΔn, hE0i, hEi', ?_, ?_, ?_, ?_⟩
    · exact integral_nonneg (fun r => (hsp h r).2.2.2.2.1)
    · exact integral_nonneg (fun r => (hsp h r).2.2.2.2.2)
    · apply (h0b.trans (mul_le_mul_of_nonneg_left hEb' hc)).trans
      have hnon : 0 ≤ Dq * h * (‖F‖ ^ 2 + ‖V‖ ^ 2) :=
        mul_nonneg (mul_nonneg (zero_le_one.trans hDq) hh.1)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      dsimp only [N]
      nlinarith
    · apply hEb'.trans
      have hnon : 0 ≤ c * (Dq * h * (‖F‖ ^ 2 + ‖V‖ ^ 2)) :=
        mul_nonneg hc (mul_nonneg (mul_nonneg (zero_le_one.trans hDq) hh.1)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      dsimp only [N]
      nlinarith
  refine ⟨hmain, ?_, ?_⟩
  · apply right_rate_limit (sub_pos.mpr hlt) (N := N) (D := ‖F‖ ^ 2 + ‖V‖ ^ 2)
    intro h hh
    obtain ⟨_, hΔ, _, _, _, h0, _, h1, _⟩ := hmain h hh
    exact ⟨h0, h1⟩
  · apply right_rate_limit (sub_pos.mpr hlt) (N := N) (D := ‖F‖ ^ 2 + ‖V‖ ^ 2)
    intro h hh
    obtain ⟨_, hΔ, _, _, _, _, h0, _, h1⟩ := hmain h hh
    exact ⟨h0, h1⟩

end Geometry
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
