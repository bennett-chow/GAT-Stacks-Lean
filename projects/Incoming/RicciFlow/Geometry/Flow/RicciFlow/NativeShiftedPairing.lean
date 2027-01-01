/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePointwiseRowLower

/-! # Averaging a shifted dual for the weak generator pairing -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The forward path is absolutely continuous. Only continuity of the dual in
the ambient norm and its action on individual good slices enter. The error
is measured relative to the generator frozen at the forward time. -/
def nativeShiftedPairingContract : Prop :=
  ∀ (s b c : ℝ) (J : Set ℝ), s < b → b < c → s ∈ J → b ∈ J →
    ∀ (p : ℝ → H →L[ℝ] ℝ) (u v : ℝ → H) (A G : ℝ → ℝ) (R : ℝ → ℝ → ℝ),
      Continuous p → AbsolutelyContinuousOnInterval u s b →
      (∀ t ∈ Icc s b, p t (u t) = p s (u s)) →
      IntegrableOn G (Ioo s b) →
      (∀ᵐ t ∂volume.restrict (Ioo s b), t ∈ J ∧ HasDerivAt u (v t) t ∧
        ∀ r ∈ Icc t c, |R t r| ≤ G t * (r - t)) →
      (∀ t ∈ J, t ∈ Icc s b → ContinuousOn (R t) (Icc t c) ∧
        Tendsto (fun r => R t r / (r - t)) (𝓝[>] t) (𝓝 (A t)) ∧
        ∀ y ∈ Icc t c, p t (u t) - p y (u t) =
          ∫ r in t..y, p r (v t) + R t r) →
      IntegrableOn A (Ioo s b) ∧ p b (v b) - p s (v s) = ∫ t in Ioo s b, A t

private def triangleAvg (t h : ℝ) (f : ℝ → ℝ) : ℝ :=
  2 / h ^ 2 * ∫ r in t..t + h, f r

private lemma triangle_bound {t h K : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hc : ContinuousOn f (Icc t (t + h)))
    (hb : ∀ r ∈ Ioo t (t + h), |f r| ≤ K * (r - t)) :
    |triangleAvg t h f| ≤ K := by
  have ht := le_add_of_nonneg_right (a := t) hh.le
  have he : (∫ r in t..t + h, K * (r - t)) = K * (h ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  unfold triangleAvg
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 / h ^ 2 by positivity)]
  have hle := (intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume) ht).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo ht (hc.abs.intervalIntegrable_of_Icc ht)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _) hb)
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq] at hle
  rw [he] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / h ^ 2)).trans_eq ?_
  field_simp

private lemma triangle_limit {t c A : ℝ} {f : ℝ → ℝ} (ht : t < c)
    (hc : ContinuousOn f (Icc t c))
    (hl : Tendsto (fun r => f r / (r - t)) (𝓝[>] t) (𝓝 A)) :
    Tendsto (fun h => triangleAvg t h f) (𝓝[>] 0) (𝓝 A) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp hl (ε / 2) (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (lt_min ht hd))] with h hh
  have htc := lt_min_iff.mp (show t + h < min c d by linarith only [hh.2])
  have hle := le_add_of_nonneg_right (a := t) hh.1.le
  have hf := hc.mono (Icc_subset_Icc (le_refl t) htc.1.le)
  have hb : |triangleAvg t h (fun r => f r - A * (r - t))| ≤ ε / 2 := by
    refine triangle_bound hh.1
      (hf.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) ?_
    intro r hr
    have hh' : dist (f r / (r - t)) A < ε / 2 := hd' ⟨hr.1, (hr.2.trans htc.2).le⟩
    rw [Real.dist_eq, div_sub' (sub_pos.mpr hr.1).ne', abs_div,
      abs_of_pos (sub_pos.mpr hr.1)] at hh'
    simpa only [mul_comm A] using ((div_lt_iff₀ (sub_pos.mpr hr.1)).mp hh').le
  have he : triangleAvg t h (fun r => A * (r - t)) = A := by
    unfold triangleAvg
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    have hne := hh.1.ne'
    field_simp
    ring
  unfold triangleAvg at hb
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hle)
    (show IntervalIntegrable (fun r => A * (r - t)) volume t (t + h) from
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _),
    mul_sub] at hb
  change |triangleAvg t h f - triangleAvg t h (fun r => A * (r - t))| ≤ ε / 2 at hb
  rw [he] at hb
  rw [Real.dist_eq]
  exact hb.trans_lt (half_lt_self hε)

variable {H}

private lemma dual_ac {s b : ℝ} {p : ℝ → H →L[ℝ] ℝ} {u : ℝ → H}
    (hp : AbsolutelyContinuousOnInterval p s b) (hu : AbsolutelyContinuousOnInterval u s b) :
    AbsolutelyContinuousOnInterval (fun t => p t (u t)) s b := by
  obtain ⟨C, hC⟩ := hp.exists_bound
  obtain ⟨D, hD⟩ := hu.exists_bound
  unfold AbsolutelyContinuousOnInterval at hp hu
  apply squeeze_zero' ?_ ?_ (by simpa using (hu.const_mul C).add (hp.const_mul D))
  · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with a ha
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hx, hy⟩ := ha.1 i hi
  let x := (a.2 i).1
  let y := (a.2 i).2
  refine (dist_triangle _ (p x (u y)) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, dist_eq_norm (u x), ← map_sub]
    exact ((p x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  rw [dist_eq_norm, dist_eq_norm (p x), ← sub_apply, mul_comm D]
  exact ((p x - p y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg _))

private def dualWindow (p : ℝ → H →L[ℝ] ℝ) (h t : ℝ) := ∫ r in t..t + h, p r

private lemma window_deriv {p : ℝ → H →L[ℝ] ℝ} (hp : Continuous p) (h t : ℝ) :
    HasDerivAt (dualWindow p h) (p (t + h) - p t) t := by
  have hprim (x : ℝ) : HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, p r) (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  have he : dualWindow p h = fun y =>
      (∫ r in (0 : ℝ)..y + h, p r) - ∫ r in (0 : ℝ)..y, p r := by
    funext y
    unfold dualWindow
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals
        (hp.intervalIntegrable _ _) (hp.intervalIntegrable _ _))))
  rw [he]
  simpa only [Function.comp_def, one_smul] using!
    ((hprim (t + h)).scomp t ((hasDerivAt_id' t).add_const h)).sub (hprim t)

private lemma window_ac {s b : ℝ} {p : ℝ → H →L[ℝ] ℝ} {u : ℝ → H}
    (hp : Continuous p) (hu : AbsolutelyContinuousOnInterval u s b) (h : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => dualWindow p h t (u t)) s b := by
  have hc : ContDiff ℝ 1 (dualWindow p h) := by
    refine contDiff_one_iff_deriv.mpr
      ⟨fun t => (window_deriv hp h t).differentiableAt, ?_⟩
    rw [show deriv (dualWindow p h) = fun t => p (t + h) - p t from
      funext fun t => (window_deriv hp h t).deriv]
    exact (hp.comp (continuous_id.add continuous_const)).sub hp
  exact dual_ac hc.contDiffOn.absolutelyContinuousOnInterval hu

private lemma primitive_slope {t c L : ℝ} {g F : ℝ → ℝ} (ht : t < c)
    (hg : ContinuousOn g (Icc t c)) (hl : Tendsto g (𝓝[>] t) (𝓝 L))
    (hF : ∀ y ∈ Icc t c, F y = ∫ r in t..y, g r) :
    Tendsto (fun r => F r / (r - t)) (𝓝[>] t) (𝓝 L) := by
  let w := fun r => g (projIcc t c ht.le r)
  have hw : Continuous w := hg.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun y => (projIcc t c ht.le y).2
  have he (x : ℝ) (hx : x ∈ Icc t c) : w x = g x := by
    simp only [w, projIcc_of_mem _ hx]
  have hv : w t = L := tendsto_nhds_unique hw.continuousAt.continuousWithinAt.tendsto
    (hl.congr' (by filter_upwards [Ioc_mem_nhdsGT ht] with y hy using
      (he y (Ioc_subset_Icc_self hy)).symm))
  have hder := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable t t)
    (hw.stronglyMeasurableAtFilter volume _) hw.continuousAt
  rw [hv] at hder
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with r hr
  have he' : (∫ y in t..r, w y) = ∫ y in t..r, g y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1.le]
    exact fun x hx => he x ⟨hx.1, hx.2.trans hr.2⟩
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, he',
    hF r (Ioc_subset_Icc_self hr)]

private lemma triangle_endpoint {p : ℝ → H →L[ℝ] ℝ} {u v : H} {t c A : ℝ} {R : ℝ → ℝ}
    (ht : t < c) (hp : Continuous p) (hr : ContinuousOn R (Icc t c))
    (ha : Tendsto (fun r => R r / (r - t)) (𝓝[>] t) (𝓝 A))
    (hf : ∀ y ∈ Icc t c, p t u - p y u = ∫ r in t..y, p r v + R r) :
    Tendsto (fun h => triangleAvg t h (fun r => p t u - p r u)) (𝓝[>] 0) (𝓝 (p t v)) := by
  have hz : Tendsto R (𝓝[>] t) (𝓝 0) := by
    have hx : Tendsto (fun r => r - t) (𝓝[>] t) (𝓝 (t - t)) :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).sub_const _
    have hm := ha.mul hx
    rw [sub_self, mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    exact div_mul_cancel₀ _ (sub_pos.mpr hr').ne'
  have hc : Continuous (fun r => p r v) := hp.clm_apply continuous_const
  have hl := (hc.continuousAt (x := t)).continuousWithinAt.tendsto.add hz
  rw [add_zero] at hl
  exact triangle_limit ht (continuous_const.sub (hp.clm_apply continuous_const)).continuousOn
    (primitive_slope ht (hc.continuousOn.add hr) hl hf)

private def dualProd (p : ℝ → H →L[ℝ] ℝ) (u : ℝ → H) (h t : ℝ) :=
  dualWindow p h t (u t)

private def dualSlope (p : ℝ → H →L[ℝ] ℝ) (u : ℝ → H) (h t : ℝ) :=
  -(2 / h ^ 2) * deriv (dualProd p u h) t

private lemma dual_eval {p : ℝ → H →L[ℝ] ℝ} (hp : Continuous p) (w : H) (h t : ℝ) :
    triangleAvg t h (fun r => p t w - p r w) =
      2 / h ^ 2 * (h * p t w - dualWindow p h t w) := by
  unfold triangleAvg dualWindow
  have hc : Continuous (fun r => p r w) := hp.clm_apply continuous_const
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left, ContinuousLinearMap.intervalIntegral_apply (hp.intervalIntegrable _ _)]

private lemma dual_balance {p : ℝ → H →L[ℝ] ℝ} {u : ℝ → H} {s b : ℝ}
    (hs : s < b) (hp : Continuous p) (hu : AbsolutelyContinuousOnInterval u s b)
    (he : p b (u b) = p s (u s)) (h : ℝ) :
    (∫ t in Ioo s b, dualSlope p u h t) =
      triangleAvg b h (fun r => p b (u b) - p r (u b)) -
      triangleAvg s h (fun r => p s (u s) - p r (u s)) := by
  have hw : AbsolutelyContinuousOnInterval (dualProd p u h) s b := window_ac hp hu h
  have hd := hw.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo] at hd
  unfold dualSlope
  rw [integral_const_mul, hd, dual_eval hp, dual_eval hp, he]
  unfold dualProd
  ring

private lemma dual_cancel {p : ℝ → H →L[ℝ] ℝ} {u : ℝ → H} {v : H} {h t : ℝ}
    {R : ℝ → ℝ} (hh : 0 < h) (hp : Continuous p) (hu : HasDerivAt u v t)
    (hr : ContinuousOn R (Icc t (t + h)))
    (he : p t (u t) - p (t + h) (u t) = ∫ r in t..t + h, p r v + R r) :
    dualSlope p u h t = triangleAvg t h R := by
  have hd := ((window_deriv hp h t).clm_apply hu).deriv
  have hc : Continuous (fun r => p r v) := hp.clm_apply continuous_const
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hr.intervalIntegrable_of_Icc (le_add_of_nonneg_right hh.le))] at he
  unfold dualSlope dualProd triangleAvg
  rw [hd, sub_apply, dualWindow, ContinuousLinearMap.intervalIntegral_apply
    (hp.intervalIntegrable _ _), neg_mul, ← mul_neg]
  congr 1
  linarith only [he]

/-- One short average suffices. Its derivative is measurable before the
pointwise identification on the good set, so no separate joint measurability
of the fixed-test errors is required. -/
theorem native_shifted_pairing (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    nativeShiftedPairingContract H := by
  intro s b c J hs hb hjs hjb p u v A G R hp hu he hg hd hw
  have hm (h : ℝ) : AEStronglyMeasurable (dualSlope p u h) (volume.restrict (Ioo s b)) :=
    (measurable_const.mul (measurable_deriv (dualProd p u h))).aestronglyMeasurable
  have hlim : ∀ᵐ t ∂volume.restrict (Ioo s b),
      Tendsto (fun h => dualSlope p u h t) (𝓝[>] 0) (𝓝 (A t)) ∧ ‖A t‖ ≤ G t ∧
      ∀ h ∈ Ioo 0 (c - b), ‖dualSlope p u h t‖ ≤ G t := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t hd' ht
    obtain ⟨hj, hv, hG⟩ := hd'
    obtain ⟨hr, ha, hf⟩ := hw t hj (Ioo_subset_Icc_self ht)
    have hc (h : ℝ) (hh : h ∈ Ioo 0 (c - b)) : t + h ≤ c := by
      linarith only [hh.2, ht.2]
    have heq (h : ℝ) (hh : h ∈ Ioo 0 (c - b)) :
        dualSlope p u h t = triangleAvg t h (R t) :=
      dual_cancel hh.1 hp hv (hr.mono (Icc_subset_Icc le_rfl (hc h hh)))
        (hf _ ⟨le_add_of_nonneg_right hh.1.le, hc h hh⟩)
    have hbound (h : ℝ) (hh : h ∈ Ioo 0 (c - b)) : ‖dualSlope p u h t‖ ≤ G t := by
      rw [Real.norm_eq_abs, heq h hh]
      refine triangle_bound hh.1 (hr.mono (Icc_subset_Icc le_rfl (hc h hh))) ?_
      exact fun r h' => hG r ⟨h'.1.le, h'.2.le.trans (hc h hh)⟩
    have htend : Tendsto (fun h => dualSlope p u h t) (𝓝[>] 0) (𝓝 (A t)) := by
      refine (triangle_limit (ht.2.trans hb) hr ha).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with h hh using (heq h hh).symm
    refine ⟨htend, le_of_tendsto htend.norm ?_, hbound⟩
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with h hh using hbound h hh
  have hpt := hlim.mono fun _ h => h.1
  refine ⟨(show Integrable G (volume.restrict (Ioo s b)) from hg).mono'
    (aestronglyMeasurable_of_tendsto_ae _ hm hpt) (hlim.mono fun _ h => h.2.1), ?_⟩
  have hi := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall hm) (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with h hh
      exact hlim.mono fun _ h' => h'.2.2 h hh) hg hpt
  have hend (t : ℝ) (hj : t ∈ J) (ht : t ∈ Icc s b) :
      Tendsto (fun h => triangleAvg t h (fun r => p t (u t) - p r (u t)))
        (𝓝[>] 0) (𝓝 (p t (v t))) := by
    obtain ⟨hr, ha, hf⟩ := hw t hj ht
    exact triangle_endpoint (ht.2.trans_lt hb) hp hr ha hf
  have hx := (hend b hjb ⟨hs.le, le_rfl⟩).sub (hend s hjs ⟨le_rfl, hs.le⟩)
  exact tendsto_nhds_unique hx
    (hi.congr' (Eventually.of_forall (dual_balance hs hp hu (he b ⟨hs.le, le_rfl⟩))))

end DifferentialGeometry.PDE.RicciFlow
end
