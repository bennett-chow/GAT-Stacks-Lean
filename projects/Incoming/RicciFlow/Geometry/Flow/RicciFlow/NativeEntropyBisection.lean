/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyGradient

/-! # Eliminating approximate trials in physical time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- Running infimum in physical time. Its value at a proper
clock is no larger than the actual entropy value at that clock. -/
def nativeEntropyEnvelope (a : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf (G '' Ioc a s)

/-- The auxiliary functions are chosen before the good endpoints.
W is the full trial tensor cost and Y the gradient discrepancy. -/
def nativeApproximateTrials (a T : ℝ) (G H K : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, ∀ ε : ℝ, 0 < ε →
    ∃ W Y : ℝ → ℝ, (∀ t, 0 ≤ W t) ∧ IntegrableOn W (Ioc s b) ∧
      ∀ᵐ t ∂volume.restrict (Ioc s b),
        0 ≤ Y t ∧ G t + Y t + 2 * (∫ r in Ioc s t, W r) ≤ G s + ε ∧
        ∀ r : ℝ, 0 < r → r * H t ≤ 2 * r * W t + Y t + r ^ 2 * K t

/-- No continuity of G or dependence of the trial on the clocks
is needed. There is no uniformity requirement on K across tests. -/
def nativeEntropyBisectionContract : Prop :=
  ∀ (a T : ℝ) (G H K : ℝ → ℝ), (∀ s ∈ Ioo a T, 0 ≤ G s) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, IntegrableOn H (Ioc s b) ∧ IntegrableOn K (Ioc s b)) →
    nativeApproximateTrials a T G H K →
    let g := nativeEntropyEnvelope a G
    AntitoneOn g (Ioo a T) ∧ (∀ s ∈ Ioo a T, 0 ≤ g s ∧ g s ≤ G s) ∧
      ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, (∫ t in Ioc s b, H t) ≤ g s - g b

private lemma continuous_ae_bound {s b : ℝ} (hs : s < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s b)) (hg : ContinuousOn g (Icc s b))
    (h : ∀ᵐ t ∂volume.restrict (Ioc s b), f t ≤ g t) :
    ∀ t ∈ Icc s b, f t ≤ g t := by
  rw [restrict_Ioc_eq_restrict_Icc] at h
  have he : (fun t => max (f t) (g t)) =ᵐ[volume.restrict (Icc s b)] g :=
    h.mono fun _ ht => max_eq_right ht
  have hall := Measure.eqOn_Icc_of_ae_eq volume hs.ne he (hf.sup hg) hg
  exact fun _ ht => max_eq_right_iff.mp (hall ht)

private lemma primitive_cont {s b : ℝ} (hs : s < b) {H : ℝ → ℝ}
    (hi : IntegrableOn H (Ioc s b)) :
    ContinuousOn (fun t => ∫ x in s..t, H x) (Icc s b) ∧
    ContinuousOn (fun t => ∫ x in t..b, H x) (Icc s b) := by
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hi
  have hc (z) (hz : z ∈ uIcc s b) :=
    (hj.absolutelyContinuousOnInterval_intervalIntegral hz).continuousOn
  rw [← uIcc_of_le hs.le]
  exact ⟨hc s (by simp), (hc b (by simp)).neg.congr
    (fun t _ => intervalIntegral.integral_symm b t)⟩

variable {a T : ℝ} {G H K : ℝ → ℝ}

private lemma floor_lower (hn : ∀ t ∈ Ioo a T, 0 ≤ G t)
    {b : ℝ} (hb : b < T) {t : ℝ} (ht : t ∈ Ioc a b) :
    nativeEntropyEnvelope a G b ≤ G t := by
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem G ht)
  rintro _ ⟨x, hx, rfl⟩
  exact hn x ⟨hx.1, hx.2.trans_lt hb⟩

private lemma floor_upper (h : nativeApproximateTrials a T G H K)
    {s b : ℝ} (hs : s ∈ Ioo a T) (hb : b ∈ Ioo s T) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ t ∂volume.restrict (Ioc s b), G t ≤ nativeEntropyEnvelope a G s + 2 * ε := by
  have hne : (G '' Ioc a s).Nonempty := (nonempty_Ioc.mpr hs.1).image _
  obtain ⟨_, ⟨p, hp, rfl⟩, hclose⟩ := exists_lt_of_csInf_lt hne
    (show nativeEntropyEnvelope a G s < nativeEntropyEnvelope a G s + ε by
      exact lt_add_of_pos_right _ he)
  obtain ⟨W, Y, hw, _, hy⟩ := h p ⟨hp.1, hp.2.trans_lt hs.2⟩ b
    ⟨hp.2.trans_lt hb.1, hb.2⟩ ε he
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hp.2) hy]
    with t ht
  have hz : 0 ≤ ∫ x in Ioc p t, W x := integral_nonneg hw
  linarith only [ht.1, ht.2.1, hz, hclose]

private lemma integrated_trial {s b r C : ℝ} (hs : s < b) (hr : 0 < r)
    (hi : IntegrableOn H (Ioc s b)) (hk : IntegrableOn K (Ioc s b))
    (W : ℝ → ℝ) (hw : IntegrableOn W (Ioc s b))
    (h : ∀ᵐ t ∂volume.restrict (Ioc s b),
      2 * (∫ x in Ioc s t, W x) ≤ C ∧ r * H t ≤ 2 * r * W t + C + r ^ 2 * K t) :
    r * (∫ t in s..b, H t) ≤ (r + (b - s)) * C + r ^ 2 * (∫ t in s..b, K t) := by
  have hstop : 2 * (∫ x in Ioc s b, W x) ≤ C := by
    rw [← intervalIntegral.integral_of_le hs.le]
    refine continuous_ae_bound hs (continuousOn_const.mul (primitive_cont hs hw).1)
      continuousOn_const ?_ b (right_mem_Icc.mpr hs.le)
    filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    simpa only [Pi.mul_apply, intervalIntegral.integral_of_le ht'.1.le] using ht.1
  have hC : IntegrableOn (fun _ => C) (Ioc s b) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hsum : IntegrableOn (fun t => 2 * r * W t + C) (Ioc s b) :=
    (hw.const_mul _).add hC
  have hin : IntegrableOn (fun t => 2 * r * W t + C + r ^ 2 * K t) (Ioc s b) :=
    hsum.add (hk.const_mul _)
  have hle := integral_mono_ae (hi.const_mul r) hin (h.mono fun _ ht => ht.2)
  rw [integral_const_mul, integral_add hsum (hk.const_mul _),
    integral_add (hw.const_mul _) hC, integral_const_mul, integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc_of_le hs.le, smul_eq_mul] at hle
  rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
  linarith only [hle, mul_le_mul_of_nonneg_left hstop hr.le]

private lemma trial_at_source (hn : ∀ t ∈ Ioo a T, 0 ≤ G t)
    (h : nativeApproximateTrials a T G H K) {s b ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hs : s ∈ Ioo a T) (hb : b ∈ Ioo s T)
    (hi : IntegrableOn H (Ioc s b)) (hk : IntegrableOn K (Ioc s b)) :
    r * (∫ t in s..b, H t) ≤
      (r + (b - s)) * (G s + ε - nativeEntropyEnvelope a G b) +
        r ^ 2 * (∫ t in s..b, K t) := by
  obtain ⟨W, Y, hw, hiw, hy⟩ := h s hs b hb ε he
  refine integrated_trial hb.1 hr hi hk W hiw ?_
  filter_upwards [hy, ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hg := floor_lower hn hb.2 (show t ∈ Ioc a b from ⟨hs.1.trans ht'.1, ht'.2⟩)
  have hz : 0 ≤ ∫ x in Ioc s t, W x := integral_nonneg hw
  constructor
  · linarith only [hg, ht.1, ht.2.1]
  linarith only [hg, hz, ht.2.1, ht.2.2 r hr]

private lemma trial_at_floor (hn : ∀ t ∈ Ioo a T, 0 ≤ G t)
    (h : nativeApproximateTrials a T G H K) {s b r : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo a T) (hb : b ∈ Ioo s T)
    (hi : IntegrableOn H (Ioc s b)) (hk : IntegrableOn K (Ioc s b)) :
    let g := nativeEntropyEnvelope a G
    r * (∫ t in s..b, H t) ≤
      (r + (b - s)) * (g s - g b) + r ^ 2 * (∫ t in s..b, K t) := by
  intro g
  have hbnd (ε : ℝ) (he : 0 < ε) :
      r * (∫ t in s..b, H t) ≤
        (r + (b - s)) * (g s + 3 * ε - g b) + r ^ 2 * (∫ t in s..b, K t) := by
    have h₁ : ContinuousOn (fun v => r * ∫ t in v..b, H t) (Icc s b) :=
      continuousOn_const.mul (primitive_cont hb.1 hi).2
    have h₂ : ContinuousOn (fun v => (r + (b - v)) * (g s + 3 * ε - g b) +
        r ^ 2 * (∫ t in v..b, K t)) (Icc s b) :=
      ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).mul
        continuousOn_const).add (continuousOn_const.mul (primitive_cont hb.1 hk).2)
    refine continuous_ae_bound hb.1 h₁ h₂ ?_ s (left_mem_Icc.mpr hb.1.le)
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hu := floor_upper h hs hb he
    rw [← restrict_Ioo_eq_restrict_Ioc] at hu
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with v hv ht
    have hsub : Ioc v b ⊆ Ioc s b := Ioc_subset_Ioc_left ht.1.le
    have hp := trial_at_source hn h he hr
      (show v ∈ Ioo a T from ⟨hs.1.trans ht.1, ht.2.trans hb.2⟩)
      ⟨ht.2, hb.2⟩ (hi.mono_set hsub) (hk.mono_set hsub)
    refine hp.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_
      (add_nonneg hr.le (sub_nonneg.mpr ht.2.le))) _)
    change G v ≤ g s + 2 * ε at hv
    linarith only [hv]
  have ht : Tendsto (fun ε : ℝ => (r + (b - s)) * (g s + 3 * ε - g b) +
      r ^ 2 * (∫ t in s..b, K t)) (𝓝[>] 0)
      (𝓝 ((r + (b - s)) * (g s + 3 * 0 - g b) + r ^ 2 * (∫ t in s..b, K t))) := by
    exact ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 3).const_add
      (g s) |>.sub_const (g b)).const_mul _).add_const _
  have he := ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin hbnd)
  simpa only [mul_zero, add_zero] using he

/-- First remove the compact trial, then bisect at a fixed positive
parameter, and only then send that parameter to zero. -/
theorem native_entropy_bisection : nativeEntropyBisectionContract := by
  intro a T G H K hn hi h g
  have hne {s : ℝ} (hs : s ∈ Ioo a T) : (G '' Ioc a s).Nonempty :=
    (nonempty_Ioc.mpr hs.1).image _
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    apply le_csInf (hne hu)
    rintro _ ⟨t, ht, rfl⟩
    exact floor_lower hn hv.2 ⟨ht.1, ht.2.trans huv⟩
  · intro s hs
    refine ⟨le_csInf (hne hs) ?_, floor_lower hn hs.2 (right_mem_Ioc.mpr hs.1)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hn t ⟨ht.1, ht.2.trans_lt hs.2⟩
  intro s hs b hb
  obtain ⟨hH, hK⟩ := hi s hs b hb
  have hstep (r : ℝ) (hr : 0 < r) :
      (∫ t in s..b, H t) ≤ g s - g b + r * ∫ t in s..b, K t := by
    let F := fun v => r * ((∫ t in s..v, H t) + g v) - r ^ 2 * (∫ t in s..v, K t)
    have hanti : AntitoneOn F (Icc s b) := by
      apply antitoneOn_of_increment_bound (Q := fun t => -g t)
      intro u v hsu huv hvb
      rcases huv.eq_or_lt with rfl | hlt
      · simp
      have hu : u ∈ Ioo a T := ⟨hs.1.trans_le hsu, hlt.trans (hvb.trans_lt hb.2)⟩
      have hv : v ∈ Ioo u T := ⟨hlt, hvb.trans_lt hb.2⟩
      have hh := trial_at_floor hn h hr hu hv (hi u hu v hv).1 (hi u hu v hv).2
      have hdiff (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc s b)) :
          (∫ t in u..v, f t) = (∫ t in s..v, f t) - ∫ t in s..u, f t := by
        have hi' (t) (ht : t ∈ Icc s b) : IntervalIntegrable f volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (hf.mono_set (Ioc_subset_Ioc_right ht.2))
        exact (intervalIntegral.integral_interval_sub_left
          (hi' v ⟨hsu.trans hlt.le, hvb⟩) (hi' u ⟨hsu, hlt.le.trans hvb⟩)).symm
      rw [hdiff H hH, hdiff K hK] at hh
      dsimp only [F, g]
      linarith only [hh]
    have hh := hanti (left_mem_Icc.mpr hb.1.le) (right_mem_Icc.mpr hb.1.le) hb.1.le
    simp only [F, intervalIntegral.integral_same, zero_add, mul_zero, sub_zero] at hh
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh]
  have ht : Tendsto (fun r : ℝ => g s - g b + r * ∫ t in s..b, K t) (𝓝[>] 0)
      (𝓝 (g s - g b + 0 * ∫ t in s..b, K t)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  have he := ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin hstep)
  simpa only [zero_mul, add_zero, intervalIntegral.integral_of_le hb.1.le] using he

end DifferentialGeometry.PDE.RicciFlow
end
