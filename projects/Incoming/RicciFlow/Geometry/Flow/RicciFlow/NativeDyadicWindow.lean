/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactEntropy

/-! # Dyadic control by the entropy at one pole -/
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

/-- Normalization up to an additive dimensional constant. -/
def nativeNormalizedEntropy (T m : ℝ) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  -H t - m / 2 * Real.log (T - t)

/-- Quantitative control precedes the upper bound hypothesis.
The same function N must control the entire shrinking limit. -/
def nativeDyadicControl (a T : ℝ) (N W : ℝ → ℝ) : Prop :=
  MonotoneOn N (Ioo a T) ∧
    ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
      let A := fun r => r * ∫ t in Ioc (T - c₂ * r) (T - c₁ * r), W t
      (∀ r : ℝ, 0 < r → a < T - 2 * c₂ * r →
        0 ≤ A r ∧ A r ≤ c₂ / c₁ ^ 2 * (N (T - c₂ * r) - N (T - 2 * c₂ * r))) ∧
      (BddAbove (N '' Ioo a T) → Tendsto A (𝓝[>] 0) (𝓝 0))

/-- The instantaneous gap dominates its antitone envelope.
No pointwise derivative of the envelope is assumed. -/
def nativeDyadicWindowContract : Prop :=
  ∀ (a T m : ℝ) (H U L W : ℝ → ℝ), a < T →
    AntitoneOn L (Ioo a T) →
    (∀ t ∈ Ioo a T, 0 ≤ L t ∧ L t ≤ m / 2 * (T - t) - (T - t) ^ 2 * U t) →
    (∀ t, 0 ≤ W t) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
      IntegrableOn U (Ioc s b) ∧ H b - H s = (∫ t in Ioc s b, U t) ∧
      2 * (T - b) ^ 2 * (∫ t in Ioc s b, W t) ≤ L s - L b) →
    let N := nativeNormalizedEntropy T m H
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T,
      L b * ((T - b)⁻¹ - (T - s)⁻¹) ≤ N b - N s) ∧
    nativeDyadicControl a T N W

private lemma reciprocal_step {T s b : ℝ} (m A : ℝ) (H U : ℝ → ℝ)
    (hs : s < b) (hb : b < T) (hi : IntegrableOn U (Ioc s b))
    (he : H b - H s = ∫ t in Ioc s b, U t)
    (hu : ∀ t ∈ Ioc s b, A ≤ m / 2 * (T - t) - (T - t) ^ 2 * U t) :
    A * ((T - b)⁻¹ - (T - s)⁻¹) ≤
      nativeNormalizedEntropy T m H b - nativeNormalizedEntropy T m H s := by
  let f := fun t => -(m / 2) * Real.log (T - t) - A * (T - t)⁻¹
  let v := fun t => m / 2 / (T - t) - A / (T - t) ^ 2
  have hp (t : ℝ) (ht : t ∈ Icc s b) : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hb)
  have hd (t : ℝ) (ht : t ∈ uIcc s b) : HasDerivAt f (v t) t := by
    rw [uIcc_of_le hs.le] at ht
    have hq : HasDerivAt (fun u => T - u) (-1) t := (hasDerivAt_id' t).const_sub T
    have hn := (hp t ht).ne'
    convert ((hq.log hn).const_mul (-(m / 2))).sub ((hq.inv hn).const_mul A) using 1
    unfold v
    ring
  have hc : ContinuousOn v (Icc s b) := by
    have hq : ContinuousOn (fun t => T - t) (Icc s b) :=
      (continuous_const.sub continuous_id').continuousOn
    exact (continuousOn_const.div hq (fun t h => (hp t h).ne')).sub
      (continuousOn_const.div (hq.pow 2) (fun t h => pow_ne_zero _ (hp t h).ne'))
  have hv : IntervalIntegrable v volume s b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.le).mpr
      (hc.integrableOn_compact isCompact_Icc)
  have hle : (∫ t in Ioc s b, U t) ≤ ∫ t in Ioc s b, v t := by
    apply setIntegral_mono_on hi ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp hv)
      measurableSet_Ioc
    intro t ht
    have hq := hp t (Ioc_subset_Icc_self ht)
    unfold v
    field_simp
    linarith only [hu t ht]
  rw [← he, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hv] at hle
  unfold f at hle
  unfold nativeNormalizedEntropy
  linarith only [hle]

private lemma window_limit {a T c₁ c₂ : ℝ} {N A : ℝ → ℝ}
    (ha : a < T) (hn : MonotoneOn N (Ioo a T)) (h₁ : 0 < c₁) (h₂ : c₁ < c₂)
    (hb : ∀ r : ℝ, 0 < r → a < T - 2 * c₂ * r →
      0 ≤ A r ∧ A r ≤ c₂ / c₁ ^ 2 * (N (T - c₂ * r) - N (T - 2 * c₂ * r)))
    (hup : BddAbove (N '' Ioo a T)) : Tendsto A (𝓝[>] 0) (𝓝 0) := by
  have hpos := h₁.trans h₂
  have hk : 0 < c₂ / c₁ ^ 2 := by positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / (c₂ / c₁ ^ 2) := by positivity
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup ((nonempty_Ioo.mpr ha).image N) (sub_lt_self _ hp)
  have hc : Tendsto (fun r : ℝ => T - 2 * c₂ * r) (𝓝[>] 0) (𝓝 T) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto (f := fun r : ℝ => T - 2 * c₂ * r) (by fun_prop) 0)
        (s := Ioi (0 : ℝ)))
  filter_upwards [hc.eventually (lt_mem_nhds ht.2), self_mem_nhdsWithin] with r hr hr₀
  have hr' : 0 < r := hr₀
  have hr₂ := mul_pos hpos hr'
  have hu : T - 2 * c₂ * r ∈ Ioo a T :=
    ⟨ht.1.trans hr, by linarith only [hr₂]⟩
  have hs : T - c₂ * r ∈ Ioo a T := by
    constructor <;> linarith only [hu.1, hr₂]
  have htop := le_csSup hup (mem_image_of_mem N hs)
  obtain ⟨hlo, hhi⟩ := hb r hr' hu.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  apply hhi.trans_lt
  rw [mul_comm, ← lt_div_iff₀ hk]
  linarith only [htop, hlt, hn ht hu hr.le]

private lemma window_factor {c₁ c₂ r A X Y : ℝ} (hp : 0 < c₁) (hq : 0 < c₂)
    (hr : 0 < r) (hW : 2 * (c₁ * r) ^ 2 * X ≤ A)
    (hN : A * ((c₂ * r)⁻¹ - (2 * c₂ * r)⁻¹) ≤ Y) :
    r * X ≤ c₂ / c₁ ^ 2 * Y := by
  have h : A / (2 * c₂ * r) ≤ Y := by
    convert hN using 1
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)] at h
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * r by positivity)
  linarith only [hW, h]

/-- The fixed-pole shrinking action is controlled by a single dyadic increment. -/
theorem native_dyadic_window : nativeDyadicWindowContract := by
  intro a T m H U L W ha hL hG hw hi N
  have hstep (s) (hs : s ∈ Ioo a T) (b) (hb : b ∈ Ioo s T) :
      L b * ((T - b)⁻¹ - (T - s)⁻¹) ≤ N b - N s := by
    obtain ⟨hu, he, _⟩ := hi s hs b hb
    apply reciprocal_step m (L b) H U hb.1 hb.2 hu he
    intro t ht
    have ht' : t ∈ Ioo a T := ⟨hs.1.trans ht.1, ht.2.trans_lt hb.2⟩
    exact (hL ht' ⟨hs.1.trans hb.1, hb.2⟩ ht.2).trans (hG t ht').2
  have hn : MonotoneOn N (Ioo a T) := by
    intro s hs b hb hsb
    rcases hsb.eq_or_lt with rfl | h
    · exact le_rfl
    have hq := one_div_le_one_div_of_le (sub_pos.mpr hb.2) (sub_le_sub_left h.le T)
    simp only [one_div] at hq
    exact sub_nonneg.mp ((mul_nonneg (hG b hb).1 (sub_nonneg.mpr hq)).trans
      (hstep s hs b ⟨h, hb.2⟩))
  refine ⟨hstep, hn, ?_⟩
  intro c₁ c₂ h₁ h₂ A
  suffices h : ∀ r : ℝ, 0 < r → a < T - 2 * c₂ * r →
      0 ≤ A r ∧ A r ≤ c₂ / c₁ ^ 2 * (N (T - c₂ * r) - N (T - 2 * c₂ * r)) from
    ⟨h, window_limit ha hn h₁ h₂ h⟩
  intro r hr hu
  have hr₁ := mul_pos h₁ hr
  have hr₂ := mul_lt_mul_of_pos_right h₂ hr
  have hu' : T - 2 * c₂ * r ∈ Ioo a T :=
    ⟨hu, by linarith only [hr₁, hr₂]⟩
  have hus : T - c₂ * r ∈ Ioo (T - 2 * c₂ * r) T := by
    constructor <;> linarith only [hr₁, hr₂]
  have hs : T - c₂ * r ∈ Ioo a T := ⟨hu.trans hus.1, hus.2⟩
  have hb : T - c₁ * r ∈ Ioo (T - c₂ * r) T := ⟨sub_lt_sub_left hr₂ _, sub_lt_self _ hr₁⟩
  have hN := hstep _ hu' _ hus
  have hW := (hi _ hs _ hb).2.2.trans
    (sub_le_self _ (hG _ ⟨hs.1.trans hb.1, hb.2⟩).1)
  simp only [sub_sub_cancel] at hN hW
  exact ⟨mul_nonneg hr.le (integral_nonneg hw),
    window_factor h₁ (h₁.trans h₂) hr hW hN⟩

end DifferentialGeometry.PDE.RicciFlow
end
