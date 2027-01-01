/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStaticTrace

/-! # Endpoint and time action at one fixed terminal pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [MeasurableSpace U]

/-- Joint estimate for the corrected endpoint E and the actual trace τ. -/
def nativeJointTraceBound (s T n B : ℝ) (ν : ℝ → Measure U)
    (E : U → ℝ) (τ : ℝ → U → ℝ) : Prop :=
  let q := T - s
  let A := fun r => ∫ x, τ r x ∂ν r
  let P := fun x => 1 + E x / q
  Integrable P (ν s) ∧ (∀ᵐ x ∂ν s, 1 ≤ P x) ∧
    IntegrableOn A (Ioo s T) ∧
    (∫ x, P x ∂ν s) + 2 / q * (∫ r in Ioo s T, A r) ≤ 2 * n + 1 + B * q ∧
    (∫ x, P x ∂ν s) ≤ 2 * n + 1 + B * q ∧
    0 ≤ (∫ r in Ioo s T, A r) ∧ (∫ r in Ioo s T, A r) ≤ n * q + B * q ^ 2 / 2

/-- No joint representative in time and space is needed. The auxiliary
continuous functions only recover measurability of the actual trace. -/
def nativeTraceFatouContract (s T : ℝ) (ν : ℝ → Measure U) : Prop :=
  s < T → IsProbabilityMeasure (ν s) →
  ∀ (n B : ℝ) (b : ℕ → ℝ), (∀ j, b j ∈ Ioo s T) → Tendsto b atTop (𝓝 T) →
  ∀ (e : ℕ → U → ℝ) (E : U → ℝ) (W : ℕ → ℝ → U → ℝ) (τ : ℝ → U → ℝ),
    (∀ j, Integrable (e j) (ν s)) → (∃ L : ℝ, ∀ j, ∀ᵐ x ∂ν s, 0 ≤ e j x ∧ e j x ≤ L) →
    (∀ᵐ x ∂ν s, Tendsto (fun j => e j x) atTop (𝓝 (E x))) →
    (∀ j, ∀ r ∈ Ioc s (b j), Integrable (W j r) (ν r) ∧ ∀ᵐ x ∂ν r, 0 ≤ W j r x) →
    (∀ r ∈ Ioo s T, ∀ᵐ x ∂ν r, Tendsto (fun j => W j r x) atTop (𝓝 (τ r x))) →
    (∃ c : ℕ → ℝ → ℝ, (∀ j, ContinuousOn (c j) (Icc s (b j))) ∧
      ∀ r ∈ Ioo s T, Tendsto (fun j => c j r) atTop (𝓝 (∫ x, τ r x ∂ν r))) →
    (∀ j, let A := fun r => ∫ x, W j r x ∂ν r
          IntervalIntegrable A volume s (b j) ∧
          (∫ x, e j x ∂ν s) + 2 * (∫ r in s..b j, A r) ≤
            2 * n * (b j - s) + B * (b j - s) ^ 2) →
    nativeJointTraceBound s T n B ν E τ

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private lemma endpoint_limit (μ : Measure U) [IsFiniteMeasure μ] (e : ℕ → U → ℝ) (E : U → ℝ)
    (hi : ∀ j, Integrable (e j) μ) (L : ℝ) (hl : ∀ j, ∀ᵐ x ∂μ, 0 ≤ e j x ∧ e j x ≤ L)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => e j x) atTop (𝓝 (E x))) :
    Integrable E μ ∧ (∀ᵐ x ∂μ, 0 ≤ E x) ∧
      Tendsto (fun j => ∫ x, e j x ∂μ) atTop (𝓝 (∫ x, E x ∂μ)) := by
  have hm := aestronglyMeasurable_of_tendsto_ae (f := e) atTop (fun j => (hi j).1) ht
  have hb : ∀ᵐ x ∂μ, 0 ≤ E x ∧ E x ≤ L := by
    filter_upwards [ht, ae_all_iff.mpr hl] with x hx hy
    exact ⟨ge_of_tendsto' hx (fun j => (hy j).1), le_of_tendsto' hx (fun j => (hy j).2)⟩
  refine ⟨(integrable_const L).mono_nonneg hm (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2),
    hb.mono fun _ h => h.1, tendsto_integral_of_dominated_convergence (fun _ => L)
      (fun j => (hi j).1) (integrable_const _) ?_ ht⟩
  exact fun j => (hl j).mono fun x hx => (abs_of_nonneg hx.1).trans_le hx.2

private lemma trace_measurable {s T : ℝ} {b : ℕ → ℝ} (hb : ∀ j, b j ∈ Ioo s T)
    (ht : Tendsto b atTop (𝓝 T)) (A : ℝ → ℝ) (c : ℕ → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (c j) (Icc s (b j)))
    (hl : ∀ r ∈ Ioo s T, Tendsto (fun j => c j r) atTop (𝓝 (A r))) :
    AEStronglyMeasurable A (volume.restrict (Ioo s T)) := by
  let F := fun j => (Ioc s (b j)).indicator (c j)
  have hi (j) : Integrable (F j) := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((hc j).intervalIntegrable_of_Icc (μ := volume) (hb j).1.le).1
  apply aestronglyMeasurable_of_tendsto_ae (f := F) atTop
    (fun j => (hi j).1.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  apply (hl r hr).congr'
  filter_upwards [ht.eventually (Ioi_mem_nhds hr.2)] with j hj
  exact (indicator_of_mem (show r ∈ Ioc s (b j) from ⟨hr.1, le_of_lt hj⟩) _).symm

private lemma nested_trace_limit (μ : Measure ℝ) (ν : ℝ → Measure U)
    (f : ℕ → ℝ → U → ℝ) (τ : ℝ → U → ℝ) (G : ℕ → ℝ → ℝ)
    (hi : ∀ j, Integrable (G j) μ) (hn : ∀ j, ∀ᵐ r ∂μ, 0 ≤ G j r)
    (hf : ∀ᵐ r ∂μ, ∀ j, Integrable (f j r) (ν r) ∧ (∀ᵐ x ∂ν r, 0 ≤ f j r x) ∧
      (∫ x, f j r x ∂ν r) ≤ G j r)
    (ht : ∀ᵐ r ∂μ, ∀ᵐ x ∂ν r, Tendsto (fun j => f j r x) atTop (𝓝 (τ r x)))
    (hm : AEStronglyMeasurable (fun r => ∫ x, τ r x ∂ν r) μ)
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ j, (∫ r, G j r ∂μ) ≤ u j) :
    let A := fun r => ∫ x, τ r x ∂ν r
    Integrable A μ ∧ 0 ≤ (∫ r, A r ∂μ) ∧ (∫ r, A r ∂μ) ≤ b := by
  intro A
  let L := fun r => liminf (fun j => ENNReal.ofReal (G j r)) atTop
  have hl : AEMeasurable L μ :=
    AEMeasurable.liminf fun j => (hi j).1.aemeasurable.ennreal_ofReal
  obtain ⟨hfin, hbound⟩ := time_fatou μ G hi hn hu hb
  have hp : 0 ≤ b := ge_of_tendsto' hu fun j => (integral_nonneg_of_ae (hn j)).trans (hb j)
  have hw : Integrable (fun r => (L r).toReal) μ := by
    refine ⟨hl.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      lintegral_congr_ae (ofReal_toReal_ae_eq hfin)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have h : ∀ᵐ r ∂μ, 0 ≤ A r ∧ A r ≤ (L r).toReal := by
    filter_upwards [hf, ht, hfin] with r hr hx hy
    have hs := mass_limit (ν r) (fun j => f j r) (τ r) (fun j => G j r) hr hx hy
    exact ⟨integral_nonneg_of_ae hs.2.1, hs.2.2⟩
  have hn' := h.mono fun _ hx => hx.1
  have hu' := h.mono fun _ hx => hx.2
  have ha := hw.mono_nonneg hm hn' hu'
  refine ⟨ha, integral_nonneg_of_ae hn', (integral_mono_ae ha hw hu').trans ?_⟩
  rw [integral_toReal hl hfin, ← ENNReal.toReal_ofReal hp]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private lemma expanding_trace_limit {s T : ℝ} {b : ℕ → ℝ} (hb : ∀ j, b j ∈ Ioo s T)
    (ht : Tendsto b atTop (𝓝 T)) (ν : ℝ → Measure U)
    (W : ℕ → ℝ → U → ℝ) (τ : ℝ → U → ℝ)
    (hw : ∀ j, ∀ r ∈ Ioc s (b j), Integrable (W j r) (ν r) ∧ ∀ᵐ x ∂ν r, 0 ≤ W j r x)
    (hl : ∀ r ∈ Ioo s T, ∀ᵐ x ∂ν r, Tendsto (fun j => W j r x) atTop (𝓝 (τ r x)))
    (hm : AEStronglyMeasurable (fun r => ∫ x, τ r x ∂ν r) (volume.restrict (Ioo s T)))
    {u : ℕ → ℝ} {B : ℝ} (hu : Tendsto u atTop (𝓝 B))
    (hi : ∀ j, let A := fun r => ∫ x, W j r x ∂ν r
               IntervalIntegrable A volume s (b j) ∧ (∫ r in s..b j, A r) ≤ u j) :
    let A := fun r => ∫ x, τ r x ∂ν r
    IntegrableOn A (Ioo s T) ∧ 0 ≤ (∫ r in Ioo s T, A r) ∧ (∫ r in Ioo s T, A r) ≤ B := by
  classical
  let J := Ioo s T
  let I := fun j => Ioc s (b j)
  let f := fun j r => if r ∈ I j then W j r else 0
  let G := fun j => (I j).indicator (fun r => ∫ x, W j r x ∂ν r)
  have hj (j) : I j ⊆ J := fun _ h => ⟨h.1, h.2.trans_lt (hb j).2⟩
  have hF (r : ℝ) (j : ℕ) : Integrable (f j r) (ν r) ∧ (∀ᵐ x ∂ν r, 0 ≤ f j r x) ∧
      (∫ x, f j r x ∂ν r) ≤ G j r := by
    by_cases h : r ∈ I j
    · simp only [f, ite_eq_left h, G, indicator_of_mem h]
      exact ⟨(hw j r h).1, (hw j r h).2, le_rfl⟩
    simp [f, G, h]
  apply nested_trace_limit (volume.restrict J) ν f τ G _ _ (ae_of_all _ hF) _ hm hu
  · intro j
    unfold G
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (hj j)]
    have h := (hi j).2
    rwa [intervalIntegral.integral_of_le (hb j).1.le] at h
  · intro j
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr (hi j).1.1).restrict
  · exact fun j => ae_of_all _ fun r =>
      (integral_nonneg_of_ae (hF r j).2.1).trans (hF r j).2.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  filter_upwards [hl r hr] with x hx
  apply hx.congr'
  filter_upwards [ht.eventually (Ioi_mem_nhds hr.2)] with j hj'
  have hg : r ∈ I j := ⟨hr.1, le_of_lt hj'⟩
  simp only [f, ite_eq_left hg]

private lemma joint_estimate {s T n B : ℝ} (h : s < T) (ν : ℝ → Measure U)
    [IsProbabilityMeasure (ν s)] (E : U → ℝ) (τ : ℝ → U → ℝ)
    (hi : Integrable E (ν s)) (hn : ∀ᵐ x ∂ν s, 0 ≤ E x)
    (ha : let A := fun r => ∫ x, τ r x ∂ν r
          IntegrableOn A (Ioo s T) ∧ 0 ≤ (∫ r in Ioo s T, A r) ∧
          (∫ r in Ioo s T, A r) ≤
            (2 * n * (T - s) + B * (T - s) ^ 2 - ∫ x, E x ∂ν s) / 2) :
    nativeJointTraceBound s T n B ν E τ := by
  unfold nativeJointTraceBound
  intro q A P
  have hq : 0 < q := sub_pos.mpr h
  have he := integral_nonneg_of_ae hn
  obtain ⟨hiA, hp, hu⟩ := ha
  change (∫ r in Ioo s T, A r) ≤ (2 * n * q + B * q ^ 2 - ∫ x, E x ∂ν s) / 2 at hu
  have hj : (∫ x, P x ∂ν s) + 2 / q * (∫ r in Ioo s T, A r) ≤ 2 * n + 1 + B * q := by
    unfold P
    rw [integral_add (integrable_const _) (hi.div_const q), integral_const,
      probReal_univ, one_smul, integral_div]
    field_simp
    linarith only [hu]
  refine ⟨(integrable_const (1 : ℝ)).add (hi.div_const q), ?_, hiA, hj, ?_, hp, ?_⟩
  · exact hn.mono fun x hx => le_add_of_nonneg_right (div_nonneg hx hq.le)
  · exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_two hq.le) hp)).trans hj
  linarith only [he, hu]

/-- The endpoint is at one probability. The spatial limits for the
action use the corresponding probabilities at their own source clocks. -/
theorem native_trace_fatou (s T : ℝ) (ν : ℝ → Measure U) :
    nativeTraceFatouContract s T ν := by
  rintro hst hν n B b hb ht e E W τ hi ⟨L, hL⟩ he hw hτ ⟨c, hc, hl⟩ h
  obtain ⟨hiE, hnE, htE⟩ := endpoint_limit _ e E hi L hL he
  have hm := trace_measurable hb ht _ c hc hl
  have hu := ((((ht.sub_const s).const_mul (2 * n)).add
    (((ht.sub_const s).pow 2).const_mul B)).sub htE).div_const 2
  apply joint_estimate hst ν E τ hiE hnE
  apply expanding_trace_limit hb ht ν W τ hw hτ hm hu
  intro j
  exact ⟨(h j).1, by dsimp only; linarith only [(h j).2]⟩

end DifferentialGeometry.PDE.RicciFlow
end
