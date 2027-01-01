/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowScalarMass

/-! # Row dissipation by continuous lower forcings -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Lower forcings may be continuous and unbounded. Trial endpoint
increments converge before any time integral of the limit is assumed. -/
def nativeContinuousForcingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T s b : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → a ≤ s → s < b → b < T →
    nativeForcingSlab S s b T → nativeForcingHeat S s b T P →
    ∀ (Y : ℕ → ℝ → C^∞⟮I, M; ℝ⟯) (W : ℕ → ℝ → M → ℝ) (F : ℝ → M → ℝ) (L : ℝ),
      (∀ j, nativeBoundedTrial s b T (Y j)) →
      (∀ j, ContinuousOn (fun p : ℝ × M => W j p.1 p.2) (Icc s b ×ˢ (univ : Set M))) →
      (∀ j, ∀ t ∈ Icc s b, ∀ x, W j t x ∈ Icc 0 (F t x)) →
      (∀ j, ∀ t ∈ Ioc s b, ∀ x,
        W j t x ≤ deriv (fun r => Y j r x) t - ΔG (S.family.metric t) (Y j t) x) →
      (∀ t ∈ Icc s b, ∀ x, Tendsto (fun j => W j t x) atTop (𝓝 (F t x))) →
      Tendsto (fun j => (∫ x, Y j b x ∂ν b) - ∫ x, Y j s x ∂ν s) atTop (𝓝 L) →
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (F t) (ν t)) ∧
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Ioc s b) ∧
      (∫ t in Ioc s b, ∫ x, F t x ∂ν t) ≤ L

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private def softLower (ε z : ℝ) := (z - ε) * Real.smoothTransition ((z - ε) / ε)

private lemma softLower_range {ε z w : ℝ} (he : 0 < ε) (hw : 0 ≤ w) (hz : dist z w < ε) :
    softLower ε z ∈ Icc 0 w ∧ w - 3 * ε ≤ softLower ε z := by
  rw [Real.dist_eq, abs_lt] at hz
  unfold softLower
  by_cases h : z ≤ ε
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) he.le), mul_zero]
    exact ⟨⟨le_rfl, hw⟩, by linarith⟩
  have hp := sub_nonneg.mpr (le_of_not_ge h)
  have hn := mul_nonneg hp (Real.smoothTransition.nonneg ((z - ε) / ε))
  refine ⟨⟨hn, (mul_le_of_le_one_right hp (Real.smoothTransition.le_one _)).trans
    (by linarith)⟩, ?_⟩
  by_cases h' : 2 * ε ≤ z
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div he).mpr (by linarith)), mul_one]
    linarith
  exact (show w - 3 * ε ≤ 0 by linarith).trans hn

omit [I.Boundaryless] in
private lemma lower_approx {s b ε : ℝ} (hs : s < b) (he : 0 < ε)
    (W : ℝ → M → ℝ)
    (hc : ContinuousOn (fun p : ℝ × M => W p.1 p.2) (Icc s b ×ˢ (univ : Set M)))
    (hn : ∀ t ∈ Icc s b, ∀ x, 0 ≤ W t x) :
    ∃ f : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) ∧
      ∀ t ∈ Icc s b, ∀ x, f t x ∈ Icc 0 (W t x) ∧ W t x - 3 * ε ≤ f t x := by
  let r := fun t => max s (min t b)
  have hr (t) : r t ∈ Icc s b :=
    ⟨le_max_left _ _, max_le hs.le (min_le_right _ _)⟩
  have hc' : Continuous (fun p : ℝ × M => W (r p.1) p.2) :=
    hc.comp_continuous ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd) (fun p => ⟨hr p.1, mem_univ _⟩)
  obtain ⟨g, hg, _⟩ := hc'.exists_contMDiff_approx (𝓘(ℝ, ℝ).prod I) ⊤
    (continuous_const (y := ε)) (fun _ => he)
  have hφ : ContDiff ℝ ∞ (softLower ε) :=
    (contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const ε))
  refine ⟨fun t x => softLower ε (g (t, x)), hφ.contMDiff.comp g.contMDiff, ?_⟩
  intro t ht x
  apply softLower_range he (hn t ht x)
  have h : r t = t := by unfold r; rw [min_eq_left ht.2, max_eq_right ht.1]
  simpa only [h] using hg (t, x)

private lemma lower_mass_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure ℝ) (ν : ℝ → Measure X)
    (Z : ℕ → ℝ → X → ℝ) (F : ℝ → X → ℝ)
    (hi : ∀ j, Integrable (fun t => ∫ x, Z j t x ∂ν t) μ)
    (hz : ∀ᵐ t ∂μ, ∀ j, Integrable (Z j t) (ν t) ∧ ∀ x, Z j t x ∈ Icc 0 (F t x))
    (ht : ∀ᵐ t ∂μ, ∀ x, Tendsto (fun j => Z j t x) atTop (𝓝 (F t x)))
    {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (hb : ∀ j, (∫ t, ∫ x, Z j t x ∂ν t ∂μ) ≤ u j) :
    (∀ᵐ t ∂μ, Integrable (F t) (ν t)) ∧
      Integrable (fun t => ∫ x, F t x ∂ν t) μ ∧ (∫ t, ∫ x, F t x ∂ν t ∂μ) ≤ L := by
  let G := fun j t => ∫ x, Z j t x ∂ν t
  have hn (j) : ∀ᵐ t ∂μ, 0 ≤ G j t :=
    hz.mono fun _ h => integral_nonneg fun x => ((h j).2 x).1
  have hfin := (time_fatou μ G hi hn hu hb).1
  have hs : ∀ᵐ t ∂μ, Integrable (F t) (ν t) := by
    filter_upwards [hfin, hz, ht] with t hf h ht'
    exact (mass_limit (ν t) (fun j => Z j t) (F t) (fun j => G j t)
      (fun j => ⟨(h j).1, ae_of_all _ (fun x => ((h j).2 x).1), le_rfl⟩)
      (ae_of_all _ ht') hf).1
  have hm : ∀ᵐ t ∂μ, Tendsto (fun j => G j t) atTop (𝓝 (∫ x, F t x ∂ν t)) := by
    filter_upwards [hs, hz, ht] with t hf h ht'
    refine tendsto_integral_of_dominated_convergence (F t)
      (fun j => (h j).1.1) hf ?_ (ae_of_all _ ht')
    intro j
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg ((h j).2 x).1]
    exact ((h j).2 x).2
  have hl := (ENNReal.tendsto_ofReal hu).liminf_eq
  have hp := ge_of_tendsto' hu fun j => (integral_nonneg_of_ae (hn j)).trans (hb j)
  obtain ⟨h₁, _, h₂⟩ := mass_limit μ G (fun t => ∫ x, F t x ∂ν t) u
    (fun j => ⟨hi j, hn j, hb j⟩) hm (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [hl, ENNReal.toReal_ofReal hp] at h₂
  exact ⟨hs, h₁, h₂⟩

variable {D : RealTimeInterval}
local notation "Sc" => C^∞⟮I, M; ℝ⟯

private lemma compact_lower_sequence (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b T : ℝ} (hs : s < b) (hb : b < T) (hr : Ico s T ⊆ D.regular)
    (W : ℕ → ℝ → M → ℝ) (F : ℝ → M → ℝ)
    (hc : ∀ j, ContinuousOn (fun p : ℝ × M => W j p.1 p.2) (Icc s b ×ˢ (univ : Set M)))
    (hn : ∀ j, ∀ t ∈ Icc s b, ∀ x, W j t x ∈ Icc 0 (F t x))
    (ht : ∀ t ∈ Icc s b, ∀ x, Tendsto (fun j => W j t x) atTop (𝓝 (F t x))) :
    ∃ Z : ℕ → ℝ → Sc,
      (∀ j, nativeBoundedTrial s b T (Z j) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc s b, ∀ x,
        |deriv (fun r => Z j r x) t - ΔG (S.family.metric t) (Z j t) x| ≤ C) ∧
      (∀ j, ∀ t ∈ Icc s b, ∀ x, Z j t x ∈ Icc 0 (W j t x)) ∧
      ∀ t ∈ Icc s b, ∀ x, Tendsto (fun j => Z j t x) atTop (𝓝 (F t x)) := by
  let ε := fun j : ℕ => 1 / ((j : ℝ) + 1)
  choose f hf hq using fun j => lower_approx (I := I) hs (show 0 < ε j by unfold ε; positivity)
    (W j) (hc j) (fun t h x => (hn j t h x).1)
  obtain ⟨χ, hχ, he, hy⟩ := native_compact_trials S ⊤ hS
  choose Z hz hZ using fun j => hy j (f j) (hf j).contMDiffOn
  have hj : Icc s b ⊆ D.regular := fun _ h => hr ⟨h.1, h.2.trans_lt hb⟩
  refine ⟨Z, fun j => hZ j s b T hb hr, ?_, ?_⟩
  · intro j t h x
    rw [hz j t (hj h) x]
    have hk := (hχ j).2.2 x
    have hu := (hq j t h x).1
    exact ⟨mul_nonneg hk.1 hu.1, (mul_le_of_le_one_left hu.1 hk.2).trans hu.2⟩
  intro t h x
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun j => W j t x - 3 * ε j) atTop (𝓝 (F t x)) := by
    simpa only [mul_zero, sub_zero] using (ht t h x).sub (hε.const_mul 3)
  apply (tendsto_of_tendsto_of_tendsto_of_le_of_le hl (ht t h x)
    (fun j => (hq j t h x).2) (fun j => (hq j t h x).1.2)).congr'
  filter_upwards [he x (mem_univ _)] with j h₁
  rw [hz j t (hj h) x, h₁, one_mul]

/-- The compact residual bound disappears for each trial separately.
No common support or rate is needed in the limit. -/
theorem native_continuous_forcing (S : SolutionOn (I := I) (M := M) D) :
    nativeContinuousForcingContract S := by
  intro hS a T s b ν P hν ha hs hb hg hp Y W F L hy hc hn hd ht hu
  obtain ⟨Z, hz, hzW, hlim⟩ := compact_lower_sequence S hS hs hb hg.1 W F hc hn ht
  have h (j) := native_smooth_forcing S a T ν P hS hν s b T ha hs hb le_rfl hg hp
    (Y j) (Z j) (hy j) (hz j).1
    (fun t h x => (hzW j t (Ioc_subset_Icc_self h) x).2.trans (hd j t h x)) (hz j).2
  refine lower_mass_limit (volume.restrict (Ioc s b)) ν (fun j t x => Z j t x) F
    (fun j => (h j).2.1.1) ?_ ?_ hu ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htb
    have h' := Ioc_subset_Icc_self htb
    let : IsProbabilityMeasure (ν t) := hν.1 t ⟨ha.trans h'.1, h'.2.trans_lt hb⟩
    intro j
    obtain ⟨C, hC⟩ := (hz j).1.2.2
    refine ⟨(integrable_const C).mono' (Z j t).contMDiff.continuous.aestronglyMeasurable ?_,
      fun x => ⟨(hzW j t h' x).1, (hzW j t h' x).2.trans (hn j t h' x).2⟩⟩
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact hC t h' x
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htb
    exact hlim t (Ioc_subset_Icc_self htb)
  intro j
  have hi := (h j).2.2
  rwa [intervalIntegral.integral_of_le hs.le] at hi

end DifferentialGeometry.PDE.RicciFlow
end
