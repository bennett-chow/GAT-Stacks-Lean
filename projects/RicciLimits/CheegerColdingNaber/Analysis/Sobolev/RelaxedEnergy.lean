/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlope
import CheegerColdingNaber.Analysis.Convex.BoundedProjection
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Mul

/-! The unhalved relaxed quadratic energy on all of canonical L2. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The relaxed squared-slope energy, with value infinity outside its domain.
This is twice the energy normalized by `1/2` in AGS (2013), equation (6.3). -/
def relaxedSlopeEnergy (μ : Measure X) (f : Lp ℝ 2 μ) : ℝ≥0∞ :=
  ⨅ g : Lp ℝ 2 μ, ⨅ (_ : IsRelaxedSlope μ f g), ENNReal.ofReal (‖g‖ ^ 2)

/-- A minimal relaxed slope attains the defining infimum. -/
theorem IsMinimalRelaxedSlope.energy_eq {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f g) :
    relaxedSlopeEnergy μ f = ENNReal.ofReal (‖g‖ ^ 2) := by
  apply le_antisymm
  · exact iInf_le_of_le g (iInf_le_of_le hg.1 le_rfl)
  · apply le_iInf
    intro h
    apply le_iInf
    intro hh
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg g) (hg.2 h hh) 2)

/-- Functions with no relaxed slope have infinite energy. -/
theorem relaxedSlopeEnergy_eq_top_of_not_mem {μ : Measure X} {f : Lp ℝ 2 μ}
    (hf : f ∉ relaxedSlopeDomain μ) : relaxedSlopeEnergy μ f = ⊤ := by
  apply top_unique
  apply le_iInf
  intro g
  apply le_iInf
  intro hg
  exact (hf ⟨g, hg⟩).elim

/-- Finite energy is equivalent to belonging to the actual relaxed-slope domain. -/
theorem relaxedSlopeEnergy_ne_top_iff (μ : Measure X) (f : Lp ℝ 2 μ) :
    relaxedSlopeEnergy μ f ≠ ⊤ ↔ f ∈ relaxedSlopeDomain μ := by
  constructor
  · intro h
    by_contra hn
    exact h (relaxedSlopeEnergy_eq_top_of_not_mem hn)
  · intro hf
    rw [(isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨f, hf⟩).energy_eq]
    exact ENNReal.ofReal_ne_top

/-- Bounded relaxed slopes are retained under arbitrary strong L2 limits. -/
theorem isClosed_exists_relaxedSlope_norm_le (μ : Measure X) (r : ℝ) :
    IsClosed {f : Lp ℝ 2 μ | ∃ g, IsRelaxedSlope μ f g ∧ ‖g‖ ≤ r} := by
  have h := ((convex_lipschitzSlopeGraph μ).closure).isClosed_exists_mem_closedBall
    isClosed_closure (0 : Lp ℝ 2 μ) r
  convert h using 1
  ext f
  simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, IsRelaxedSlope]
  exact exists_congr fun g => and_comm

/-- Finite sublevels are realized by slopes with the corresponding norm bound. -/
theorem relaxedSlopeEnergy_le_coe_iff (μ : Measure X) (f : Lp ℝ 2 μ) (r : ℝ≥0) :
    relaxedSlopeEnergy μ f ≤ (r : ℝ≥0∞) ^ 2 ↔
      ∃ g, IsRelaxedSlope μ f g ∧ ‖g‖ ≤ (r : ℝ) := by
  constructor
  · intro h
    have hf : f ∈ relaxedSlopeDomain μ := (relaxedSlopeEnergy_ne_top_iff μ f).mp
      (ne_of_lt (h.trans_lt (ENNReal.pow_lt_top ENNReal.coe_lt_top)))
    let g := minimalRelaxedSlope μ ⟨f, hf⟩
    have hg := isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨f, hf⟩
    refine ⟨g, hg.1, ?_⟩
    rw [hg.energy_eq] at h
    have hs : ‖g‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
      exact ENNReal.ofReal_le_ofReal_iff (sq_nonneg (r : ℝ)) |>.mp
        (by simpa only [ENNReal.ofReal_pow (NNReal.coe_nonneg r),
          ENNReal.ofReal_coe_nnreal] using h)
    nlinarith [norm_nonneg g, NNReal.coe_nonneg r]
  · rintro ⟨g, hg, hr⟩
    apply (iInf_le_of_le g (iInf_le_of_le hg le_rfl)).trans
    have hs := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg g) hr 2)
    simpa only [ENNReal.ofReal_pow (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal] using hs
/-- The relaxed energy is lower semicontinuous in the strong L2 topology. -/
theorem lowerSemicontinuous_relaxedSlopeEnergy (μ : Measure X) :
    LowerSemicontinuous (relaxedSlopeEnergy μ) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  by_cases hc : c = ⊤
  · simp only [hc, Iic_top, preimage_univ, isClosed_univ]
  · let r : ℝ≥0 := NNReal.sqrt c.toNNReal
    have hr : (r : ℝ≥0∞) ^ 2 = c := by
      rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_toNNReal hc]
    have heq : relaxedSlopeEnergy μ ⁻¹' Iic c =
        {f : Lp ℝ 2 μ | ∃ g, IsRelaxedSlope μ f g ∧ ‖g‖ ≤ (r : ℝ)} := by
      ext f
      change relaxedSlopeEnergy μ f ≤ c ↔ _
      rw [← hr]
      exact relaxedSlopeEnergy_le_coe_iff μ f r
    rw [heq]
    exact isClosed_exists_relaxedSlope_norm_le μ r

/-- The actual finite-energy domain is convex. -/
theorem convex_relaxedSlopeDomain (μ : Measure X) : Convex ℝ (relaxedSlopeDomain μ) := by
  rintro f ⟨g, hg⟩ u ⟨v, hv⟩ a b ha hb hab
  exact ⟨a • g + b • v, (convex_lipschitzSlopeGraph μ).closure hg hv ha hb hab⟩

/-- On its finite domain, the unhalved relaxed energy is convex. -/
theorem convexOn_relaxedSlopeEnergy (μ : Measure X) :
    ConvexOn ℝ (relaxedSlopeDomain μ) (fun f => (relaxedSlopeEnergy μ f).toReal) := by
  refine ⟨convex_relaxedSlopeDomain μ, ?_⟩
  intro f hf u hu a b ha hb hab
  let g := minimalRelaxedSlope μ ⟨f, hf⟩
  let v := minimalRelaxedSlope μ ⟨u, hu⟩
  have hg := isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨f, hf⟩
  have hv := isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨u, hu⟩
  change IsMinimalRelaxedSlope μ f g at hg
  change IsMinimalRelaxedSlope μ u v at hv
  have hmix : IsRelaxedSlope μ (a • f + b • u) (a • g + b • v) :=
    (convex_lipschitzSlopeGraph μ).closure hg.1 hv.1 ha hb hab
  have he : relaxedSlopeEnergy μ (a • f + b • u) ≤
      ENNReal.ofReal (‖a • g + b • v‖ ^ 2) :=
    iInf_le_of_le _ (iInf_le_of_le hmix le_rfl)
  have hn : ‖a • g + b • v‖ ≤ a * ‖g‖ + b * ‖v‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      using norm_add_le (a • g) (b • v)
  have hs := (convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg g) (norm_nonneg v) ha hb hab
  have hpow : ‖a • g + b • v‖ ^ 2 ≤ a * ‖g‖ ^ 2 + b * ‖v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  change (relaxedSlopeEnergy μ (a • f + b • u)).toReal ≤
    a * (relaxedSlopeEnergy μ f).toReal + b * (relaxedSlopeEnergy μ u).toReal
  rw [hg.energy_eq, hv.energy_eq, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)]
  exact hreal.trans hpow

/-- The real epigraph of the extended energy is convex; nonnegative heights
avoid the totalization of `ENNReal.ofReal` at negative reals. -/
theorem convex_relaxedSlopeEnergy_epigraph (μ : Measure X) :
    Convex ℝ {p : Lp ℝ 2 μ × ℝ | relaxedSlopeEnergy μ p.1 ≤ ENNReal.ofReal p.2 ∧
      0 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  have hpdom : p.1 ∈ relaxedSlopeDomain μ := (relaxedSlopeEnergy_ne_top_iff μ p.1).mp
    (ne_of_lt (hp.1.trans_lt ENNReal.ofReal_lt_top))
  have hqdom : q.1 ∈ relaxedSlopeDomain μ := (relaxedSlopeEnergy_ne_top_iff μ q.1).mp
    (ne_of_lt (hq.1.trans_lt ENNReal.ofReal_lt_top))
  have hdom := convex_relaxedSlopeDomain μ hpdom hqdom ha hb hab
  have hcv := (convexOn_relaxedSlopeEnergy μ).2 hpdom hqdom ha hb hab
  have hpr : (relaxedSlopeEnergy μ p.1).toReal ≤ p.2 := by
    simpa only [ENNReal.toReal_ofReal hp.2] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hp.1
  have hqr : (relaxedSlopeEnergy μ q.1).toReal ≤ q.2 := by
    simpa only [ENNReal.toReal_ofReal hq.2] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.1
  have hbnd : (relaxedSlopeEnergy μ (a • p.1 + b • q.1)).toReal ≤ a * p.2 + b * q.2 :=
    hcv.trans (add_le_add (mul_le_mul_of_nonneg_left hpr ha) (mul_le_mul_of_nonneg_left hqr hb))
  refine ⟨?_, add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
  have h := ENNReal.ofReal_le_ofReal hbnd
  rw [ENNReal.ofReal_toReal ((relaxedSlopeEnergy_ne_top_iff μ _).mpr hdom)] at h
  exact h

end MeasureTheory
