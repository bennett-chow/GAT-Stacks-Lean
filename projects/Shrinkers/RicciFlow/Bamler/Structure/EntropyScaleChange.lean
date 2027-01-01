/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashDoubling

/-!
# The printed entropy-scale alternative in Bamler III

In `Prop_inheriting_bounds`, the second pole is assigned the first pole's
backward time gap. Its earlier reference is `t₁ - (t₀ - s)`. Nash monotonicity and the
two-scale estimate from Bamler I, `eq_NN_doubling`, transfer this to the
common reference `s` with a dimensionless uniform loss. The supplied kernel
must be defined at the printed earlier reference.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- A uniform loss for changing the printed second-pole backward scale to
the common reference zero when its pole time is at most `1 + L`. -/
def entropyScaleChangeLoss (n : ℕ) (A L : ℝ≥0) : ℝ :=
  (n : ℝ) / 2 * Real.log ((1 + L) * (1 + 2 * A * L / n))

/-- The scale-change loss is nonnegative, including zero budgets. -/
theorem entropyScaleChangeLoss_nonneg (n : ℕ) (A L : ℝ≥0) :
    0 ≤ entropyScaleChangeLoss n A L := by
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  have h0 : (1 : ℝ) ≤ 1 + L := le_add_of_nonneg_right L.coe_nonneg
  have h1 : (1 : ℝ) ≤ 1 + 2 * A * L / n := le_add_of_nonneg_right (by positivity)
  simpa only [one_mul] using mul_le_mul h0 h1 zero_le_one (by positivity)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The printed second-pole entropy bound implies a common-reference bound
at every positive comparison scale, with the same explicit uniform loss.
Its earlier reference must belong to the actual kernel slab. -/
theorem pointedNashEntropy_ge_of_scale_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s r t₀ t₁ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁) (ht₁b : t₁ ≤ b)
    (hscale : a ≤ t₁ - (t₀ - s)) (A L : ℝ≥0)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL : t₁ - r ≤ L * (r - s)) (x : M) (Y : ℝ)
    (hN : -Y ≤ pointedNashEntropy S.family.metric K (t₁ - (t₀ - s)) t₁ x) :
    -(Y + entropyScaleChangeLoss (Module.finrank ℝ E) A L) ≤
      pointedNashEntropy S.family.metric K s t₁ x := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have ht₀p : 0 < t₀ - s := sub_pos.mpr (hsr.trans_le ht₀)
  have ht₁p : 0 < t₁ - s := sub_pos.mpr (hsr.trans_le ht₁)
  have hflow' : Ioo a t₁ ⊆ J.regular :=
    fun q hq ↦ hflow ⟨hq.1, hq.2.trans_le ht₁b⟩
  have hcarrier' : Icc a t₁ ⊆ J.carrier :=
    fun q hq ↦ hcarrier ⟨hq.1, hq.2.trans ht₁b⟩
  rcases le_total t₀ t₁ with ht | ht
  · have hcmp := pointedNashEntropy_two_scale S hS hK hg ht₁b hflow' hcarrier'
      hn ht₀p (sub_le_sub_right ht s) (show t₁ - s ≤ t₁ - a by linarith only [has]) x
      (show ∀ y, -(A : ℝ) / (r - s) ≤ S.scalar (t₁ - (t₁ - s)) y by
        simpa only [sub_sub_cancel, SolutionOn.scalar, SolutionFamily.scalar,
          SolutionOn.family_metric] using hR)
    have hr : (t₁ - s) / (t₀ - s) ≤ 1 + L := by
      apply (div_le_iff₀ ht₀p).mpr
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right ht₀ s)
        (by positivity : (0 : ℝ) ≤ 1 + L)
      nlinarith only [hL, hm]
    have hdiff : (t₁ - t₀) / (r - s) ≤ L :=
      (div_le_iff₀ hΔ).mpr (by linarith only [hL, ht₀])
    have hc : 0 ≤ 2 * (A : ℝ) / n := by positivity
    have hs : 1 - (2 * (-(A : ℝ) / (r - s)) / n) * ((t₁ - s) - (t₀ - s)) ≤
        1 + 2 * A * L / n := by
      calc
        _ = 1 + (2 * (A : ℝ) / n) * ((t₁ - t₀) / (r - s)) := by ring
        _ ≤ 1 + (2 * (A : ℝ) / n) * L :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff hc)
        _ = _ := by ring
    have hs0 : 0 ≤ 1 - (2 * (-(A : ℝ) / (r - s)) / n) * ((t₁ - s) - (t₀ - s)) := by
      rw [show 1 - (2 * (-(A : ℝ) / (r - s)) / n) * ((t₁ - s) - (t₀ - s)) =
        1 + (2 * (A : ℝ) / n) * ((t₁ - t₀) / (r - s)) by ring]
      exact add_nonneg zero_le_one (mul_nonneg hc (div_nonneg (sub_nonneg.mpr ht) hΔ.le))
    have hf := mul_le_mul hr hs hs0 (by positivity : (0 : ℝ) ≤ 1 + L)
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hcmp.1 hf)
      (by positivity : (0 : ℝ) ≤ n / 2)
    have hh := hcmp.2.1
    simp only [sub_sub_cancel] at hh
    change -(Y + (n : ℝ) / 2 * Real.log ((1 + L) * (1 + 2 * A * L / n))) ≤ _
    linarith only [hh, hlog, hN]
  · have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg ht₁b
      hflow' hcarrier' hn x
      ⟨ht₁p, by linarith only [has]⟩ ⟨ht₀p, by linarith only [hscale]⟩ (sub_le_sub_right ht s)
    simp only [sub_sub_cancel] at hmono
    have hloss := entropyScaleChangeLoss_nonneg n A L
    linarith only [hN, hmono, hloss]


/-- The printed second-pole entropy assumption implies a common-reference
bound, provided its earlier reference belongs to the actual kernel slab.
Both orders of the two pole times are included. -/
theorem pointedNashEntropy_zero_ge_of_scale_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t₀ t₁ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ 0) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁) (ht₁b : t₁ ≤ b)
    (hscale : a ≤ t₁ - t₀) (A L : ℝ≥0)
    (hR : ∀ y, -(A : ℝ) ≤ metricScalarAt (S.family.metric 0) y)
    (hL : t₁ - 1 ≤ L) (x : M) (Y : ℝ)
    (hN : -Y ≤ pointedNashEntropy S.family.metric K (t₁ - t₀) t₁ x) :
    -(Y + entropyScaleChangeLoss (Module.finrank ℝ E) A L) ≤
      pointedNashEntropy S.family.metric K 0 t₁ x := by
  have h := pointedNashEntropy_ge_of_scale_bound S hS hK hg hflow hcarrier
    ha (by norm_num : (0 : ℝ) < 1) ht₀ ht₁ ht₁b (by simpa using hscale) A L
    (by simpa using hR) (by simpa using hL) x Y (by simpa using hN)
  exact h

end RicciFlow.Bamler.Structure
