/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseInvariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.RadialTail
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseEntry

/-! # Actual strict curvature barriers on the Bryant radial tail

The generic phase comparison and overlap slope argument adapt the independently
reviewed revision0.68 feasibility proofs. Original-profile assembly is separate.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Geometry.Riemannian
namespace BryantPhase

/-- The actual polynomial radial-concavity numerator in compact phase variables. -/
def phaseQ (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.1 + p.2 ^ 2

/-- Actual phase differentiation, retained from the bounded E67 calculation. -/
theorem hasDerivAt_phaseQ {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (BryantPhase.field (γ t)) t) :
    HasDerivAt (fun u => phaseQ (γ u))
      ((4 * (γ t).1 ^ 2 - 1) * phaseQ (γ t) +
        (γ t).1 ^ 2 * (2 * (γ t).1 - 1)) t := by
  have hX := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hY := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have h := ((hX.pow 2).sub hX).add (hY.pow 2)
  change HasDerivAt (fun u => phaseQ (γ u)) _ t at h
  convert h using 1
  dsimp [phaseQ, BryantPhase.field]
  ring

/-- The actual scalar comparison preserves strictly negative Q for every forward
phase time. No field equation is asserted on the artificial negative-time extension. -/
theorem phaseQ_neg_forward {γ : ℝ → ℝ × ℝ} (hc : Continuous γ)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt γ (BryantPhase.field (γ t)) t)
    (hX : ∀ t ∈ Ioi (0 : ℝ), 0 < (γ t).1 ∧ (γ t).1 < 1 / 2)
    (hq0 : phaseQ (γ 0) < 0) :
    ∀ t ∈ Ici (0 : ℝ), phaseQ (γ t) < 0 := by
  have hq : Continuous (fun t => phaseQ (γ t)) :=
    (hc.fst.pow 2).sub hc.fst |>.add (hc.snd.pow 2)
  have hp := ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul
    (a := fun t => 4 * (γ t).1 ^ 2 - 1) (u := fun t => -phaseQ (γ t))
    (by fun_prop) hq.neg.continuousOn (neg_pos.mpr hq0)
    (fun t ht => (hasDerivAt_phaseQ (hd t ht)).neg) (by
      intro t ht
      have hf : (γ t).1 ^ 2 * (2 * (γ t).1 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [(hX t ht).2])
      linarith)
  intro t ht
  exact neg_pos.mp (hp t ht)

/-- A genuine phase curve with negative initial Q gives positive actual tail
warping derivative and strictly negative actual second derivative on the full tail. -/
theorem actual_tail_signs {γ : ℝ → ℝ × ℝ} {C L₀ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ t ∈ Ici (0 : ℝ), BryantPhase.energy (γ t) ≤ L₀)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (BryantPhase.field (γ t)) t)
    (hX : ∀ t ∈ Ici (0 : ℝ), 0 < (γ t).1 ∧ (γ t).1 < 1 / 2)
    (hY : ∀ t ∈ Ici (0 : ℝ), 0 < (γ t).2)
    (hq0 : phaseQ (γ 0) < 0) (r₀ : ℝ) :
    ∀ r ∈ Ioi r₀, 0 < BryantPhase.radialWarping C γ r₀ r ∧
      0 < deriv (BryantPhase.radialWarping C γ r₀) r ∧
      deriv (deriv (BryantPhase.radialWarping C γ r₀)) r < 0 := by
  have hq := phaseQ_neg_forward hγ.continuous
    (fun t ht => hd t (Ioi_subset_Ici_self ht)) (fun t ht => hX t (Ioi_subset_Ici_self ht)) hq0
  obtain ⟨hp, hlo, _, _, _, _, _, _, _, _, hi, _⟩ :=
    BryantPhase.radial_coordinate_and_inverse hγ hC hL₀ hL r₀
  obtain ⟨_, _, htail⟩ := BryantPhase.radial_tail_equations hγ hC hL₀ hL hd hY r₀
  intro r hr
  have ht : BryantPhase.radialInverse C γ r₀ r ∈ Ici (0 : ℝ) :=
    Ioi_subset_Ici_self (hi r hr).1
  have hspeed := hp.trans_le (hlo _ ht)
  obtain ⟨hw, hw1, hw2, _⟩ := htail r hr
  refine ⟨hw, ?_, ?_⟩
  · rw [hw1.deriv]
    exact div_pos (hX _ ht).1 (hY _ ht)
  · rw [hw2.deriv]
    exact div_neg_of_neg_of_pos (hq _ ht) (mul_pos (hY _ ht) hspeed)

/-- Strict actual concavity transports a local overlap bound on the slope to
the whole open tail. The initial overlap is nonempty and no endpoint value is used. -/
theorem slope_lt_one_from_overlap {W : ℝ → ℝ} {r₀ a : ℝ} (ha : r₀ < a)
    (hconc : ∀ r ∈ Ioi r₀, deriv (deriv W) r < 0)
    (hoverlap : ∀ r ∈ Ioo r₀ a, deriv W r < 1) :
    ∀ r ∈ Ioi r₀, deriv W r < 1 := by
  have hc : ContinuousOn (deriv W) (Ioi r₀) := fun r hr =>
    (differentiableAt_of_deriv_ne_zero (hconc r hr).ne).continuousAt.continuousWithinAt
  have hm : StrictAntiOn (deriv W) (Ioi r₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioi r₀) hc (by simpa only [interior_Ioi] using hconc)
  intro r hr
  obtain ⟨b, hb0, hb⟩ := exists_between (lt_min hr ha)
  exact (hm hb0 hr (hb.trans_le (min_le_left _ _))).trans
    (hoverlap b ⟨hb0, hb.trans_le (min_le_right _ _)⟩)

/-- A true original-profile overlap supplies the local slope bound through an
actual chain derivative. Concavity then carries it across the full tail. -/
theorem actual_original_overlap_slope_bound {A W : ℝ → ℝ} {r₀ a d : ℝ}
    (ha : r₀ < a) (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d))
    (hdom : ∀ r ∈ Ioo r₀ a, r ^ 2 ∈ Ioo (-d) d)
    (hmatch : EqOn W (radialProfileWarping A) (Ioo r₀ a))
    (hsmall : ∀ r ∈ Ioo r₀ a, radialProfileSlope A (r ^ 2) < 1)
    (hconc : ∀ r ∈ Ioi r₀, deriv (deriv W) r < 0) :
    ∀ r ∈ Ioi r₀, deriv W r < 1 := by
  apply slope_lt_one_from_overlap ha hconc
  intro r hr
  have hAd := ((hA.contDiffAt (isOpen_Ioo.mem_nhds (hdom r hr))).differentiableAt
    (by simp)).hasDerivAt
  have hd : HasDerivAt (radialProfileWarping A) (radialProfileSlope A (r ^ 2)) r := by
    convert (hasDerivAt_id r).mul
      (hAd.comp (h := fun t : ℝ => t ^ 2) r ((hasDerivAt_id r).pow 2)) using 1
    · rfl
    · simp only [Function.comp_apply, id_eq, Nat.reduceSub, pow_one, mul_one, one_mul,
        radialProfileSlope]
      ring
  have he : W =ᶠ[𝓝 r] radialProfileWarping A := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact hmatch ht
  rw [he.deriv_eq, hd.deriv]
  exact hsmall r hr

/-- The compact numerator is the actual original branch numerator divided by
its nonzero squared denominator. -/
theorem phaseQ_eq_original_numerator {A B : ℝ → ℝ} {s : ℝ}
    (hy : BryantProfile.phaseY A B s ≠ 0) :
    phaseQ (BryantProfile.compactPhase A B s) =
      (radialProfileSlope A s ^ 2 - radialProfileSlope A s * BryantProfile.phaseY A B s + 1) /
        BryantProfile.phaseY A B s ^ 2 := by
  dsimp [phaseQ, BryantProfile.compactPhase]
  field_simp [hy]

end BryantPhase
