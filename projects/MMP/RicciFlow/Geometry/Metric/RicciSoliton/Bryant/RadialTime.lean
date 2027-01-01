/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseSystem
import RicciFlow.Analysis.Integration.PositivePrimitive
import RicciFlow.Analysis.Calculus.ScalarTailInverse
import DifferentialGeometry.Analysis.ODE.Regularity.FirstOrderSmoothness
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Actual radial coordinate of a controlled forward Bryant phase curve -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BryantPhase

/-- Positive radial speed derived from the conserved normalization and energy. -/
def radialSpeed (C : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 - energy (γ t)) / C)

/-- The actual anchored radial coordinate, defined by its speed integral. -/
def radialCoordinate (C : ℝ) (γ : ℝ → ℝ × ℝ) (r₀ t : ℝ) : ℝ :=
  r₀ + ∫ u in (0 : ℝ)..t, radialSpeed C γ u

/-- Canonical inverse on the positive phase-time domain; claims about this
function are restricted to the actual open radial image. -/
def radialInverse (C : ℝ) (γ : ℝ → ℝ × ℝ) (r₀ : ℝ) : ℝ → ℝ :=
  Function.invFunOn (radialCoordinate C γ r₀) (Ioi 0)

/-- The energy bound produces full radial coverage and a genuine smooth inverse
on the entire open tail. No radial coordinate, range or inverse is an input. -/
theorem radial_coordinate_and_inverse {γ : ℝ → ℝ × ℝ} {C L₀ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ t ∈ Ici (0 : ℝ), energy (γ t) ≤ L₀) (r₀ : ℝ) :
    let q := radialSpeed C γ
    let R := radialCoordinate C γ r₀
    let S := radialInverse C γ r₀
    (0 < Real.sqrt ((1 - L₀) / C)) ∧
    (∀ t ∈ Ici (0 : ℝ), Real.sqrt ((1 - L₀) / C) ≤ q t) ∧
    (∀ t, HasDerivAt R (q t) t) ∧
    (∀ t ∈ Ici (0 : ℝ), r₀ + Real.sqrt ((1 - L₀) / C) * t ≤ R t) ∧
    StrictMonoOn R (Ici 0) ∧ Tendsto R atTop atTop ∧
    R '' Ici 0 = Ici r₀ ∧ R '' Ioi 0 = Ioi r₀ ∧
    ContDiffOn ℝ ∞ R (Ioi 0) ∧ ContDiffOn ℝ ∞ S (Ioi r₀) ∧
    (∀ r ∈ Ioi r₀, S r ∈ Ioi 0 ∧ R (S r) = r ∧
      HasDerivAt S (1 / q (S r)) r) ∧
    (∀ t ∈ Ioi (0 : ℝ), S (R t) = t) := by
  let q := radialSpeed C γ
  let R := radialCoordinate C γ r₀
  have hE : ContDiff ℝ ∞ (fun t => energy (γ t)) := by
    exact contDiff_const.mul ((hγ.fst.pow 2).add (hγ.snd.pow 2))
  have hc : 0 < Real.sqrt ((1 - L₀) / C) :=
    Real.sqrt_pos.2 (div_pos (sub_pos.2 hL₀) hC)
  have hlo (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : Real.sqrt ((1 - L₀) / C) ≤ q t := by
    exact Real.sqrt_le_sqrt
      ((div_le_div_iff_of_pos_right hC).2 (by linarith [hL t ht]))
  have hqc : Continuous q := ((continuous_const.sub hE.continuous).div_const C).sqrt
  have hqs : ContDiffOn ℝ ∞ q (Ioi 0) := by
    apply ((contDiffOn_const.sub hE.contDiffOn).div_const C).sqrt
    intro t ht
    exact ne_of_gt (div_pos (sub_pos.2 ((hL t (Ioi_subset_Ici_self ht)).trans_lt hL₀)) hC)
  obtain ⟨hd, hg, hm, htop, hclosed, hopen⟩ :=
    intervalIntegral.primitive_full_forward_range hqc hc hlo r₀
  have hR : ContDiffOn ℝ ∞ R (Ioi 0) :=
    DifferentialGeometry.Analysis.ODE.contDiffOn_infty_of_hasDerivAt
      (v := fun t _ => q t) isOpen_Ioi
      (fun t ht => (hqs.contDiffAt (isOpen_Ioi.mem_nhds ht)).comp
        (t, R t) contDiffAt_fst) (fun t _ => hd t)
  obtain ⟨hs, hi, hl⟩ := ScalarTailInverse.canonical_inverse_on_open_tail hR
    (hm.mono Ioi_subset_Ici_self).injOn hopen (fun t _ => hd t)
    (fun t ht => hc.trans_le (hlo t (Ioi_subset_Ici_self ht)))
  exact ⟨hc, hlo, hd, hg, hm, htop, hclosed, hopen, hR, hs, hi, hl⟩

/-- The actual phase equation differentiates the energy-derived speed. The
normalization is any positive C, not a silently fixed unit constant. -/
theorem hasDerivAt_radialSpeed {γ : ℝ → ℝ × ℝ} {C t : ℝ}
    (hC : 0 < C) (hL : energy (γ t) < 1)
    (hd : HasDerivAt γ (field (γ t)) t) :
    HasDerivAt (radialSpeed C γ) (2 * (γ t).1 ^ 2 * radialSpeed C γ t) t := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hE := hasDerivAt_energy (X := fun s => (γ s).1) (Y := fun s => (γ s).2) hx hy
  have hp : 0 < (1 - energy (γ t)) / C := div_pos (sub_pos.2 hL) hC
  have hs := Real.sq_sqrt hp.le
  have hn : Real.sqrt ((1 - energy (γ t)) / C) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hp)
  change HasDerivAt (fun s => Real.sqrt ((1 - energy (γ s)) / C))
    (2 * (γ t).1 ^ 2 * Real.sqrt ((1 - energy (γ t)) / C)) t
  change HasDerivAt (fun s => energy (γ s)) (-4 * (γ t).1 ^ 2 * (1 - energy (γ t))) t at hE
  convert (((hE.const_sub 1).div_const C).sqrt (ne_of_gt hp)) using 1
  field_simp [ne_of_gt hC, hn]
  have hs' := (eq_div_iff (ne_of_gt hC)).mp hs
  nlinarith

end BryantPhase
