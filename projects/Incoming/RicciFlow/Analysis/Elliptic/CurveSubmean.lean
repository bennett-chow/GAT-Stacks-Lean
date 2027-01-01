/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CurveTrace
import RicciFlow.Analysis.Elliptic.CompactDirections
import RicciFlow.Analysis.Elliptic.JointSubmean

/-! # A positive joint current passes nonlinear holomorphic disk tests

A compact family of velocities allows the regularization to precede
restriction to the disk. Cauchy–Riemann is required near the closed
disk, so that a smooth extension outside that neighborhood is harmless.
-/

open Function Set Metric Filter Real
open scoped ContDiff Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ}
  {b : E → E → ℝ} {u : E → ℝ → ℝ} {A : E →L[ℝ] E}
  {γ : ℂ → E × ℝ × ℝ} {B : E × ℝ × ℝ → ℝ}

/-- One approximation controls the whole disk even when its tangent
directions vary. The primitive is used on the image alone. -/
theorem HasPositiveJointCurrent.curve_approximation
    (h : HasPositiveJointCurrent μ U R A b u)
    (ho : IsOpen U) (joint : Continuous (uncurry b)) (sq : ∀ v, A (A v) = -v)
    (hb : ContDiff ℝ ∞ B) (cg : ContDiff ℝ ∞ γ)
    (cr : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ w in 𝓝 z,
      fderiv ℝ γ w Complex.I = jointComplex A (fderiv ℝ γ w 1))
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → γ z ∈ U ×ˢ (Ioo (-R) R ×ˢ univ))
    (primitive : ∀ z : ℂ, ‖z‖ ≤ 1 → let y := γ z
      ∀ (w : E) (s t : ℝ), leviTest A B w s t y.1 y.2.1 y.2.2 = b y.1 w / 2)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      |g z - diskPotential u B γ z| ≤ δ ∧ -δ ≤ Complex.diskLevi g z := by
  let v := fun z => (fderiv ℝ γ z 1).1
  have cv : Continuous v :=
    ((cg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).fst
  have compact := isCompact_closedBall (0 : ℂ) 1
  have sub : γ '' closedBall 0 1 ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact inside z (mem_closedBall_zero_iff.mp hz)
  have nonempty : (v '' closedBall 0 1).Nonempty :=
    ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨F, smooth, near⟩ :=
    h.smooth_on_directions joint (compact.image cv) nonempty ho (compact.image cg.continuous) sub hd
  refine ⟨fun z => B (γ z) + F (γ z), (hb.comp cg).add (smooth.comp cg), fun z hz => ?_⟩
  have mem : z ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr hz
  obtain ⟨close, low⟩ := near (γ z) ⟨z, mem, rfl⟩
  constructor
  · simpa only [diskPotential, add_sub_add_left_eq_sub] using close
  · change -δ ≤ Complex.diskLevi (fun y => (B ∘ γ) y + (F ∘ γ) y) z
    rw [Complex.diskLevi_add (hb.comp cg) (smooth.comp cg),
      diskLevi_curve cg sq (cr z hz) hb, diskLevi_curve cg sq (cr z hz) smooth, primitive z hz]
    exact low _ ⟨z, mem, rfl⟩ _ _

/-- The trace of the rotated approximation equals the original trace
at the rotated point. No choice of frame along the disk is required. -/
theorem HasPositiveJointCurrent.curve_submean (h : HasPositiveJointCurrent μ U R A b u)
    (ho : IsOpen U) (joint : Continuous (uncurry b)) (sq : ∀ v, A (A v) = -v)
    (hb : ContDiff ℝ ∞ B) (cg : ContDiff ℝ ∞ γ)
    (cr : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ w in 𝓝 z,
      fderiv ℝ γ w Complex.I = jointComplex A (fderiv ℝ γ w 1))
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → γ z ∈ U ×ˢ (Ioo (-R) R ×ˢ univ))
    (primitive : ∀ z : ℂ, ‖z‖ ≤ 1 → let y := γ z
      ∀ (w : E) (s t : ℝ), leviTest A B w s t y.1 y.2.1 y.2.2 = b y.1 w / 2)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    diskPotential u B γ 0 ≤ ∫ i : Circle, diskPotential u B γ i ∂ν := by
  have cf : Continuous (diskPotential u B γ) :=
    (hb.continuous.comp cg.continuous).add
      (h.1.comp (cg.continuous.fst.prodMk cg.continuous.snd.fst))
  refine Complex.HasStrictDiskApproximation.submean
    (Complex.strictDiskApproximation_of_error ?_) (cf.comp continuous_subtype_val) ν
  intro i δ hd
  obtain ⟨g, hg, approx⟩ := h.curve_approximation ho joint sq hb cg cr inside primitive hd
  refine ⟨fun z => g ((i : ℂ) * z), hg.comp (contDiff_const.mul contDiff_id), fun z hz => ?_⟩
  have small : ‖(i : ℂ) * z‖ ≤ 1 := by simpa using hz
  rw [Complex.diskLevi_scale hg, Circle.norm_coe, one_pow, one_mul]
  exact approx _ small

end MeasureTheory
