/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.HarmonicCorrection
import RicciFlow.Analysis.Elliptic.SmallAxis

/-! # Arbitrarily small tests from a normal line in a disk chart -/

open Filter MeasureTheory Set Complex Metric
open scoped ContDiff Topology

namespace Real

variable {E I Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- One local parametrization in a chart whose holomorphic disks are
registered. A change of primitive by a harmonic function is allowed.
The equalities and the Cauchy–Riemann condition need hold only near
the origin. No measured scalar or sign is specified. -/
def HasRegisteredGerm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (y : Y) (f : Y → ℝ) (F : ℂ → ℝ) : Prop :=
  ∃ (J : E →L[ℝ] E) (O L : Set Y) (z : Y → E) (a b : Y → ℝ)
      (χ : ℂ → Y) (γ : ℂ → E) (H : ℂ → ℝ) (ν : Measure Circle),
    RegistersDisks D J z O L ∧ ContinuousOn a L ∧
    (∀ j, (D j).carrier ⊆ L → (D j).Represents a b) ∧
    Continuous χ ∧ χ 0 = y ∧ ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ H ∧
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), χ w ∈ L ∧ z (χ w) = γ w ∧
      fderiv ℝ γ w Complex.I = J (fderiv ℝ γ w 1) ∧ diskLevi H w = 0 ∧
      F w = a (χ w) + f (χ w) + H w

variable [T2Space Y] [BorelSpace Y] {D : I → LeviMean Y}
  {y : Y} {f : Y → ℝ} {F : ℂ → ℝ}

/-- First fit the normal line into the prescribed neighborhood and
all the local identities. Register that small disk and use harmonic
cancellation to read exactly the desired correction on it. -/
theorem HasRegisteredGerm.measure (germ : HasRegisteredGerm E D y f F)
    (cf : Continuous f) (hf : ContDiff ℝ ∞ F) :
    MeasuresLevi D y f (diskLevi F 0) := by
  obtain ⟨J, O, L, z, a, b, χ, γ, H, ν, disks, ca, rep, cχ, center, cg, ch, hp, hi, near⟩ := germ
  refine ⟨F, hf, rfl, ?_⟩
  intro N hn ε he
  have loc : ∀ᶠ w in 𝓝 (0 : ℂ), χ w ∈ N := cχ.continuousAt (center.symm ▸ hn)
  obtain ⟨r, hr, small, valid⟩ := exists_small_axis (near.and loc) he
  have scale : ContDiff ℝ ∞ (fun w : ℂ => r • w) := by fun_prop
  let φ := fun w : ℂ => χ (r • w)
  have cp : Continuous φ := cχ.comp scale.continuous
  have shrunk (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖r • w‖ < 2 * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hw).trans_lt (by linarith)
  have cr := isChartDisk_rescale cg
    (s := 2 * r) (fun w hw => (valid w hw).1.2.2.1) hr (by linarith)
  obtain ⟨j, sub, at0, push⟩ := disks.register φ _ ν hp hi cr cp.continuousOn
    (fun w hw => (valid _ (shrunk w (mem_closedBall_zero_iff.mp hw))).1.2.1)
    (fun w hw => (valid _ (shrunk w (mem_closedBall_zero_iff.mp hw))).1.1)
  have inside : (D j).carrier ⊆ L ∩ N := by
    intro p h
    obtain ⟨w, hw, rfl⟩ := sub h
    have fact := valid _ (shrunk w (mem_closedBall_zero_iff.mp hw))
    exact ⟨fact.1.1, fact.2⟩
  let G := fun w : ℂ => F (r • w)
  let R := fun w : ℂ => H (r • w)
  have sm : ContDiff ℝ ∞ R := ch.comp scale
  have zero (w : ℂ) (hw : ‖w‖ < 1) : diskLevi R w = 0 := by
    have harm := (valid _ (shrunk w hw.le)).1.2.2.2.1
    have eq : R = fun z : ℂ => H (r * z) := by funext z; rw [← real_smul]
    rw [real_smul] at harm
    rw [eq, diskLevi_scale ch, harm, mul_zero]
  have subL := inside.trans inter_subset_left
  have test := (rep j subL).harmonic (F := G) (f := f) (ca.mono subL) cp at0 push sm zero
    (fun w hw => (valid _ (shrunk w hw)).1.2.2.2.2)
  have cont : Continuous G := hf.continuous.comp scale.continuous
  refine ⟨j, r, ν, φ, fun w => G w - f (φ w), inside.trans inter_subset_right, hr,
    small, hp, hi, cp, cont.sub (cf.comp cp), test, ?_, ?_⟩
  · simpa [φ] using center
  intro w _
  simp [G, real_smul]

end Real
