/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JointDisk
import RicciFlow.Analysis.Elliptic.DiskPenalty
import RicciFlow.Analysis.Distribution.JointSmoothing

/-! # A positive joint current passes every affine disk test

The convolution theorem works one spatial direction at a time.
Rotate the disk first, then choose the convolution. No simultaneous
estimate over an infinite family of directions is required.
-/

open Function Real Set Metric
open scoped ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ}
  {b : E → E → ℝ} {u : E → ℝ → ℝ} {A : E →L[ℝ] E}
  {p : E × ℝ × ℝ} {v : E} {a c : ℝ} {B : E × ℝ × ℝ → ℝ}

/-- Evaluate the input plus its local background along a lifted disk. -/
noncomputable def diskPotential (u : E → ℝ → ℝ) (B : E × ℝ × ℝ → ℝ)
    (γ : ℂ → E × ℝ × ℝ) (z : ℂ) : ℝ :=
  B (γ z) + u (γ z).1 (γ z).2.1

/-- The smooth local primitive supplies exactly the missing term in
the quarter Laplacian along the lifted disk. -/
theorem HasPositiveJointCurrent.disk_approximation
    (h : HasPositiveJointCurrent μ U R A b u)
    (ho : IsOpen U) (hb : ContDiff ℝ ∞ B)
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → jointDisk A p v a c z ∈ U ×ˢ (Ioo (-R) R ×ˢ univ))
    (primitive : ∀ z : ℂ, ‖z‖ ≤ 1 → let y := jointDisk A p v a c z
      leviTest A B v a c y.1 y.2.1 y.2.2 = b y.1 v / 2)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      |g z - diskPotential u B (jointDisk A p v a c) z| ≤ δ ∧ -δ ≤ Complex.diskLevi g z := by
  let γ := jointDisk A p v a c
  have cg : ContDiff ℝ ∞ γ := contDiff_jointDisk _ _ _ _ _
  have compact := (isCompact_closedBall (0 : ℂ) 1).image cg.continuous
  have sub : γ '' closedBall 0 1 ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact inside z (mem_closedBall_zero_iff.mp hz)
  obtain ⟨F, smooth, near⟩ := h.smooth_approximation ho compact sub v hd
  refine ⟨fun z => B (γ z) + F (γ z), (hb.comp cg).add (smooth.comp cg), fun z hz => ?_⟩
  have close := near (γ z) ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
  constructor
  · unfold diskPotential
    rw [add_sub_add_left_eq_sub]
    exact close.1
  · change -δ ≤ Complex.diskLevi (fun y => (B ∘ γ) y + (F ∘ γ) y) z
    rw [Complex.diskLevi_add (hb.comp cg) (smooth.comp cg)]
    unfold γ
    rw [diskLevi_comp_jointDisk, diskLevi_comp_jointDisk, primitive z hz]
    exact close.2 a c

/-- Rotation may change the spatial direction. Reapply the approximation
argument in that direction, on the same closed disk image. -/
theorem HasPositiveJointCurrent.submean (h : HasPositiveJointCurrent μ U R A b u)
    (ho : IsOpen U) (sq : ∀ v, A (A v) = -v) (hb : ContDiff ℝ ∞ B)
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → jointDisk A p v a c z ∈ U ×ˢ (Ioo (-R) R ×ˢ univ))
    (primitive : ∀ z : ℂ, ‖z‖ ≤ 1 → let y := jointDisk A p v a c z
      ∀ (w : E) (s t : ℝ), leviTest A B w s t y.1 y.2.1 y.2.2 = b y.1 w / 2)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    diskPotential u B (jointDisk A p v a c) 0 ≤
      ∫ i : Circle, diskPotential u B (jointDisk A p v a c) i ∂ν := by
  have cg := (contDiff_jointDisk A p v a c).continuous
  have cf : Continuous (diskPotential u B (jointDisk A p v a c)) :=
    (hb.continuous.comp cg).add (h.1.comp (cg.fst.prodMk cg.snd.fst))
  refine Complex.HasStrictDiskApproximation.submean
    (Complex.strictDiskApproximation_of_error ?_) (cf.comp continuous_subtype_val) ν
  intro i δ hd
  have rot := jointDisk_rotate p v a c A sq i
  have norm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(i : ℂ) * z‖ ≤ 1 := by simpa using hz
  change ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
    |g z - diskPotential u B (fun y => jointDisk A p v a c ((i : ℂ) * y)) z| ≤ δ ∧
      -δ ≤ Complex.diskLevi g z
  rw [rot]
  refine h.disk_approximation ho hb ?_ ?_ hd
  · intro z hz
    rw [← congrFun rot z]
    exact inside _ (norm z hz)
  · intro z hz
    rw [← congrFun rot z]
    exact primitive _ (norm z hz) _ _ _

end MeasureTheory
