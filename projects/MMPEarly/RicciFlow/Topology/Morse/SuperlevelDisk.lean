/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Morse.ExtremumChart
import DifferentialGeometry.Topology.Morse.QuadraticComponent
import DifferentialGeometry.Topology.Morse.RegularLevel.Components
import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Smooth disks bounded by regular superlevels below a Morse maximum -/

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

/-- The component below a nondegenerate local maximum is a smooth closed disk
when the entire intervening value band is compact and has no lower critical
value. The partial diffeomorphism extends across the closed ball; its center
is not asserted to be the marked maximum. -/
theorem exists_partialDiffeomorph_closedBall_superlevel_component
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmax : IsLocalMax f p)
    {a : ℝ} (ha : a < f p) (hcompact : IsCompact (f ⁻¹' Icc a (f p)))
    (hregular : ∀ x, f x ∈ Ico a (f p) → ¬ IsCriticalPointAt I f x) :
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let C := connectedComponentIn {x | a ≤ f x} p
    ∃ r : ℝ, 0 < r ∧ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞,
      closedBall 0 r ⊆ Ψ.source ∧
      Ψ '' closedBall 0 r = C ∧
      Ψ '' ball 0 r = interior C ∧
      Ψ '' ball 0 r = C ∩ {x | a < f x} ∧
      Ψ '' sphere 0 r = frontier C ∧
      Ψ '' sphere 0 r = C ∩ {x | f x = a} ∧
      p ∈ Ψ '' ball 0 r := by
  dsimp only
  obtain ⟨R, hR, χ, hsource, hχ0, hnormal⟩ :=
    exists_quadratic_chart_of_isLocalMax hf hnd hmax
  obtain ⟨r, hr, hrsmall⟩ :=
    exists_between (lt_min hR (Real.sqrt_pos.mpr (sub_pos.mpr ha)))
  have hrsq : r ^ 2 < f p - a := by
    have h := (sq_lt_sq₀ hr.le (Real.sqrt_nonneg (f p - a))).mpr
      (hrsmall.trans_le (min_le_right _ _))
    rwa [Real.sq_sqrt (sub_pos.mpr ha).le] at h
  let b := f p - r ^ 2 / 2
  have hab : a < b := by dsimp [b]; nlinarith [sq_nonneg r]
  have hbp : b < f p := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  have hrsource : closedBall 0 r ⊆ χ.source := by
    rw [hsource]
    exact closedBall_subset_ball (hrsmall.trans_le (min_le_left _ _))
  have hcap := χ.toOpenPartialHomeomorph.closedBall_image_eq_connectedComponentIn_superlevel
    hr.le (isCompact_closedBall 0 r) hrsource (by norm_num : (-1 : ℝ) < 0)
    (f := f) (fun y hy => by
      change f (χ y) = f (χ 0) + (-1) / 2 * ‖y‖ ^ 2
      rw [hχ0, hnormal y hy]
      ring)
  have hb : f (χ 0) + (-1) / 2 * r ^ 2 = b := by rw [hχ0]; dsimp [b]; ring
  change χ '' closedBall 0 r =
    connectedComponentIn (f ⁻¹' Ici (f (χ 0) + (-1) / 2 * r ^ 2)) (χ 0) at hcap
  rw [hb, hχ0] at hcap
  change χ '' closedBall 0 r = connectedComponentIn {x | b ≤ f x} p at hcap
  obtain ⟨Φ, _, hopen, hcomponents, _⟩ :=
    exists_diffeomorph_superlevel_components_of_no_critical_values hf hab.le
      (hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (fun _ hx => ⟨hx.1, hx.2.trans hbp.le⟩))
      (fun x hx => hregular x ⟨hx.1, hx.2.trans_lt hbp⟩)
  let Ψ := χ.trans Φ.symm.toPartialDiffeomorph
  have hΨsource : closedBall 0 r ⊆ Ψ.source := by
    intro y hy
    exact ⟨hrsource hy, mem_univ _⟩
  have hΨclosed : Ψ '' closedBall 0 r = connectedComponentIn {x | a ≤ f x} p := by
    change (fun y => Φ.symm (χ y)) '' closedBall 0 r = _
    rw [← image_image (⇑Φ.symm) (χ : _ → _) (closedBall 0 r), hcap,
      ← hcomponents p hbp.le, image_image]
    simp only [Φ.symm_apply_apply, image_id']
  have hgt (y : M) : a < f (Φ.symm y) ↔ b < f y := by
    constructor
    · intro hy
      have hm : y ∈ Φ '' {x | a < f x} := ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
      rwa [hopen] at hm
    · intro hy
      have hm : y ∈ Φ '' {x | a < f x} := by rw [hopen]; exact hy
      obtain ⟨x, hx, rfl⟩ := hm
      simpa only [Φ.symm_apply_apply, mem_ofPred_eq] using hx
  have hΨball : Ψ '' ball 0 r =
      connectedComponentIn {x | a ≤ f x} p ∩ {x | a < f x} := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨hΨclosed ▸ mem_image_of_mem Ψ (ball_subset_closedBall hy), ?_⟩
      change a < f (Φ.symm (χ y))
      apply (hgt (χ y)).mpr
      rw [hnormal y (hrsource (ball_subset_closedBall hy))]
      have hyn : ‖y‖ < r := mem_ball_zero_iff.mp hy
      dsimp [b]
      nlinarith [norm_nonneg y]
    · rintro x ⟨hx, hax⟩
      obtain ⟨y, hy, rfl⟩ := hΨclosed.symm ▸ hx
      refine ⟨y, ?_, rfl⟩
      change a < f (Φ.symm (χ y)) at hax
      have hby := (hgt (χ y)).mp hax
      rw [hnormal y (hrsource hy)] at hby
      rw [mem_ball_zero_iff]
      dsimp [b] at hby
      nlinarith [norm_nonneg y]
  have hΨinterior : Ψ '' ball 0 r =
      interior (connectedComponentIn {x | a ≤ f x} p) := by
    have hi := Ψ.toOpenPartialHomeomorph.image_interior_of_subset_source hΨsource
    change Ψ '' interior (closedBall 0 r) = interior (Ψ '' closedBall 0 r) at hi
    rw [interior_closedBall _ hr.ne', hΨclosed] at hi
    exact hi
  have hCcompact : IsCompact (connectedComponentIn {x | a ≤ f x} p) := by
    rw [← hΨclosed]
    exact (isCompact_closedBall 0 r).image_of_continuousOn
      (Ψ.contMDiffOn.continuousOn.mono hΨsource)
  have hΨfrontier : Ψ '' sphere 0 r =
      frontier (connectedComponentIn {x | a ≤ f x} p) := by
    have hb := Ψ.toOpenPartialHomeomorph.image_frontier_of_subset_source hΨsource
      isClosed_closedBall (by
        change IsClosed (Ψ '' closedBall 0 r)
        rw [hΨclosed]
        exact hCcompact.isClosed)
    change Ψ '' frontier (closedBall 0 r) = frontier (Ψ '' closedBall 0 r) at hb
    rw [frontier_closedBall _ hr.ne', hΨclosed] at hb
    exact hb
  have hΨlevel : Ψ '' sphere 0 r =
      connectedComponentIn {x | a ≤ f x} p ∩ {x | f x = a} := by
    rw [hΨfrontier, frontier, hCcompact.isClosed.closure_eq, ← hΨinterior, hΨball]
    ext x
    constructor
    · rintro ⟨hx, hnot⟩
      have hxl : x ∈ {y | a ≤ f y} := connectedComponentIn_subset _ _ hx
      refine ⟨hx, le_antisymm ?_ hxl⟩
      exact le_of_not_gt (fun h => hnot ⟨hx, h⟩)
    · rintro ⟨hx, heq⟩
      exact ⟨hx, fun hh => (lt_irrefl a) (heq ▸ hh.2)⟩
  refine ⟨r, hr, Ψ, hΨsource, hΨclosed, hΨinterior, hΨball, hΨfrontier, hΨlevel, ?_⟩
  rw [hΨball]
  exact ⟨mem_connectedComponentIn ha.le, ha⟩

end DifferentialGeometry.Topology.Morse
