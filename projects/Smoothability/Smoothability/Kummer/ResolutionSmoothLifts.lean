/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.LocalSquareRoot
public import Smoothability.Kummer.ResolutionAntipodal

/-! # Smooth local lifts and reconstruction for the actual resolution -/

public section
noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- Each original resolution-chart inclusion is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_resolutionLeft :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (OpenGluing.left resolutionTransition) :=
  OpenGluing.isLocalDiffeomorph_left resolutionTransition
    contMDiff_resolutionTransition contMDiff_resolutionTransition

theorem isLocalDiffeomorph_resolutionRight :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (OpenGluing.right resolutionTransition) :=
  OpenGluing.isLocalDiffeomorph_right resolutionTransition
    contMDiff_resolutionTransition contMDiff_resolutionTransition

private theorem quadratic_squareRoot_left (f : ℂ → ℂ) (hf : ∀ s, f s ^ 2 = s)
    (z : ℂ × ℂ) : quadraticMap (f z.1, f z.1 * z.2) = resolutionMapLeft z := by
  apply Subtype.ext
  change ((f z.1) ^ 2, f z.1 * (f z.1 * z.2), (f z.1 * z.2) ^ 2) =
    (z.1, z.1 * z.2, z.1 * z.2 ^ 2)
  simp only [mul_pow, ← mul_assoc, ← pow_two, hf]

private theorem quadratic_squareRoot_right (f : ℂ → ℂ) (hf : ∀ s, f s ^ 2 = s)
    (z : ℂ × ℂ) : quadraticMap (f z.1 * z.2, f z.1) = resolutionMapRight z := by
  apply Subtype.ext
  change ((f z.1 * z.2) ^ 2, f z.1 * z.2 * f z.1, (f z.1) ^ 2) =
    (z.1 * z.2 ^ 2, z.1 * z.2, z.1)
  rw [mul_pow, hf]
  congr 2
  calc
    f z.1 * z.2 * f z.1 = (f z.1) ^ 2 * z.2 := by ring
    _ = z.1 * z.2 := by rw [hf]

/-- Off the exceptional curve, the actual resolution map has a holomorphic local
lift through the invariant quadratic map of the original vector space. -/
theorem exists_smooth_resolution_lift (x : Resolution) (hx : resolutionMap x ≠ coneVertex) :
    ∃ f : Resolution → ℂ × ℂ,
      ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, quadraticMap (f y) = resolutionMap y := by
  have hcover : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hcover with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hz : z.1 ≠ 0 := by
      simpa only [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff] using hx
    obtain ⟨f, hf, hsq⟩ := exists_holomorphic_squareRoot_at z.1 hz
    let hchart := isLocalDiffeomorph_resolutionLeft z
    let F : (ℂ × ℂ) → ℂ × ℂ := fun w => (f w.1, f w.1 * w.2)
    have hF : ContDiffAt ℂ ∞ F z :=
      (hf.comp z contDiffAt_fst).prodMk ((hf.comp z contDiffAt_fst).mul contDiffAt_snd)
    refine ⟨F ∘ hchart.localInverse, ?_, ?_⟩
    · have he := hchart.localInverse_left_inv hchart.localInverse_mem_target
      exact (he ▸ hF.contMDiffAt).comp _ hchart.contMDiffAt_localInverse
    · filter_upwards [hchart.localInverse_eventuallyEq_right] with y hy
      change quadraticMap (F (hchart.localInverse y)) = resolutionMap y
      rw [quadratic_squareRoot_left f hsq]
      exact (resolutionMap_left _).symm.trans (congrArg resolutionMap hy)
  · have hz : z.1 ≠ 0 := by
      simpa only [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff] using hx
    obtain ⟨f, hf, hsq⟩ := exists_holomorphic_squareRoot_at z.1 hz
    let hchart := isLocalDiffeomorph_resolutionRight z
    let F : (ℂ × ℂ) → ℂ × ℂ := fun w => (f w.1 * w.2, f w.1)
    have hF : ContDiffAt ℂ ∞ F z :=
      ((hf.comp z contDiffAt_fst).mul contDiffAt_snd).prodMk (hf.comp z contDiffAt_fst)
    refine ⟨F ∘ hchart.localInverse, ?_, ?_⟩
    · have he := hchart.localInverse_left_inv hchart.localInverse_mem_target
      exact (he ▸ hF.contMDiffAt).comp _ hchart.contMDiffAt_localInverse
    · filter_upwards [hchart.localInverse_eventuallyEq_right] with y hy
      change quadraticMap (F (hchart.localInverse y)) = resolutionMap y
      rw [quadratic_squareRoot_right f hsq]
      exact (resolutionMap_right _).symm.trans (congrArg resolutionMap hy)

theorem quadratic_rational_left (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
    resolutionMapLeft (z.1 ^ 2, z.2 / z.1) = quadraticMap z := by
  apply Subtype.ext
  change (z.1 ^ 2, z.1 ^ 2 * (z.2 / z.1), z.1 ^ 2 * (z.2 / z.1) ^ 2) =
    (z.1 ^ 2, z.1 * z.2, z.2 ^ 2)
  field_simp

theorem quadratic_rational_right (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    resolutionMapRight (z.2 ^ 2, z.1 / z.2) = quadraticMap z := by
  apply Subtype.ext
  change (z.2 ^ 2 * (z.1 / z.2) ^ 2, z.2 ^ 2 * (z.1 / z.2), z.2 ^ 2) =
    (z.1 ^ 2, z.1 * z.2, z.2 ^ 2)
  field_simp

/-- A smooth local vector lift of the quadratic blowdown reconstructs a smooth
map into the actual resolution, provided its value avoids the exceptional curve. -/
theorem contMDiffAt_of_quadratic_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Resolution} {g : M → ℂ × ℂ} {x : M}
    (hg : ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, quadraticMap (g y) = resolutionMap (f y))
    (hx : resolutionMap (f x) ≠ coneVertex) :
    ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) ∞ f x := by
  have hq : quadraticMap (g x) ≠ coneVertex := he.self_of_nhds ▸ hx
  rcases cone_nonzero_coordinate (quadraticMap (g x)) hq with ha | hb
  · have ha' : (g x).1 ≠ 0 := by
      intro hz
      apply ha
      change (g x).1 ^ 2 = 0
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    have hne : ∀ᶠ y in 𝓝 x, (g y).1 ≠ 0 :=
      hg.continuousAt.fst (isOpen_ne.mem_nhds ha')
    have hr : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ => (z.1 ^ 2, z.2 / z.1)) (g x) :=
      (contDiffAt_fst.pow 2).prodMk (contDiffAt_snd.div contDiffAt_fst ha')
    have hs := isLocalDiffeomorph_resolutionLeft.contMDiff.contMDiffAt.comp x
      (hr.contMDiffAt.comp x hg)
    apply hs.congr_of_eventuallyEq
    filter_upwards [he, hne] with y hy hya
    symm
    apply resolutionMap_injective_away_vertex
      (x := OpenGluing.left resolutionTransition ((g y).1 ^ 2, (g y).2 / (g y).1))
    · rw [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff]
      exact pow_ne_zero 2 hya
    · exact ((resolutionMap_left _).trans (quadratic_rational_left (g y) hya)).trans hy
  · have hb' : (g x).2 ≠ 0 := by
      intro hz
      apply hb
      change (g x).2 ^ 2 = 0
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    have hne : ∀ᶠ y in 𝓝 x, (g y).2 ≠ 0 :=
      hg.continuousAt.snd (isOpen_ne.mem_nhds hb')
    have hr : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ => (z.2 ^ 2, z.1 / z.2)) (g x) :=
      (contDiffAt_snd.pow 2).prodMk (contDiffAt_fst.div contDiffAt_snd hb')
    have hs := isLocalDiffeomorph_resolutionRight.contMDiff.contMDiffAt.comp x
      (hr.contMDiffAt.comp x hg)
    apply hs.congr_of_eventuallyEq
    filter_upwards [he, hne] with y hy hyb
    symm
    apply resolutionMap_injective_away_vertex
      (x := OpenGluing.right resolutionTransition ((g y).2 ^ 2, (g y).1 / (g y).2))
    · rw [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff]
      exact pow_ne_zero 2 hyb
    · exact ((resolutionMap_right _).trans (quadratic_rational_right (g y) hyb)).trans hy

end Smoothability.Kummer
