/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod

/-! # Area of a one-sheeted regular height graph projected onto a transverse plane

The only derivative in the upper bound is in the longitudinal direction. This
applies to arbitrary measurable chart cores, including disconnected ones, with
no control of the transverse derivative or of the relative heights of components.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- For the projection of a graph onto its transverse coordinates and its
height, a uniform bound on the longitudinal derivative alone bounds image volume. -/
theorem measure_image_fiber_height_le
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ]
    (h h' : Z × ℝ → ℝ) {K : Set (Z × ℝ)} (hK : MeasurableSet K)
    (himage : MeasurableSet ((fun p => (p.1, h p)) '' K))
    {L : ℝ} (hder : ∀ p ∈ K, HasDerivWithinAt (fun t => h (p.1, t)) (h' p)
      (Prod.mk p.1 ⁻¹' K) p.2) (hb : ∀ p ∈ K, |h' p| ≤ L) :
    (μ.prod volume) ((fun p => (p.1, h p)) '' K) ≤ ENNReal.ofReal L * (μ.prod volume) K := by
  have hfiber (z : Z) : Prod.mk z ⁻¹' ((fun p => (p.1, h p)) '' K) =
      (fun t => h (z,t)) '' (Prod.mk z ⁻¹' K) := by
    ext t
    constructor
    · rintro ⟨⟨x,y⟩, hy, he⟩
      obtain rfl : x = z := congrArg Prod.fst he
      exact ⟨y, hy, congrArg Prod.snd he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨z,y⟩, hy, rfl⟩
  rw [Measure.prod_apply himage, Measure.prod_apply hK,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hK)]
  apply lintegral_mono
  intro z
  dsimp only
  rw [hfiber]
  let S := Prod.mk z ⁻¹' K
  have hs : MeasurableSet S := hK.preimage measurable_prodMk_left
  have hd (t : ℝ) (ht : t ∈ S) := (hder (z,t) ht).hasFDerivWithinAt
  have hle := addHaar_image_le_lintegral_abs_det_fderiv (f := fun t => h (z, t))
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (h' (z, t))) volume hs hd
  simp only [ContinuousLinearMap.det_toSpanSingleton] at hle
  refine hle.trans ?_
  calc
    _ ≤ ∫⁻ _t in S, ENNReal.ofReal L :=
      setLIntegral_mono' hs (fun t ht => ENNReal.ofReal_le_ofReal (hb (z,t) ht))
    _ = _ := by simp [S]

end BryantBlueprint.SphericalEnd
