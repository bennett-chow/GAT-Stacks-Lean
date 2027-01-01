/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted convex perturbation of the outgoing determinant comparison.
-/
import OutgoingVolume

/-! # The spatial comparison with the affine pole

In the spatial contact test use the perturbation sℓ − F_s. Adding
its complex Hessian to the solution form leaves precisely the
semipositive background with potential sℓ. The factor lost in the
determinant is therefore (1 − δ)ⁿ at every proper time.
-/

open Filter Set Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology
open private background_estimate excess_eq from OutgoingVolume

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

set_option maxHeartbeats 1000000 in
-- The Hessian identity is evaluated in two tangent slots of the same real manifold.
/-- At a spatial maximum, the affine comparison function supplies the
entire loss of positivity. No lower bound on a time slab occurs. -/
theorem convex_contact (β Θ ρplus ρminus ω₁ : DifferentialForm II N 2)
    (U P ℓ F : N → ℝ) (x : N) {s A B c δ C v R R₀ : ℝ} (hs : 0 < s)
    (hB : 0 ≤ B) (hsc : 2 * s * A ≤ B * c) (hδ : 0 < δ) (hd : δ < 1)
    (hU : ContMDiff II 𝓘(ℝ) ∞ U) (hP : ContMDiff II 𝓘(ℝ) ∞ P)
    (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ) (hF : ContMDiff II 𝓘(ℝ) ∞ F)
    (hΘ : Θ = β + manifoldDdc JJ U hU) (hρ : manifoldDdc JJ P hP = ρplus - ρminus)
    (hω₁ : ω₁ = β - (2 * s) • ρplus + manifoldDdc JJ F hF)
    (hΘpos : IsReal11 Θ ∧ PosAt Θ x) (hω₁pos : IsReal11 ω₁ ∧ PosAt ω₁ x)
    (hb : SemiposAt β x) (hi : SemiposAt (Θ - c • β) x)
    (hr : SemiposAt (ρminus + A • β) x)
    (hlog : SemiposAt (β - (2 * s) • ρplus + s • manifoldDdc JJ ℓ hl) x)
    (hR : 0 ≤ R ∧ R ≤ R₀)
    (hvol : Real.exp (v / 2 - P x) = volumeRatio ω₁ Θ x * R)
    (hm : ∀ z, (1 - δ) * F z + δ * s * ℓ z - U z - s * (2 * P z + C) ≤
      (1 - δ) * F x + δ * s * ℓ x - U x - s * (2 * P x + C)) :
    (1 - δ) ^ Module.finrank ℂ E * Real.exp (v / 2 - P x) ≤
      (1 + B) ^ Module.finrank ℂ E * R₀ := by
  let u := fun y => F y - U y - (2 * P y + C) * s
  have hu : ContMDiff II 𝓘(ℝ) ∞ u := by
    dsimp only [u]
    rw [excess_eq]
    exact contMDiff_affine₃ hF hU hP _ _ _ _
  let w := fun y => s * ℓ y + (-1) * F y + 0 * F y + 0
  have hw : ContMDiff II 𝓘(ℝ) ∞ w := contMDiff_affine₃ hl hF hF s (-1) 0 0
  have hpole : SemiposAt (manifoldDdc JJ w hw + (1 : ℝ) • ω₁) x := by
    intro a
    have h := hlog a
    rw [form_add_apply, form_smul_apply] at h
    rw [form_add_apply, form_smul_apply, hω₁, form_add_apply,
      manifoldDdc_affine₃_apply hl hF hF s (-1) 0 0 hw]
    linarith only [h]
  have hmax (z : N) : u z + δ * w z ≤ u x + δ * w x := by
    dsimp only [u, w]
    linarith only [hm z]
  have hback := background_estimate β Θ ρplus ρminus ω₁ F U P C hB hs hsc hF hU hP
    hΘ hρ hω₁ hb hi hr hu
  simpa only [mul_one] using outgoing_spatial_contact ω₁ Θ x hu hw hω₁pos.1 hΘpos.1
    hω₁pos.2 hΘpos.2 (add_pos_of_pos_of_nonneg one_pos hB) hδ
    (by simpa only [mul_one] using sub_pos.mpr hd : 0 < 1 - δ * 1)
    hback hpole hmax hR.1 hR.2 hvol

end MMPCheck.Projective
