/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convex.HingeRepresentation
import Mathlib.Analysis.Convex.Continuous

/-!
# Rational supporting envelopes recover finite convex functions

Actual touching affine minorants, a support at zero, and directed finite maxima.
The supremum equals the producer on the whole real line by density and convexity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology

namespace Real

/-- Touching affine supports at rational points recover the entire finite convex function. -/
theorem iSup_rational_supports_eq {f a b : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z) (x : ℝ) :
    (⨆ r : ℚ, a r * x + b r) = f x := by
  let g : ℝ → ℝ := fun y => ⨆ r : ℚ, a r * y + b r
  have hbound (y : ℝ) : BddAbove (range (fun r : ℚ => a r * y + b r)) :=
    ⟨f y,by rintro _ ⟨r,rfl⟩; exact hle r y⟩
  have hgc : ConvexOn ℝ univ g := by
    refine ⟨convex_univ,?_⟩
    intro u _ v _ c d hc hd hcd
    apply ciSup_le
    intro r
    have hu := le_ciSup (hbound u) r
    have hv := le_ciSup (hbound v) r
    have hh := add_le_add (mul_le_mul_of_nonneg_left hu hc)
      (mul_le_mul_of_nonneg_left hv hd)
    change a r * (c * u + d * v) + b r ≤ c * g u + d * g v
    have he : a r * (c * u + d * v) + b r = c * (a r * u + b r) + d * (a r * v + b r) := by
      calc
        _ = a r * (c * u + d * v) + (c + d) * b r := by rw [hcd]; ring
        _ = _ := by ring
    rw [he]
    exact hh
  have hgc' : Continuous g := continuousOn_univ.mp (by
    simpa only [interior_univ] using hgc.continuousOn_interior)
  have hfc : Continuous f := continuousOn_univ.mp (by
    simpa only [interior_univ] using hf.continuousOn_interior)
  have heq : g = f := Rat.denseRange_cast.equalizer hgc' hfc (by
    funext r
    apply le_antisymm (ciSup_le (fun q : ℚ => hle q r))
    rw [← htouch r]
    exact le_ciSup (hbound r) r)
  exact congrFun heq x

/-- The finite envelope always contains the support at zero, to give nonnegative residuals. -/
def finiteRationalSupportEnvelope (a b : ℝ → ℝ) (s : Finset ℚ) (x : ℝ) : ℝ :=
  (insert 0 (s.image (fun r : ℚ => (r : ℝ)))).sup'
    (Finset.insert_nonempty _ _) (fun z => a z * x + b z)

/-- Every finite support envelope stays below its convex producer. -/
theorem finiteRationalSupportEnvelope_le {f a b : ℝ → ℝ}
    (hle : ∀ z x, a z * x + b z ≤ f x) (s : Finset ℚ) (x : ℝ) :
    finiteRationalSupportEnvelope a b s x ≤ f x :=
  Finset.sup'_le _ _ (fun z _ => hle z x)

/-- The support at zero lies below every finite envelope. -/
theorem zero_support_le_finiteRationalSupportEnvelope (a b : ℝ → ℝ) (s : Finset ℚ) (x : ℝ) :
    a 0 * x + b 0 ≤ finiteRationalSupportEnvelope a b s x := by
  classical
  exact Finset.le_sup' (fun z => a z * x + b z) (Finset.mem_insert_self _ _)

/-- Adding support points increases the actual finite envelope. -/
theorem finiteRationalSupportEnvelope_mono (a b : ℝ → ℝ) {s t : Finset ℚ}
    (hst : s ⊆ t) (x : ℝ) :
    finiteRationalSupportEnvelope a b s x ≤ finiteRationalSupportEnvelope a b t x := by
  classical
  apply Finset.sup'_le _ _
  intro z hz
  exact Finset.le_sup' (fun z => a z * x + b z)
    (Finset.insert_subset_insert 0 (Finset.image_subset_image hst) hz)

/-- The directed finite rational envelopes recover the finite convex function exactly. -/
theorem iSup_finiteRationalSupportEnvelope {f a b : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z) (x : ℝ) :
    (⨆ s : Finset ℚ, finiteRationalSupportEnvelope a b s x) = f x := by
  classical
  have hb : BddAbove (range (fun s : Finset ℚ => finiteRationalSupportEnvelope a b s x)) :=
    ⟨f x,by rintro _ ⟨s,rfl⟩; exact finiteRationalSupportEnvelope_le hle s x⟩
  apply le_antisymm (ciSup_le (fun s => finiteRationalSupportEnvelope_le hle s x))
  rw [← iSup_rational_supports_eq hf hle htouch x]
  apply ciSup_le
  intro r
  apply (show a r * x + b r ≤ finiteRationalSupportEnvelope a b {r} x from ?_).trans
    (le_ciSup hb {r})
  apply Finset.le_sup' (fun z => a z * x + b z)
  simp

end Real
