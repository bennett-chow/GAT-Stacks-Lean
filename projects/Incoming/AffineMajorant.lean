/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the affine segment with a fixed form.
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import Mathlib.Tactic.Linarith

/-! # One background for the pole and all proper scalar potentials

Use A + B on the retained open. Relative to the segment between A and B
the potential becomes f(t) − (t/T)b, where ddᶜb corrects the endpoint.
The excess of A + B over the segment is (t/T)A + (1 − t/T)B.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace E S]

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, S; ℝ⟯

/-- Subtract the endpoint correction in proportion to the elapsed time. -/
def affineShift (T : ℝ) (b : Sc) (f : ℝ → Sc) (t : ℝ) : Sc :=
  f t - (t / T) • b

theorem affineShift_apply (T : ℝ) (b : Sc) (f : ℝ → Sc) (t : ℝ) (x : S) :
    affineShift T b f t x = f t x - t / T * b x := rfl

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ S]
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := S)

/-- The three semipositivity statements needed for the submean argument.
No bound for the pole or the primitive is needed for these form inequalities. -/
theorem affine_majorant {A χ B : DifferentialForm II S 2} {T : ℝ}
    (hA : ∀ x, SemiposAt A x) (hB : ∀ x, SemiposAt B x) (b : Sc)
    (hend : B = A + T • χ + manifoldDdc JJ b b.contMDiff) (ℓ : Sc)
    (hpole : ∀ x, SemiposAt (manifoldDdc JJ ℓ ℓ.contMDiff + (1 : ℝ) • B) x)
    (f : ℝ → Sc)
    (hf : ∀ t ∈ Ioo 0 T, ∀ x, SemiposAt (A + t • χ + manifoldDdc JJ (f t) (f t).contMDiff) x) :
    (∀ x, SemiposAt (A + B) x) ∧
    (∀ x, SemiposAt (A + B + manifoldDdc JJ ℓ ℓ.contMDiff) x) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, SemiposAt (A + B +
      manifoldDdc JJ (affineShift T b f t) (affineShift T b f t).contMDiff) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v
    rw [form_add_apply]
    exact add_nonneg (hA x v) (hB x v)
  · intro x v
    have hp := hpole x v
    rw [one_smul, form_add_apply] at hp
    rw [form_add_apply, form_add_apply]
    linarith only [hA x v, hp]
  intro t ht x v
  let a := t / T
  let u := affineShift T b f t
  have hT := ht.1.trans ht.2
  have ha : 0 ≤ a := div_nonneg ht.1.le hT.le
  have ha' : a ≤ 1 := (div_le_one hT).mpr ht.2.le
  have hu : u + a • b = f t := sub_add_cancel (f t) (a • b)
  have hadd : manifoldDdc JJ (u + a • b) (u + a • b).contMDiff =
      manifoldDdc JJ u u.contMDiff + manifoldDdc JJ (a • b) (a • b).contMDiff :=
    manifoldDdc_add JJ u.contMDiff (a • b).contMDiff (u + a • b).contMDiff
  have hscale : manifoldDdc JJ (a • b) (a • b).contMDiff = a • manifoldDdc JJ b b.contMDiff :=
    manifoldDdc_smul JJ a b.contMDiff (a • b).contMDiff
  have heq : manifoldDdc JJ (f t) (f t).contMDiff =
      manifoldDdc JJ u u.contMDiff + a • manifoldDdc JJ b b.contMDiff :=
    (congrArg (fun z : Sc => manifoldDdc JJ z z.contMDiff) hu.symm).trans
      (hadd.trans (congrArg (manifoldDdc JJ u u.contMDiff + ·) hscale))
  have hpos := hf t ht x v
  rw [heq, form_add_apply, form_add_apply, form_add_apply, form_smul_apply,
    form_smul_apply] at hpos
  have he : B x ![v, JJ x v] =
      (A + T • χ + manifoldDdc JJ b b.contMDiff) x ![v, JJ x v] := by rw [hend]
  rw [form_add_apply, form_add_apply, form_smul_apply] at he
  have htime : a * T = t := div_mul_cancel₀ _ hT.ne'
  have hχ := congrArg (fun z : ℝ => z * χ x ![v, JJ x v]) htime
  change 0 ≤ (A + B + manifoldDdc JJ u u.contMDiff) x ![v, JJ x v]
  rw [form_add_apply, form_add_apply]
  linarith only [hpos, mul_nonneg ha (hA x v), mul_nonneg (sub_nonneg.mpr ha') (hB x v),
    congrArg (a * ·) he, hχ]

end MMPCheck
end
