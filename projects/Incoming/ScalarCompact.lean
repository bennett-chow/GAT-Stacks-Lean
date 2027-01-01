/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import RicciFlow.Analysis.Complex.CompactFormDomination
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The auxiliary metric and the single proper-time background

Here X is the compact resolution. The bound on the isomorphism open Ω
uses only smooth extension of the affine background at the chosen time.
-/

open Bundle Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped ContDiff Manifold

namespace MMPCheck

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)

/-- The restricted metric is Kähler. A single smooth two-form R on X
restricting to A + bχ on Ω suffices to obtain the required constant. -/
theorem scalar_compact_background (h : SmoothRiemannianMetric II X)
    (hh : CanonicalKahlerPotential.IsKahler h) (Ω : TopologicalSpace.Opens X)
    (A χ : DifferentialForm II Ω 2) (b : ℝ) (R : DifferentialForm II X 2)
    (he : A + b • χ = DifferentialForm.pullback (fun y : Ω => (y : X))
      contMDiff_subtype_val R) :
    CanonicalKahlerPotential.IsKahler (h.restrictOpen Ω) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Ω, ∀ w : TangentSpace II x,
      let v := ![w, canonicalRealTangentJ (M := Ω) x w]
      A x v + b * χ x v ≤ C * (h.restrictOpen Ω).inner x w w := by
  have hJ (x : Ω) (v : TangentSpace II x) :
      canonicalRealTangentJ (M := Ω) x v = canonicalRealTangentJ (M := X) (x : X) v := by
    have hmap := canonicalRealTangentJ_mfderiv
      ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)).mdifferentiableAt
        (by simp) (x := x)) v
    simp only [mfderiv_subtype_val_apply] at hmap
    exact hmap
  have hherm : ∀ (x : Ω) (v w : TangentSpace II x),
      (h.restrictOpen Ω).inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) =
        (h.restrictOpen Ω).inner x v w := by
    intro x v w
    change h.inner (x : X) (canonicalRealTangentJ (M := Ω) x v)
      (canonicalRealTangentJ (M := Ω) x w) = h.inner (x : X) v w
    rw [hJ, hJ]
    exact hh.1 (x : X) v w
  constructor
  · refine ⟨hherm, ?_⟩
    have hform : DifferentialForm.pullback (fun y : Ω => (y : X)) contMDiff_subtype_val
        (canonicalFundamentalForm h) = canonicalFundamentalForm (h.restrictOpen Ω) := by
      apply canonicalFundamentalForm_unique _ hherm
      intro x v w
      simp only [DifferentialForm.pullback_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        mfderiv_subtype_val_apply, hJ]
      exact canonicalFundamentalForm_apply h hh.1 (x : X) v w
    rw [← hform, ← DifferentialForm.exteriorDerivative_pullback, hh.2]
    apply ContMDiffSection.ext
    intro x
    ext v
    simp [DifferentialForm.pullback_apply]
  obtain ⟨C, hC, hb⟩ := CompactFormDomination.exists_uniform_twoForm_bound h R
  refine ⟨C, hC.le, ?_⟩
  intro x w v
  let u : TangentSpace II (x : X) := w
  have hx := hb (x : X) u (canonicalRealTangentJ (M := X) (x : X) u)
  rw [hh.1 (x : X) u u, mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg h (x : X) u)]
    at hx
  change (A + b • χ) x v ≤ C * h.inner (x : X) w w
  rw [he]
  simp only [DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, mfderiv_subtype_val_apply, v, hJ]
  have hle := (le_abs_self _).trans hx
  exact hle

end MMPCheck
