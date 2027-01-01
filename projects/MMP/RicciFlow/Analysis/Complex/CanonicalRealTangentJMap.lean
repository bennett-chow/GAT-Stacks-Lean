/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao
-/
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Canonical real tangent J under holomorphic maps

Complex differentiability produces real differentiability, and the actual native
real derivative intertwines the two constructed canonical tangent endomorphisms.
-/

set_option autoImplicit false
open Manifold
open scoped Manifold ContDiff
universe uE uF uM uN
namespace CanonicalComplexTangentPreparation

/-- Naturality for the actual constructed canonical J, including real differentiability.
The source and target models are independent; no invertibility or supplied J is assumed. -/
def CanonicalRealTangentJMapNaturalityContract
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ, F) ∞ N] : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsManifold 𝓘(ℝ, E) ∞ M :=
    ComplexManifold.realIsManifold (E := E) (M := M)
  letI : IsManifold 𝓘(ℝ, F) ∞ N :=
    ComplexManifold.realIsManifold (E := F) (M := N)
  ∀ (f : M → N) (x : M),
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)
            (ComplexManifold.canonicalRealTangentJ (E := E) (M := M) x v) =
          ComplexManifold.canonicalRealTangentJ (E := F) (M := N) (f x)
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) v)

end CanonicalComplexTangentPreparation

namespace ComplexManifold
noncomputable section
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
@[instance_reducible]
private def mapRealNormedSpace : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
attribute [local instance] mapRealNormedSpace

private theorem mapRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := realIsManifold
attribute [local instance] mapRealManifold

private theorem canonicalJ_in_preferred_coordinates (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ComplexManifold.canonicalRealTangentJ (E := E) (M := M) x v =
      (show TangentSpace 𝓘(ℝ, E) x from Complex.I • (show E from v)) := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hx := mem_chart_source E x
  have h := ComplexManifold.chartDerivative_canonicalRealTangentJ hc hx v
  have hd : (ComplexManifold.chartDerivative (chartAt E x) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    ext w
    have hw := congrArg (fun A => A w) (mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := x))
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) w = w at hw
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) w = w
    exact hw
  change (ComplexManifold.chartDerivative (chartAt E x) x : E →L[ℝ] E)
      (ComplexManifold.canonicalRealTangentJ (E := E) (M := M) x v) =
    Complex.I • (ComplexManifold.chartDerivative (chartAt E x) x : E →L[ℝ] E) v at h
  rw [hd] at h
  exact h

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ N] in
/-- Complex differentiability gives real differentiability on the original charts and topology. -/
theorem mdifferentiableAt_real_of_complex {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := by
  rw [mdifferentiableAt_iff] at hf ⊢
  refine ⟨hf.1, ?_⟩
  simpa only [mfld_simps] using hf.2.restrictScalars ℝ
omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ N] in
private theorem mfderiv_real_commutes_complex_I {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
        (show TangentSpace 𝓘(ℝ, E) x from Complex.I • (show E from v)) =
      (show TangentSpace 𝓘(ℝ, F) (f x) from
        Complex.I • (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v)) := by
  have hr := mdifferentiableAt_real_of_complex hf
  let H : E → F := fun y => chartAt F (f x) (f ((chartAt E x).symm y))
  have hc : DifferentiableAt ℂ H (chartAt E x x) := by
    simpa only [H, mfld_simps, differentiableWithinAt_univ, Function.comp_def] using
      hf.differentiableWithinAt_writtenInExtChartAt
  have hv : fderiv ℝ H (chartAt E x x) (Complex.I • (show E from v)) =
      Complex.I • fderiv ℝ H (chartAt E x x) (show E from v) := by
    rw [hc.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ H (chartAt E x x)).map_smul Complex.I (show E from v)
  simp only [mfderiv, hr, ↓reduceIte, mfld_simps, fderivWithin_univ]
  change fderiv ℝ H (chartAt E x x) (Complex.I • (show E from v)) =
    Complex.I • fderiv ℝ H (chartAt E x x) (show E from v)
  exact hv

/-- The real native derivative of a holomorphic map intertwines the two constructed
canonical J sections. -/
theorem canonicalRealTangentJ_mfderiv {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
        (ComplexManifold.canonicalRealTangentJ (E := E) (M := M) x v) =
      ComplexManifold.canonicalRealTangentJ (E := F) (M := N) (f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) := by
  rw [canonicalJ_in_preferred_coordinates, canonicalJ_in_preferred_coordinates]
  exact mfderiv_real_commutes_complex_I hf v

/-- The entire original four-universe map family, including actual real differentiability. -/
theorem canonicalRealTangentJMap_contract :
    CanonicalComplexTangentPreparation.CanonicalRealTangentJMapNaturalityContract E F M N := by
  intro f x hf
  exact ⟨mdifferentiableAt_real_of_complex hf, fun v => canonicalRealTangentJ_mfderiv hf v⟩

end
end ComplexManifold
