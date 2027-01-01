/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Kahler.AnticanonicalBundle
import RicciFlow.Geometry.Kahler.ComplexBundleReal
import RicciFlow.Geometry.Kahler.AtlasCovariantDerivative

/-! # A real connection operator on the actual anticanonical bundle. -/

noncomputable section
open scoped Manifold ContDiff
open Bundle

namespace RicciFlow.Geometry.Kahler

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The actual anticanonical atlas is also a real vector bundle atlas. -/
instance anticanonicalBundle_realVectorBundle :
    VectorBundle ℝ (AnticanonicalModel E) (AnticanonicalBundle E M) :=
  complexVectorBundle_real (F := AnticanonicalModel E) (V := AnticanonicalBundle E M)

/-- The complex smooth anticanonical atlas is smooth over the underlying real base. -/
instance anticanonicalBundle_realSmooth :
    ContMDiffVectorBundle ∞ (AnticanonicalModel E) (AnticanonicalBundle E M) 𝓘(ℝ, E) :=
  complexSmoothVectorBundle_real (F := AnticanonicalModel E) (V := AnticanonicalBundle E M)

instance anticanonicalBundle_realContinuousSMul :
    ∀ x : M, ContinuousSMul ℝ (AnticanonicalBundle E M x) := fun x => by
  constructor
  have hc : Continuous (fun p : ℝ × AnticanonicalBundle E M x => (p.1 : ℂ) • p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  convert hc using 1


/-- A globally defined connection on the actual anticanonical bundle, obtained by adding
scalar coefficient `a` to the derivative in the atlas selected at each evaluation point.
Chart compatibility and smoothness are separate properties. -/
def anticanonicalGlobalConnection
    (a : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) :
    CovariantDerivative 𝓘(ℝ, E) (AnticanonicalModel E) (AnticanonicalBundle E M) :=
  (atlasCovariantDerivative (I := 𝓘(ℝ, E))
    (F := AnticanonicalModel E) (V := AnticanonicalBundle E M)).addOneForm
      (fun x => by
        let _ : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
          inferInstanceAs (NormedAddCommGroup E)
        let _ : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
          inferInstanceAs (NormedSpace ℝ E)
        let _ : NormedAddCommGroup (AnticanonicalBundle E M x) :=
          inferInstanceAs (NormedAddCommGroup (AnticanonicalModel E))
        let _ : NormedSpace ℂ (AnticanonicalBundle E M x) :=
          inferInstanceAs (NormedSpace ℂ (AnticanonicalModel E))
        exact ((ContinuousLinearMap.lsmul ℝ ℂ).comp (a x)).flip)

end RicciFlow.Geometry.Kahler
