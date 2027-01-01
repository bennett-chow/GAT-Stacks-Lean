/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming and outgoing chart identities.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicLevi

/-! # Real plane Hessians in any holomorphic parametrization

The function F only represents the potential in a neighborhood of the
point. In particular a centered holomorphic chart followed by a smooth
cutoff on the model space gives an admissible germ.
-/

open Bundle Manifold ComplexManifold Filter
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The normalization in the prescribed spatial metric identity. The
differential acts on the tangent vector before J acts on the manifold. -/
theorem scalar_diagonal {g : SmoothRiemannianMetric II M}
    {A : DifferentialForm II M 2} {f : Sc} {ψ : E → M} {F : E → ℝ} {x : E}
    (hg : CanonicalKahler.Hermitian g)
    (he : canonicalFundamentalForm g = A + manifoldDdc J f f.contMDiff)
    (hψ : ContMDiffAt IC IC ∞ ψ x) (hF : F =ᶠ[𝓝 x] (⇑f ∘ ψ)) (v : E) :
    let u := mfderiv II II ψ x v
    g.inner (ψ x) u u = A (ψ x) ![u, J (ψ x) u] +
      (fderiv ℝ (fderiv ℝ F) x v v +
        fderiv ℝ (fderiv ℝ F) x (Complex.I • v) (Complex.I • v)) / 2 := by
  intro u
  have hd : (fderiv ℝ (fderiv ℝ F) x v v +
      fderiv ℝ (fderiv ℝ F) x (Complex.I • v) (Complex.I • v)) / 2 =
      manifoldDdc J f f.contMDiff (ψ x) ![u, J (ψ x) u] :=
    (native_disc_intrinsic_levi f ψ x F hψ hF).2 v
  rw [hd]
  change _ = (A + manifoldDdc J f f.contMDiff) (ψ x) ![u, J (ψ x) u]
  rw [← he, canonicalFundamentalForm_apply g hg, hg]

/-- The identical calculation with the fixed initial background
subtracted. This is the positive-time identity in scalar_chart_of_current. -/
theorem scalar_actual_coefficient {g : SmoothRiemannianMetric II M}
    {A χ : DifferentialForm II M 2} {f : Sc} {ψ : E → M} {F : E → ℝ} {x : E}
    (hg : CanonicalKahler.Hermitian g) {t : ℝ}
    (he : canonicalFundamentalForm g = A + t • χ + manifoldDdc J f f.contMDiff)
    (hψ : ContMDiffAt IC IC ∞ ψ x) (hF : F =ᶠ[𝓝 x] (⇑f ∘ ψ)) (v : E) :
    let u := mfderiv II II ψ x v
    let p := ![u, J (ψ x) u]
    2 * (g.inner (ψ x) u u - A (ψ x) p) =
      fderiv ℝ (fderiv ℝ F) x v v +
        fderiv ℝ (fderiv ℝ F) x (Complex.I • v) (Complex.I • v) +
        t * (2 * χ (ψ x) p) := by
  intro u p
  have hd : g.inner (ψ x) u u = A (ψ x) p + t * χ (ψ x) p +
      (fderiv ℝ (fderiv ℝ F) x v v +
       fderiv ℝ (fderiv ℝ F) x (Complex.I • v) (Complex.I • v)) / 2 :=
    scalar_diagonal hg he hψ hF v
  rw [hd]
  ring

end MMPCheck
end
