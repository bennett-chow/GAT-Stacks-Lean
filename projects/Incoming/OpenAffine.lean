/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar equation on the common open.
-/
import ProjectiveLabelTransport

/-! # The two affine reference forms and the spatial complex Hessian

Use the same point map in the metric comparison and in both pullbacks.
Only a holomorphic map and the two-slot metric identity are needed here.
-/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Pull back a proper metric at time t without changing the time or
the affine coefficients. -/
theorem open_affine (k : S → V) (hk : ContMDiff IC IC ∞ k)
    {g : SmoothRiemannianMetric II S} {h : SmoothRiemannianMetric II V}
    (hiso : nativeDiscPointIsometry g h k)
    {A χ : DifferentialForm II V 2} {φ : C^∞⟮II, V; ℝ⟯} {t : ℝ}
    (herm : CanonicalKahler.Hermitian h)
    (he : canonicalFundamentalForm h = A + t • χ + manifoldDdc J φ φ.contMDiff) :
    let ck := SchwarzPotential.contMDiff_real_of_complex hk
    let f : C^∞⟮II, S; ℝ⟯ := ⟨φ ∘ k, φ.contMDiff.comp ck⟩
    CanonicalKahler.Hermitian g ∧ canonicalFundamentalForm g =
      pullback k ck A + t • pullback k ck χ + manifoldDdc J f f.contMDiff := by
  intro ck f
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hk.mdifferentiable (by simp) x)
  have hherm : CanonicalKahler.Hermitian g := by
    intro x v w
    rw [hiso, hiso x v w, hJ, hJ, herm]
  have hform : canonicalFundamentalForm g = SchwarzPotential.pullbackForm h k hk := by
    apply ContMDiffSection.ext
    intro x
    ext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, SchwarzPotential.pullbackForm_apply, canonicalFundamentalForm_apply g hherm,
      canonicalFundamentalForm_apply h herm, hiso, hJ]
  refine ⟨hherm, ?_⟩
  rw [hform, SchwarzPotential.pullbackForm, he, pullback_add, pullback_add,
    pullback_smul, pullback_manifoldDdc J J _ (fun x w => hJ x w)]
  rfl

end MMPCheck
end
