/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's argument in NativeDiscMarkingPointpath.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpath

/-! # Transport the affine form equation at one positive time

Holomorphicity identifies the two complex structures under the differential
of the forward map. The pullback thus preserves the Hermitian identity and
commutes with the complex Hessian of the prescribed potential.
-/

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)

/-- The affine equation pulls back at each time for which it holds. No
velocity or initial limit is required. -/
theorem transport_kahler (j : M → V) (hj : nativeDiscPointForward E j)
    {h : ℝ → SmoothRiemannianMetric II V} {g : ℝ → SmoothRiemannianMetric II M}
    (ht : nativeDiscPointTransport j h g) (t : ℝ)
    (A χ : DifferentialForm II V 2) (φ : C^∞⟮II, V; ℝ⟯)
    (hg : CanonicalKahler.Hermitian (h t))
    (he : canonicalFundamentalForm (h t) = A + t • χ + manifoldDdc J φ φ.contMDiff) :
    let hR := SchwarzPotential.contMDiff_real_of_complex hj.1
    let f : C^∞⟮II, M; ℝ⟯ := ⟨φ ∘ j, φ.contMDiff.comp hR⟩
    CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        pullback j hR A + t • pullback j hR χ + manifoldDdc J f f.contMDiff := by
  intro hR f
  have hi := ht t
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hj.1.mdifferentiable (by simp) x)
  have hherm : CanonicalKahler.Hermitian (g t) := by
    intro x u v
    rw [hi, hi, hJ, hJ, hg]
  have hform : canonicalFundamentalForm (g t) = SchwarzPotential.pullbackForm (h t) j hj.1 := by
    apply ContMDiffSection.ext
    intro x
    ext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, SchwarzPotential.pullbackForm_apply, canonicalFundamentalForm_apply (g t) hherm,
      canonicalFundamentalForm_apply (h t) hg, hi, hJ]
  refine ⟨hherm, ?_⟩
  rw [hform, SchwarzPotential.pullbackForm, he, pullback_add, pullback_add, pullback_smul,
    pullback_manifoldDdc J J hR
      (fun x w => canonicalRealTangentJ_mfderiv (hj.1.mdifferentiable (by simp) x) w)]
  rfl

end MMPCheck
