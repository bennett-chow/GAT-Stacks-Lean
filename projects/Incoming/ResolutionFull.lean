/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of smooth volume to a resolution open.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

/-! # Smooth volume of a resolution open

On a preconnected manifold the nonempty inverse image of a scheme
open is dense once regular sections pull back to holomorphic functions.
Near every point its complement then lies in the zero set of a local
holomorphic function that does not vanish identically. This works for
the same open for every smooth background metric.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
open private principal_dense from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
open private principal_full from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M : Scheme.{0}} {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] [PreconnectedSpace Y]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- For an open downstairs use its scheme inverse image as V. Only
nonemptiness of the actual manifold open is required for density. -/
theorem resolution_full (r : Y → (Sℂ ⟶ M))
    (hs : nativeDiscPointSections E (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (V : M.Opens) (Ω : TopologicalSpace.Opens Y)
    (hΩ : ∀ y, y ∈ Ω ↔ r y (IsLocalRing.closedPoint ℂ) ∈ V) (hn : Nonempty Ω) :
    SigmaCompactSpace Ω ∧ Dense (Ω : Set Y) ∧
      ∀ h : SmoothRiemannianMetric II Y, riemannianVolumeMeasure II Y h (Ω : Set Y)ᶜ = 0 := by
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  let : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  have hp : nativeDiscPrincipalRange E (Ω : Set Y) := by
    rw [show (Ω : Set Y) = m ⁻¹' (V : Set M) from Set.ext hΩ]
    exact retain_principal m ε hs V
  have hne : (Ω : Set Y).Nonempty := by
    obtain ⟨y⟩ := hn
    exact ⟨y.val, y.property⟩
  have hd := principal_dense hne hp
  exact ⟨isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen II Ω.isOpen),
    hd, fun h => principal_full Ω hd hp h⟩

end MMPCheck.Projective
end
