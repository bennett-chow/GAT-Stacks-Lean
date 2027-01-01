/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed reference forms.
-/
import IncomingEndpointClasses
import AmbientAtlasPullback

/-! # Uniqueness of the form of the original ambient potentials

A germ at each center determines the value on every ordered pair of
real tangent vectors. This comparison applies to the initial form and
to the terminal form pulled back to the regular source.
-/

noncomputable section

open Bundle Filter Manifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V]
    {H P : V → V → ℝ} {A B : Form E V 2}

/-- The coefficient test determines the entire alternating two-form. -/
theorem ambient_model_unique (hA : nativeDiscPointModel H A)
    (hB : nativeDiscPointModel H B) : A = B := by
  apply ContMDiffSection.ext
  intro y
  ext t
  have ht : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
  simpa only [ht] using ((hA.2 y).2 (t 0) (t 1)).trans ((hB.2 y).2 (t 0) (t 1)).symm

/-- Identify a returned model with a supplied form using only equality of
the potential germs on the regular source. -/
theorem ambient_model_germ_eq (hA : nativeDiscPointModel H A)
    (he : ∀ y, H y =ᶠ[𝓝 y] P y) (hB : nativeDiscPointModel P B) : A = B :=
  ambient_model_unique (ambient_model_germ hA he) hB

/-- The same form realizes the original germs, and is their unique model. -/
theorem ambient_model_germ_unique (hA : nativeDiscPointModel H A)
    (he : ∀ y, H y =ᶠ[𝓝 y] P y) : ∃! B : Form E V 2, nativeDiscPointModel P B :=
  ⟨A, ambient_model_germ hA he, fun _ hB => (ambient_model_germ_eq hA he hB).symm⟩

end MMPCheck.Projective
end
