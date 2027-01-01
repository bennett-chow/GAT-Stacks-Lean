/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of smooth volumes to the common regular labels.
-/
import RegularOpenFull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

/-! # Full volume over a nonempty algebraic open

The scheme sections give local holomorphic functions whose nonvanishing
forces membership in the open. Density lets us choose one that is nonzero
somewhere on each small chart ball. Its zeros have zero smooth volume.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
open private principal_full from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] {d : ℕ} {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z]

private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩

/-- A nonempty Zariski open has full volume on the regular target.
Use the immersion in the compatible atlas directly. -/
theorem compatible_full (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading d)) [IsClosedImmersion i] (hi : i ≫ projectiveBase d = s)
    (lab : Z → OverPoint s) (ha : nativeDiscPointCompatible d i E (fun z => (lab z).val))
    (hd : Order.krullDim X = Module.finrank ℂ E) (W : X.Opens) (hW : Nonempty W)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Z) :
    ∀ᵐ z ∂riemannianVolumeMeasure 𝓘(ℝ, E) Z g,
      (lab z).val (IsLocalRing.closedPoint ℂ) ∈ W := by
  let r := fun z => (lab z).val
  let m := fun z => r z (IsLocalRing.closedPoint ℂ)
  let ε := fun z => nativeDiscPointEvaluation (r z)
  let : ∀ z, IsLocalHom (ε z) := fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
  have himm := ha.2.1
  have hsec := ha.1
  let D : TopologicalSpace.Opens Z := ⟨m ⁻¹' (W : Set X), W.isOpen.preimage hsec.1.1⟩
  have hdense : Dense (D : Set Z) := by
    let : LocallyOfFiniteType s := embedding_finite_type s ⟨d, i, inferInstance, hi⟩
    have ht := (rational_frame s (Module.finrank ℂ E) hd).1
    let c := chartAt E (M := Z)
    have hc (z : Z) : c z ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Z ∧ z ∈ (c z).source :=
      ⟨IsManifold.chart_mem_maximalAtlas z, mem_chart_source E z⟩
    let k := fun z => (himm z).choose
    have hk := fun z => (himm z).choose_spec.1
    have hp := (native_disc_marking_pointrank (grading d) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading d).2.1
      E m ε c k hc hk).1.mp (fun z => (himm z).choose_spec.2)
    apply native_disc_marking_pointdense s r (fun z => (lab z).property) _ hsec hp W hW
    unfold nativeDiscPointHeight at ht
    exact ht.le
  exact principal_full D hdense (retain_principal m ε hsec W) g

end MMPCheck.Projective
end
