/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted specialization of Peng Lu's retained-open statement.
-/
import ConnectedSource
import OriginalConnected
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

/-! # Every nonempty target open on a curve

The inverse image of an algebraic open under the isomorphism is
connected in the ordinary topology. The restricted terminal metric
therefore has the marked limit with the original heat gaps.
-/

noncomputable section
open Set CategoryTheory AlgebraicGeometry Manifold MeasureTheory
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold

/-- The original retained conclusion with connectedness supplied. -/
def CurveRetained {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    {X : Scheme.{0}} (m : Y → X) {N : Type*} [TopologicalSpace N] (q : Y → N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  ∀ O : X.Opens, Nonempty O → ∃ Ω : TopologicalSpace.Opens Y,
    (∀ y, y ∈ Ω ↔ m y ∈ O) ∧
    ∃ _ : ConnectedSpace Ω,
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace Ω := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
    let i := (Subtype.val : Ω → Y)
    DenseRange i ∧
    (∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) Y,
      letI : MeasurableSpace Y := borel Y
      letI : BorelSpace Y := ⟨rfl⟩
      letI : MeasurableSpace Ω := borel Ω
      letI : BorelSpace Ω := ⟨rfl⟩
      (∀ x y : Ω, riemannianEDistOf (g.restrictOpen Ω) x y = riemannianEDistOf g (i x) (i y)) ∧
      MeasurePreserving i
        (riemannianVolumeMeasure 𝓘(ℝ, F) Ω (g.restrictOpen Ω))
        (riemannianVolumeMeasure 𝓘(ℝ, F) Y g)) ∧
    let : PseudoMetricSpace Ω := (h.restrictOpen Ω).toPseudoMetricSpace
    nativeDiscMarkedLimit (fun y : Ω => (y : UniformSpace.Completion Ω)) (q ∘ i) T G

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Apply the retained conclusion to the full inverse image of every
nonempty Zariski open of the target. -/
theorem curve_retained {X X' : Scheme.{0}} [IsIntegral X] (π : X ⟶ X') [IsIso π]
    (s' : X' ⟶ Sℂ) (hj : HasProjectiveEmbedding (π ≫ s')) :
    let Y := OverPoint (π ≫ s')
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let m := fun y : Y => π (underlyingPoint (π ≫ s') y)
    let q := complexPointMap (π ≫ s') s' π rfl
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [CompactSpace Y]
      {h : SmoothRiemannianMetric 𝓘(ℝ, F) Y} {T : ℝ} {G : ℝ → OverPoint s' → OverPoint s' → ℝ},
      nativeDiscPointRetained m q h T G → CurveRetained m q h T G := by
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro Y m q F _ _ _ _ _ _ _ h T G H O hO
  obtain ⟨Ω, he, hr⟩ := H O
  have := embedding_finite_type (π ≫ s') hj
  have : Nonempty (π ⁻¹ᵁ O) := by
    obtain ⟨x, hx⟩ := π.surjective (Classical.choice hO).val
    exact ⟨x, show π x ∈ O by rw [hx]; exact (Classical.choice hO).property⟩
  let W := ↥(underlyingPoint (π ≫ s') ⁻¹' ((π ⁻¹ᵁ O) : Set X))
  have : ConnectedSpace W := ordinary_connected_open (π ≫ s') (π ⁻¹ᵁ O)
  let a : W → Ω := fun x => ⟨x.val, (he _).2 x.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hs : Function.Surjective a := fun y => ⟨⟨y.val, (he _).1 y.property⟩, rfl⟩
  have hΩ : ConnectedSpace Ω := hs.connectedSpace ha
  exact ⟨Ω, he, hΩ, hr⟩

end MMPCheck.Projective
end
