/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import IntrinsicVolume
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforward
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointderiv

/-! # The original adapted measure on a parametrized open

The comparison domain may miss divisors. No full-measure, extension
or boundary condition is imposed on the parametrization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
universe u
/-- Use the pullback of h. The same local equations must hold for
every coordinate tuple on V, even those defined only on V. -/
def RatioRestriction (X : Scheme.{0}) [IsIntegral X] [Algebra ℂ X.functionField]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U V : Type u) [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V] : Prop :=
  letI : MeasurableSpace U := borel U
  letI : MeasurableSpace V := borel V
  letI : BorelSpace U := ⟨rfl⟩
  letI : BorelSpace V := ⟨rfl⟩
  ∀ (j : V → U), nativeDiscPointForward F j →
    ∀ {r : U → (Sℂ ⟶ X)}
      {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
        (KaehlerDifferential ℂ X.functionField)}
      {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
      {W : X → X.Opens} {d : X → X.functionField}
      {H : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) U} {R : U → ℝ},
    nativeDiscPointSections F (fun y => r y pt) (fun y => nativeDiscPointEvaluation (r y)) →
    0 < ℓ → (∀ i x, r x pt ∈ W i → 0 < H i (r x)) →
    IsKltRatio r Q E ℓ W d H C h R → Continuous R →
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, F) V, nativeDiscPointIsometry g h j ∧
      IsKltRatio (r ∘ j) Q E ℓ W d H C g (R ∘ j) ∧
      adaptedVolume g (R ∘ j) = (adaptedVolume h R).comap j

end MMPCheck
end
