/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

/-! # Zero action on the full compact carrier -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens X) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens X) : BorelSpace Ω := ⟨rfl⟩


/-- On a compact ambient space with no missing locus, the
constant logarithm gives identically zero physical action. -/
def nativeDiscCurveContract (Ω : TopologicalSpace.Opens X) : Prop :=
  (∀ p, p ∈ Ω) →
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    let F : C^∞⟮II, Ω; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := Ω) D) (a T : ℝ),
      exceptionalSlabBounds S a T F ∧
        (∫ u, ∫ x, normGradSqFun (S.family.metric (a + u)) F x
          ∂riemannianVolumeMeasure II Ω (S.family.metric (a + u)) ∂timeMeasure T) = 0

/-- The regular subtype itself is compact. Its constant exhaustion
works for every time dependent metric without a volume hypothesis. -/
theorem native_disc_curve (Ω : TopologicalSpace.Opens X) :
    nativeDiscCurveContract (E := E) Ω := by
  intro hall F D S a T
  have hc : CompactSpace Ω := isCompact_iff_compactSpace.mp (show IsCompact (Ω : Set X) by
    rw [show (Ω : Set X) = univ from Set.eq_univ_of_forall hall]
    exact isCompact_univ)
  have hz (t : ℝ) : normGradSqFun (S.family.metric t) F = fun _ => 0 := by
    funext x
    rw [normGradSqFun_def, gradFun_eq_zero_of_mfderiv_eq_zero (S.family.metric t) F
      mfderiv_const, ((S.family.metric t).inner x).map_zero₂]
  refine ⟨⟨fun _ => le_rfl, fun z => (isClosed_le F.2.continuous continuous_const).isCompact,
    ?_, 1, le_rfl, ?_⟩, ?_⟩
  · simp only [slabAction, hz]
    simp
  · intro r _ x
    rw [hz]
    exact mul_nonneg zero_le_one (Real.exp_pos _).le
  simp only [hz, integral_zero]

end DifferentialGeometry.PDE.RicciFlow
end
