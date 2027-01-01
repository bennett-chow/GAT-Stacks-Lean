/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularConcentration
import OriginalBumpRateSources

/-! # Fixed regular distance tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Use the ambient source measure for the essential bound and the actual
terminal row for the expectation, with the same regular vertices as in #1331. -/
def nativeDistanceConcentrationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
    (μ : ℝ → Measure M) (k : ∀ r, X → Lp ℝ 2 (μ r)) : Prop :=
  ∀ (T R B : ℝ) (O : Set M) (f : X → M → ℝ),
    let ν := fun z r => nativeRowMeasure (μ r) (k r z)
    0 < R → 0 ≤ B → IsOpen O → (∀ z, j z ∈ O) → nativeBumpGeometry S T O →
    (∀ q ∈ Ioo 0 R, ∀ z : G, nativeBumpBound S (T - q) T (j z) (ν z (T - q))) →
    (∀ x ∈ G, ∀ z : G, ContinuousAt (f x) (j z) ∧ f x (j z) = dist x z) →
    (∀ x ∈ G, ∀ q ∈ Ioo 0 R, AEStronglyMeasurable (f x) (μ (T - q)) ∧
      ∀ᵐ y ∂μ (T - q), |f x y| ≤ B) →
    ∀ x ∈ G, ∀ z ∈ G,
      Tendsto (fun q => ∫ y, f x y ∂ν z (T - q)) (𝓝[>] 0) (𝓝 (dist x z))

omit [SigmaCompactSpace M] in
/-- The density belongs to the physical source volume at each lag.
The same family gives concentration for all fixed regular pairs. -/
theorem native_distance_concentration {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
    (μ : ℝ → Measure M) (k : ∀ r, X → Lp ℝ 2 (μ r)) :
    nativeDistanceConcentrationContract S G j μ k := by
  intro T R B O f ν hR hB hO hj hg hb hf hm x hx z hz
  obtain ⟨hc, he⟩ := hf x hx ⟨z, hz⟩
  change Tendsto _ _ (𝓝 (dist x (↑(⟨z, hz⟩ : G))))
  rw [← he]
  refine native_regular_concentration S T R B O (j ⟨z, hz⟩) (fun q => ν z (T - q))
    (f x) hR hB hO (hj _) hg (fun q hq => hb q hq ⟨z, hz⟩) hc ?_
  intro q hq
  have ha : ν z (T - q) ≪ μ (T - q) := withDensity_absolutelyContinuous _ _
  obtain ⟨hfm, hfb⟩ := hm x hx q hq
  exact ⟨AEStronglyMeasurable.mono_ac ha hfm, ha.ae_le hfb⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_distance_concentration))

end DifferentialGeometry.PDE.RicciFlow
end
