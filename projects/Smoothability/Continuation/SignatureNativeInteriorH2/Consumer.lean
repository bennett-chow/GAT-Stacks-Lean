import Continuation.SignatureNativeInteriorH2.All
import IndexTheory.Donaldson.Model4

/-! Simultaneous second-order regularity in a four-manifold neighborhood. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open IndexTheory.Donaldson
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (a : M) :
    let χ := extChartAt I a
    let μ := (Module.finBasis ℝ Model4).addHaar
    ∃ Ω V : Opens Model4, χ a ∈ V ∧ V ≤ Ω ∧
      ∃ (K : Set M) (hK : IsCompact K)
        (ha : K ⊆ (trivializationAt Model4 (TangentSpace I) a).baseSet)
        (hΩ : (Ω : Set Model4) ⊆ χ '' K),
        ∀ (σ : Fin 2 → Fin (Module.finrank ℝ Model4)) (f : TensorL2 0 2 g),
          ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
            tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 2 f) := by
  obtain ⟨Ω, V, hx, hV, K, hK, ha, hΩ, hz⟩ := exists_neighborhood_W22_all_rough_components g a
  exact ⟨Ω, V, hx, hV, K, hK, ha, hΩ, fun σ f => hz 2 σ f⟩
