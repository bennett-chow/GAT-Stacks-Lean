/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.LongitudinalWitnesses
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientEdge

/-! # Physical longitudinal heat bounds -/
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

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- Use the actual energy at the first pole and the time integral of
the actual Hessian on the same row at each later proper time. -/
def nativeLongitudinalBounds {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T l : ℝ) (a : ℕ → ℝ) (w : ℕ → ℝ → ℝ)
    (u : ℕ → ℝ → C^∞⟮I, M; ℝ⟯) (ν : ℝ → ℝ → Measure M) : Prop :=
  ∀ p ∈ Ioo 0 l,
    let g := S.family.metric
    let E₀ := fun i s => ∫ x, normGradSqFun (g s) (u i s) x ∂ν p s
    let J := fun i b c => ∫ t in Ioc b c,
      ∫ x, frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u i t) y) x ∂ν p t
    longitudinalHeatBounds a w T p E₀ J

/-- Restrict the projected edge at fixed source and intermediate time.
The coefficient of the cubic error need not be uniform in either. -/
def nativeLongitudinalHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (T l : ℝ) (a : ℕ → ℝ) (w : ℕ → ℝ → ℝ)
    (u : ℕ → ℝ → C^∞⟮I, M; ℝ⟯) (ν : ℝ → ℝ → Measure M),
    (∀ i, ∀ s ∈ Ioo (a i) T, ∀ p ∈ Icc 0 l, ∃ K : ℝ, ∀ z ∈ Icc 0 l,
      (w i z - w i p) ^ 2 ≤ |z - p| ^ 2 *
        ((∫ x, normGradSqFun (S.family.metric s) (u i s) x ∂ν p s) + K * |z - p|)) →
    (∀ i, ∀ p ∈ Icc 0 l, ∀ s b, a i < s → s < b → b < T →
      nativeHeatHessianBound S (ν p) (u i) s b) →
    nativeLongitudinalBounds S T l a w u ν

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- On a sufficiently short forward interval the absolute difference of
parameters is the increment. The action keeps the final energy. -/
theorem native_longitudinal_heat {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeLongitudinalHeatContract S := by
  intro T l a w u ν hedge hH p hp
  have hpc : p ∈ Icc 0 l := ⟨hp.1.le, hp.2.le⟩
  constructor
  · intro i s hs
    obtain ⟨b, hsb, hb⟩ := exists_between hs.2
    have hact := hH i p hpc s b hs.1 hsb hb
    obtain ⟨K, hK⟩ := hedge i s hs p hpc
    refine ⟨hact.2.2.1.2, K, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hp.2)] with t ht
    have h := hK (p + t) ⟨by linarith only [hp.1, ht.1], by linarith only [ht.2]⟩
    rwa [add_sub_cancel_left, abs_of_pos ht.1] at h
  · intro i b c hb hbc hc
    exact (hH i p hpc b c hb hbc hc).2.2.2.2.2.2.2.1

end DifferentialGeometry.PDE.RicciFlow
end
