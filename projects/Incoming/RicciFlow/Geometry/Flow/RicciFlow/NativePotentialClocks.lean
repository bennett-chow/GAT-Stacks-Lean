/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths

/-! # A single terminal trace for every proper source -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Choose the actual mixed trace on the regular open set once,
and restrict a single potential path through every later source. -/
def nativePotentialClocksContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
    (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯), nativeAffinePotentialPath S a T φ v →
    ∃ τ : ℝ → M → ℝ,
      (∀ r, ∀ x : W, τ r x = nativeMixedTrace ((S.family.metric r).restrictOpen W) h x) ∧
      (∀ r, ∀ x ∉ (W : Set M), τ r x = 0) ∧
      ∀ s ∈ Ico a T, nativeAffinePotentialPath S s T φ v

/-- Use the same background, affine part, and terminal trace for all s.
The velocity bound is inherited only up to each fixed proper endpoint. -/
theorem native_potential_clocks {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativePotentialClocksContract S := by
  classical
  intro a T W h φ v hp
  let τ (r : ℝ) (x : M) := if hx : x ∈ (W : Set M) then
    nativeMixedTrace ((S.family.metric r).restrictOpen W) h ⟨x, hx⟩ else 0
  refine ⟨τ, fun r x => dite_eq_left x.property, fun r _ hx => dite_eq_right hx,
    ?_⟩
  intro s hs
  have hi : Ioo s T ⊆ Ioo a T := fun _ ht => ⟨hs.1.trans_lt ht.1, ht.2⟩
  have hc : Ico s T ⊆ Ico a T := fun _ ht => ⟨hs.1.trans ht.1, ht.2⟩
  obtain ⟨hr, hk, hy, hd, ⟨q, H, hv⟩, ⟨A, χ, he⟩, ⟨C, hC, hφ⟩, hb⟩ := hp
  refine ⟨hi.trans hr, fun t ht => hk t (hi ht), ?_, fun t ht => hd t (hi ht),
    ⟨q, H, fun t ht => hv t (hi ht)⟩, ⟨A, χ, fun t ht => he t (hi ht)⟩,
    ⟨C, hC, fun t ht => hφ t (hc ht)⟩, ?_⟩
  · intro Y hY
    exact ⟨(hy Y hY).1.mono (Set.prod_mono hc (Subset.refl _)),
      (hy Y hY).2.mono (Set.prod_mono hi (Subset.refl _))⟩
  · intro b hb'
    obtain ⟨K, hK, h⟩ := hb b (hi hb')
    exact ⟨K, hK, fun r hr' => h r ⟨hs.1.trans hr'.1, hr'.2⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
