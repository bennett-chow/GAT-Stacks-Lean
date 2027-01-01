/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedMassLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalHermitian

/-! # The compact core and a supporting exhaustion -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The union precedes the compact source. Its full volume transfers
to all physical clocks, even the two endpoints. -/
def nativeCoreExhaustionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ a c : ℝ, a < c → nativeSublevelGeometry S a c →
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure II M (g r)
    let ν := volume.restrict (Ioo 0 (c - a))
    let C := fun t x => metricScalarAt (g (a + t)) x ^ 2 / 2 +
      tensorSq (g (a + t)) (ricciBilinear (g (a + t))) x
    (∀ r ∈ Ioo a c, IsKahler (g r)) ∧
      Integrable (fun t => ∫ x, C t x ∂μ (a + t)) ν ∧
      (∀ᵐ t ∂ν, Integrable (C t) (μ (a + t))) ∧
      ∃ U : TopologicalSpace.Opens M, nativeOpenLogSlab S U c (c - a) ∧
        (∀ r, ∀ᵐ x ∂μ r, x ∈ (U : Set M)) ∧
        ∀ K : Set M, IsCompact K → K ⊆ (U : Set M) →
          ∃ (ρ : ℕ → C^∞⟮II, M; ℝ⟯) (l : ℕ → ℝ),
            let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
            let Ω := fun j => domain (ρ j) (l j)
            (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) ∧
            Monotone O ∧ (⋃ j, O j) = (U : Set M) ∧
            (∀ j, K ⊆ O j ∧ IsCompact (closure (O j)) ∧ RegularLevel (E := E) (ρ j) (l j) ∧
              (∀ᵐ t ∂ν, LeviNonnegative (g (a + t)) (ρ j) (l j))) ∧
            (∀ L : Set M, IsCompact L → L ⊆ (U : Set M) → ∀ᶠ j in atTop, L ⊆ O j) ∧
            ∀ t, ∀ᵐ x ∂μ (a + t), ∀ᶠ j in atTop, x ∈ Ω j

/-- A single good slice supplies full measure for all metrics.
Discard the finite initial segment only after fixing the support. -/
theorem native_core_exhaustion {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCoreExhaustionContract S := by
  intro a c ha hG g μ ν C
  obtain ⟨hk, hJ, ρ, l, U, he, hu, hs, hg⟩ := hG
  let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
  let Ω := fun j => domain (ρ j) (l j)
  have hn : (ae ν).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (sub_pos.mpr ha))).ne'
  obtain ⟨t, ht⟩ := hg.exists
  have full (r) : ∀ᵐ x ∂μ r, x ∈ (U : Set M) := by
    have h : μ r ≪ μ (a + t) := by
      unfold μ
      rw [riemannianVolumeMeasure_eq_withDensity (g (a + t)) (g r)]
      exact withDensity_absolutelyContinuous _ _
    exact h.ae_le ht.2.2
  refine ⟨hk, hJ, hg.mono fun _ hx => hx.1, U, hu, full, ?_⟩
  intro K hK hi
  have hsub (j) : O j ⊆ Ω j := fun _ h => (show ρ j _ < l j from h).le
  obtain ⟨N, hm, he', hN, hmem, htail⟩ := native_supported_tail O Ω U
    (fun j => ⟨(nativeStrictSublevel (ρ j) (l j)).isOpen, (hs j).1, hsub j, (hs j).2.2⟩)
    he K hK hi
  refine ⟨fun j => ρ (N + j), fun j => l (N + j), ?_, hm, he', ?_, htail, ?_⟩
  · intro j
    exact ⟨(nativeStrictSublevel _ _).isOpen, (hs (N + j)).1, (hN j).2.2⟩
  · intro j
    exact ⟨(hN j).1, (hN j).2.1, (hs (N + j)).2.1,
      hg.mono fun _ h => h.2.1 (N + j)⟩
  exact fun r => (full (a + r)).mono hmem

end DifferentialGeometry.PDE.RicciFlow
end
