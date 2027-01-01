/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentParallelSlices
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPositiveEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalBlowdownCompactness

/-! # A parallel direction at every blowdown of the original smooth steady model -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open scoped NNReal ENNReal Topology ContDiff Manifold
namespace BryantBlueprint
open SphericalEnd
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- From just the raw steady model, choose its actual closed-flow approximation and
its weak spherical seed. At every pole of this same source, every tangent has an
entropy-flat original approximation and a global regular-parallel height at
almost every negative time. Every sequence of length scales tending to zero
contains a subsequence realizing such a tangent. -/
theorem SmoothCylindricalModel.exists_physical_tangents_with_nonconstant_heights
    (H : SmoothCylindricalModel g f) :
    ∃ E > 0, (∀ x, hamiltonEnergy g f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      (∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s p Q ∧ HasRoundThreeCylinderSlices Q) ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
        (fun _ u x => laplacian (LeviCivita g) g u x +
          g.inner x (gradFun g f x) (gradientFun g u x)) ∧
      ∀ (s : P.times) (p : P.flow.Slice s),
      (∀ (Q : MetricFlowPair.{u} (Iic (0 : ℝ))), P.IsTangentFlowAtInfinity s p Q →
        Nonempty (EntropyFlatTangent S Q) ∧
          ∀ᵐ t : ℝ, t < 0 → ∀ ht : t ∈ Q.times,
            HasNonconstantRegularParallelHeight Q.flow ⟨t, ht⟩ E) ∧
      ∀ (l : ℕ → ℝ≥0) [h : ∀ i, NeZero (l i)], Tendsto (fun i => (l i : ℝ)) atTop (𝓝 0) →
        ∃ (κ : ℕ → ℕ) (_ : StrictMono κ) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
          @MetricFlowPair.IsTangentFlowAlong _ P s p Q (l ∘ κ) (fun i => h (κ i)) := by
  classical
  obtain ⟨E, hE, hen⟩ := H.exists_positive_hamiltonEnergy
  obtain ⟨P, ⟨S, hB⟩, hseed, hdom, e, he⟩ := H.limits
  refine ⟨E, hE, hen, S, P, hB, hseed, hdom, e, he, ?_⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let e' : SliceCoordinates M P.flow := fun t => e ⟨t, P.subset t.2⟩
  intro s p
  constructor
  · intro Q hQ
    refine ⟨entropyFlatTangent_of_stationary S hB hdom he exists_smooth_source_cutoff s p hQ, ?_⟩
    obtain ⟨l, hl, hzero, ht⟩ := MetricFlowPair.isTangentFlowAtInfinity_iff.mp hQ
    have hW (n : ℕ) := hasHeatLiftsOn_of_smooth_tangent P.flow e' hdom H he hE hen s
      (P.subset s.2) p l hzero ht (T := (n : ℝ) + 1) (by positivity)
    exact ae_nonconstant_parallel_of_window_lifts hE hW
  · intro l hl hzero
    obtain ⟨κ, hκ, Q, _, _, ht, _⟩ := S.exists_physical_blowdown_subsequence hB hdom he
      exists_smooth_source_cutoff s p l hzero
    exact ⟨κ, hκ, Q, ht⟩

theorem SmoothCylindricalModel.exists_physical_tangents_with_parallel_slices
    (H : SmoothCylindricalModel g f) :
    ∃ E > 0, (∀ x, hamiltonEnergy g f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      (∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s p Q ∧ HasRoundThreeCylinderSlices Q) ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
        (fun _ u x => laplacian (LeviCivita g) g u x +
          g.inner x (gradFun g f x) (gradientFun g u x)) ∧
      ∀ (s : P.times) (p : P.flow.Slice s),
      (∀ (Q : MetricFlowPair.{u} (Iic (0 : ℝ))), P.IsTangentFlowAtInfinity s p Q →
        Nonempty (EntropyFlatTangent S Q) ∧
          ∀ᵐ t : ℝ, t < 0 → ∀ ht : t ∈ Q.times, HasRegularParallelHeight Q.flow ⟨t, ht⟩ E) ∧
      ∀ (l : ℕ → ℝ≥0) [h : ∀ i, NeZero (l i)], Tendsto (fun i => (l i : ℝ)) atTop (𝓝 0) →
        ∃ (κ : ℕ → ℕ) (_ : StrictMono κ) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
          @MetricFlowPair.IsTangentFlowAlong _ P s p Q (l ∘ κ) (fun i => h (κ i)) := by
  obtain ⟨E, hE, henergy, S, P, hB, hseed, hdom, e, he, h⟩ :=
    H.exists_physical_tangents_with_nonconstant_heights
  refine ⟨E, hE, henergy, S, P, hB, hseed, hdom, e, he, ?_⟩
  intro s p
  refine ⟨?_, (h s p).2⟩
  intro Q hQ
  obtain ⟨hflat, hparallel⟩ := (h s p).1 Q hQ
  refine ⟨hflat, ?_⟩
  filter_upwards [hparallel] with t ht hn htime
  exact (ht hn htime).toRegularParallelHeight

end BryantBlueprint
