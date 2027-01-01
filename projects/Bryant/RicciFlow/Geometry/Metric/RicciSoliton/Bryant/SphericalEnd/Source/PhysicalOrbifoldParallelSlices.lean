/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentParallelSlices
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldTangentHeatLifts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldPositivity

/-! # Parallel heights on all tangents of a physical steady orbifold with a spherical seed -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair Function
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped NNReal ENNReal Topology
namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A closed physical approximation, its weak spherical seed, and a nonzero parallel height
on the regular charts of almost every slice of every tangent of the same original source. -/
theorem CylindricalModel.exists_physical_tangents_with_nonconstant_heights
    (H : CylindricalModel g f) :
    ∃ E > 0, (∀ x, g.scalar x + g.energy f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      (∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s p Q ∧ HasRoundThreeCylinderSlices Q) ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates X (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
        (fun _ => driftedHeatOperator g f) ∧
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
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hcut (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
      ∃ φ : X → ℝ, SmoothOnLifts A φ ∧ Continuous φ ∧ HasCompactSupport φ ∧ EqOn φ 1 K ∧
        support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1 := by
    obtain ⟨φ, hcomp, hone, hsup, h01⟩ := A.exists_smooth_cutoff hK hU hKU
    exact ⟨φ, φ.smooth_lift, φ.continuous, hcomp, hone, subset_closure.trans hsup, h01⟩
  let e' : SliceCoordinates X P.flow := fun t => e ⟨t, P.subset t.2⟩
  intro s p
  constructor
  · intro Q hQ
    refine ⟨entropyFlatTangent_of_stationary S hB hdom he hcut s p hQ, ?_⟩
    obtain ⟨l, hl, hzero, ht⟩ := MetricFlowPair.isTangentFlowAtInfinity_iff.mp hQ
    have hW (n : ℕ) := H.hasHeatLiftsOn_of_tangent P.flow e' hdom he hE hen s
      (P.subset s.2) p l hzero ht (T := (n : ℝ) + 1) (by positivity)
    exact ae_nonconstant_parallel_of_window_lifts hE hW
  · intro l hl hzero
    obtain ⟨κ, hκ, Q, _, _, ht, _⟩ := S.exists_physical_blowdown_subsequence hB hdom he
      hcut s p l hzero
    exact ⟨κ, hκ, Q, ht⟩

theorem CylindricalModel.exists_physical_tangents_with_parallel_slices
    (H : CylindricalModel g f) :
    ∃ E > 0, (∀ x, g.scalar x + g.energy f x = E) ∧
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ))),
      IsFiniteTimeBlowupPair S.flow P ∧
      (∃ (s : P.times) (p : P.flow.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
        P.IsTangentFlowAtInfinity s p Q ∧ HasRoundThreeCylinderSlices Q) ∧
      ∃ (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates X (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
        (fun _ => driftedHeatOperator g f) ∧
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

end BryantOrbifold
