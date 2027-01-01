/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatTangent

/-! # Entropy-flat physical approximations for stationary source data

Smooth or isolated-quotient cutoffs transfer H-concentration to all times
of the stationary limit, as in the physical tangent construction. Both kinds
of source therefore admit the entropy-flat selection.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Function TopologicalSpace Manifold
open scoped Topology NNReal ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
universe u
namespace BryantBlueprint
open MetricFlow MetricFlowPair Bamler.SmoothFlow
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

/-- The finite-time blowup with its actual stationary geometric presentation
is concentrated at every negative time. -/
theorem ClosedFlowSource.isHConcentrated_of_stationary_presentation
    {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    : P.flow.IsHConcentrated (bamlerHn 4) := by
  obtain ⟨_, t, p, l, hl, _, hconv⟩ := hB
  let t₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  let : MetrizableSpace X := (e t₁).isEmbedding.metrizableSpace
  let : SecondCountableTopology X := (e t₁).isEmbedding.secondCountableTopology
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact hconv.isHConcentrated_of_stationary hdom he hcut
    (fun n => S.isHConcentrated.rescaledPointedPair (t n) (p n) (l n))

/-- Construction for a prescribed stationary measured limit and a prescribed
tangent at any of its poles. The concentration of both flows follows from
the closed source and the stationary presentation. -/
theorem entropyFlatTangent_of_stationary {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (s : P.times) (q : P.flow.Slice s) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (ht : P.IsTangentFlowAtInfinity s q Q) : Nonempty (EntropyFlatTangent S Q) := by
  exact exists_entropyFlatTangent S hB
    (S.isHConcentrated_of_stationary_presentation hB hdom he hcut) s q ht

/-- A measured stationary cylindrical singularity model yields a single
physical sequence with flat entropy converging to a round measured tangent. -/
theorem CylindricalSourceData.exists_entropyFlatTangent {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop}
    {L : (X → ℝ) → X → ℝ} (h : CylindricalSourceData X d sm L)
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (EntropyFlatTangent S Q) := by
  obtain ⟨P, ⟨S,hB⟩, ⟨s,q,Q,ht,hround⟩, hdom, e, he⟩ := h
  exact ⟨S,Q,hround,entropyFlatTangent_of_stationary S hB hdom he hcut s q ht⟩

/-- Smooth compact cutoffs for the stationary four-dimensional source. -/
theorem exists_smooth_source_cutoff {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold 𝓘(ℝ, Euc 4) ∞ M] [T3Space M] [SigmaCompactSpace M]
    (K U : Set M) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, Euc 4) 𝓘(ℝ, ℝ) ∞ φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
      EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ, hzero, hone, hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, Euc 4) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
  have hsup : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
    fun x hx => hzero (fun hxi => hx (interior_subset hxi))
  exact ⟨φ, φ.contMDiff, φ.contMDiff.continuous, hsup, hone,
    fun x hx => hLU (interior_subset (not_not.mp (fun hxi => hx (hzero hxi)))), hφ⟩

/-- The original smooth singularity-model hypotheses already supply the
cutoffs needed to construct the physical approximation. -/
theorem SmoothCylindricalModel.exists_entropyFlatTangent
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold 𝓘(ℝ, Euc 4) ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, Euc 4) M} {f : C^∞⟮𝓘(ℝ, Euc 4), M; ℝ⟯}
    (h : SmoothCylindricalModel g f) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (EntropyFlatTangent S Q) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  exact h.limits.exists_entropyFlatTangent exists_smooth_source_cutoff


end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint

/-- Smooth invariant cutoffs on the actual orbifold supply the corresponding
construction through isolated quotient points. -/
theorem CylindricalModel.exists_entropyFlatTangent {X : Type u} [MetricSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A} (h : CylindricalModel g f) :
    ∃ (S : ClosedFlowSource.{u}) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
      HasRoundThreeCylinderSlices Q ∧ Nonempty (EntropyFlatTangent S Q) := by
  let : WeaklyLocallyCompactSpace X := ⟨fun p => by
    obtain ⟨φ, _, hone, hK, _⟩ := A.exists_smooth_bump isOpen_univ (mem_univ p)
    refine ⟨tsupport φ, hK, ?_⟩
    filter_upwards [hone] with y hy
    exact subset_closure (Function.mem_support.mpr (hy.trans_ne one_ne_zero))⟩
  apply h.limits.exists_entropyFlatTangent
  intro K U hK hU hKU
  obtain ⟨φ, hcomp, hone, hsup, h01⟩ := A.exists_smooth_cutoff hK hU hKU
  exact ⟨φ, φ.smooth_lift, φ.continuous, hcomp, hone, subset_closure.trans hsup, h01⟩

end BryantOrbifold
