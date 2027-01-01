/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedRegularity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CommonTangentEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryEntropyFlat

/-! # The entire smooth round seed and its physical entropy from the singularity model -/
noncomputable section
open Set Function Filter MeasureTheory Manifold Bamler DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs

/-- Original stationary presentation, smooth physical realization of the prescribed
round tangent, standard conjugate law on its strict-past slices almost everywhere,
and a common physical Nash entropy on every blowdown at the same marked point. -/
def HasRegularRoundSeed (X : Type u) [TopologicalSpace X] (d : X → X → ℝ≥0∞)
    (sm : (X → ℝ) → Prop) (L : (X → ℝ) → X → ℝ) : Prop :=
  ∃ (S : ClosedFlowSource.{u}) (T : MetricFlowPair.{u} (Iio (0 : ℝ))),
  IsFiniteTimeBlowupPair S.flow T ∧
  ∃ (hdom : Iio (0 : ℝ) ⊆ T.times) (e₀ : SliceCoordinates X (T.flow.restrict hdom)),
  IsGeometricPresentation e₀ (fun _ => d) sm (fun _ => L) ∧
  ∃ (s : T.times) (q : T.flow.Slice s) (W : ℝ) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
    T.IsTangentFlowAtInfinity s q Q ∧ HasRoundThreeCylinderSlices Q ∧
    (∀ U : MetricFlowPair.{u} (Iic (0 : ℝ)), T.IsTangentFlowAtInfinity s q U →
      ∃ E : EntropyFlatTangent S U, E.entropy = W) ∧
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      let V := ofConjugateHeatFlowSupport μ
      V.flow.IsFutureContinuous ∧ V.flow.IsHConcentrated (bamlerHn 4) ∧
      ∃ (E : EntropyFlatTangent S V), E.entropy = W ∧
        ∃ (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
          (p : V.flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (D : B.RadiusAtlas p),
          (∀ z : V.flow.SpaceTime, (z.time : ℝ) < 0 → 0 < D.radius z) ∧
          (⋃ i, range (D.chart i).lim.toSpaceTime) = {z | (z.time : ℝ) < 0} ∧
          ∀ᵐ t : ℝ, ∀ ht : t < 0, ∃ χ : V.flow.Slice ⟨t,ht.le⟩ ≃ᵐ RoundCylinder,
            (∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (χ x) (χ y)) ∧
            Measure.map χ (V.conjugate.probability ⟨t,ht.le⟩).toMeasure = cylinderConjugate t

/-- The stationary data retain the same original closed source, finite-time blowup,
marked tangent at infinity, and geometric presentation throughout the construction. -/
theorem CylindricalSourceData.regular_round_seed {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop}
    {L : (X → ℝ) → X → ℝ} (h : CylindricalSourceData X d sm L)
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1) : HasRegularRoundSeed X d sm L := by
  obtain ⟨T, ⟨S,hB⟩, ⟨s,q,Q,ht,hround⟩, hdom, e₀, he₀⟩ := h
  obtain ⟨W,hW⟩ := exists_common_entropyFlatTangents S hB
    (S.isHConcentrated_of_stationary_presentation hB hdom he₀ hcut) s q
  obtain ⟨E, hE⟩ := hW Q ht
  obtain ⟨F, μ, e, he, hf, hc, E', hE', h⟩ := E.exists_regular_round_seed hround
  exact ⟨S,T,hB,hdom,e₀,he₀,s,q,W,Q,ht,hround,hW,F,μ,e,he,hf,hc,E',hE'.trans hE,h⟩

/-- Every smooth four-dimensional steady singularity model with the metric-only
round blowdown has this fully regular representative and common physical entropy. -/
theorem SmoothCylindricalModel.regular_round_seed
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold 𝓘(ℝ, Euc 4) ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, Euc 4) M} {f : C^∞⟮𝓘(ℝ, Euc 4), M; ℝ⟯}
    (H : SmoothCylindricalModel g f) :
    HasRegularRoundSeed M (riemannianEDistOf g) (ContMDiff 𝓘(ℝ, Euc 4) 𝓘(ℝ) ∞)
      (fun v x => laplacian (LeviCivita g) g v x + g.inner x (gradFun g f x) (gradientFun g v x)) :=
  letI := ChartedSpace.locallyCompactSpace (Euc 4) M
  H.limits.regular_round_seed exists_smooth_source_cutoff

end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint
/-- The same assertion on an isolated-quotient steady orbifold uses smooth lifts
on whole uniformizing charts and the intrinsic orbifold distances. -/
theorem CylindricalModel.regular_round_seed {X : Type u} [MetricSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A} (H : CylindricalModel g f) :
    HasRegularRoundSeed X g.lengthEDist (SmoothOnLifts A) (driftedHeatOperator g f) := by
  let : WeaklyLocallyCompactSpace X := ⟨fun p => by
    obtain ⟨φ, _, hone, hK, _⟩ := A.exists_smooth_bump isOpen_univ (mem_univ p)
    refine ⟨tsupport φ, hK, ?_⟩
    filter_upwards [hone] with y hy
    exact subset_closure (Function.mem_support.mpr (hy.trans_ne one_ne_zero))⟩
  apply H.limits.regular_round_seed
  intro K U hK hU hKU
  obtain ⟨φ, hcomp, hone, hsup, h01⟩ := A.exists_smooth_cutoff hK hU hKU
  exact ⟨φ, φ.smooth_lift, φ.continuous, hcomp, hone, subset_closure.trans hsup, h01⟩

end BryantOrbifold
