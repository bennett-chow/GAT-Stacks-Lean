/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the metric, distance and volume on the labelled open.
-/
import LiftBiholomorphic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore

/-! # A single family of pullback metrics and their completions -/

noncomputable section

open Set Manifold MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace F S] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ S]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space S] [T2Space V] [SigmaCompactSpace S]
    [SigmaCompactSpace V] [ConnectedSpace S] [ConnectedSpace V]

local notation "II" => 𝓘(ℝ, F)

/-- The metric on the labels is determined by the two-slot tensor
identity. The same map transports Riemannian volume and has a unique
extension to an isometry of the whole completions. -/
theorem label_transport (k : S → V) (hk : nativeDiscPointForward F k)
    (inj : Function.Injective k) (hp : nativeDiscPrincipalRange F (range k))
    (h : ℝ → SmoothRiemannianMetric II V) :
    ∃! g : ℝ → SmoothRiemannianMetric II S, nativeDiscPointTransport k h g ∧
      ∀ t : ℝ,
        let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace S := (g t).toPseudoMetricSpace
        let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        letI : MeasurableSpace V := borel V
        letI : BorelSpace V := ⟨rfl⟩
        Isometry k ∧ DenseRange k ∧ MeasurableEmbedding k ∧
          MeasurePreserving k (riemannianVolumeMeasure II S (g t))
            (riemannianVolumeMeasure II V (h t)) ∧
          ∃! e : Completion S ≃ᵢ Completion V, ∀ x : S, e x = (k x : Completion V) := by
  obtain ⟨g, hg, hu⟩ := native_disc_marking_pointtransport F k hk h
  have ck := SchwarzPotential.contMDiff_real_of_complex hk.1
  refine ⟨g, ⟨hg, ?_⟩, fun g' hg' => hu g' hg'.1⟩
  intro t
  have hl : IsLocalDiffeomorph II II ∞ k := by
    refine isLocalDiffeomorph_of_injective_mfderiv k ck ?_ rfl
    intro x v w hvw
    by_contra hne
    have hpos : 0 < (g t).inner x (v - w) (v - w) :=
      (g t).pos x (v - w) (sub_ne_zero.mpr hne)
    rw [hg t, map_sub, hvw, sub_self, _root_.map_zero] at hpos
    exact lt_irrefl _ hpos
  exact native_disc_marking_restore (g t) (h t) k hl inj hp (hg t)

end MMPCheck
end
