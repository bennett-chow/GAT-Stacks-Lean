/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientRoundPropagation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedSliceCriterion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IsolatedRoundSphericalEnd

/-! # From a single physical slice test to the full spherical end -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint
open SphericalEnd
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

/-- Detection at one time on supported representatives of actual blowdowns from
a single stationary presentation. The round reference has the original heat law. -/
def DetectsRoundTangentSlice (P : MetricFlowPair.{u} (Iio (0 : ℝ)))
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom)) : Prop :=
    ∀ (b : Iio (0 : ℝ)) (x : M) (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow),
    let Q := ofConjugateHeatFlowSupport μ
    Q.HasSingletonSlice 0 → Q.flow.IsFutureContinuous → Q.flow.IsHConcentrated (bamlerHn 4) →
    IsRoundShrinkingCylinder Q →
    ∀ (Y : ℕ → MetricFlow.{u} (Iic (0 : ℝ))) (ν : ∀ i, (Y i).ConjugateHeatFlow),
    let U := fun i => ofConjugateHeatFlowSupport (ν i)
    (∀ i, P.IsTangentFlowAtInfinity ⟨b, hdom b.2⟩ (e b x) (U i)) →
    (∀ i, (U i).flow.IsFutureContinuous) → (∀ i, (U i).flow.IsHConcentrated (bamlerHn 4)) →
    (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (U i) Q T) atTop (𝓝 0)) →
    ∃ i, Nonempty (RoundSliceMarking (U i) (-1))

/-- Every tangent at the original pole has the measured round cylindrical
structure up to almost-everywhere isometry, once the physical slice test holds. -/
theorem measured_round_tangents_of_supported_slice_detection
    (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ)))
    (hB : IsFiniteTimeBlowupPair S.flow P) (hdom : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (hr : DetectsRoundTangentSlice P hdom e) (s : P.times) (q : P.flow.Slice s)
    (Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))) (ht : P.IsTangentFlowAtInfinity s q Q₀)
    (hmetric : HasRoundThreeCylinderSlices Q₀) :
    ∀ Q, P.IsTangentFlowAtInfinity s q Q →
      ∃ V, IsRoundShrinkingCylinder V ∧ Nonempty (Q.AEIsometry V) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  have hconc := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have hI : Iic (s : ℝ) ⊆ P.times := fun _ hw =>
    hdom (mem_Iio.mpr ((mem_Iic.mp hw).trans_lt (P.subset s.2)))
  obtain ⟨E₀⟩ := entropyFlatTangent_of_stationary S hB hdom he exists_smooth_source_cutoff s q ht
  obtain ⟨F,μ,eQ,heQ,hf,hHQ,E,_,B,p,D,_⟩ := E₀.exists_full_kernel_measure_radiusAtlas
  let Q := ofConjugateHeatFlowSupport μ
  have hQ := E.isRoundShrinkingCylinder_of_radiusAtlas B D hmetric eQ hf
  have htQ := isTangentFlowAtInfinity_of_vertex_isometry ht eQ heQ
  let b : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let x := (e b).symm q
  have hx : e b x = q := (e b).apply_symm_apply q
  intro V hV
  refine ⟨Q,hQ,tangentAtInfinity_isometric_of_single_slice_and_ancient_ray P.flow s q Q hI
    hconc hQ (isTangentFlowAtInfinity_iff.mp htQ) ?_ ?_ V (isTangentFlowAtInfinity_iff.mp hV)⟩
  · apply single_slice_detection_of_support
    intro Y ν U hu hfut hH hlim
    apply hr b x F μ E.terminal hf hHQ hQ Y ν _ hfut hH hlim
    intro i
    rw [hx]
    exact isTangentFlowAtInfinity_iff.mpr (hu i)
  · intro W hW
    obtain ⟨Ew⟩ := entropyFlatTangent_of_stationary S hB hdom he exists_smooth_source_cutoff
      s q (isTangentFlowAtInfinity_iff.mpr hW)
    obtain ⟨G,ν,φ,hφ,hfut,hH,E',_,B',p',D',_⟩ := Ew.exists_full_kernel_measure_radiusAtlas
    let Z := ofConjugateHeatFlowSupport ν
    refine ⟨Z,φ,hφ,rfl,hH,hfut,?_⟩
    intro hanc
    have hround := D'.hasRoundThreeCylinderSlices_of_ancient_round_ray hfut
      (by norm_num : (-4 : ℝ) < 0) (ae_of_all _ fun s hs => by
        obtain ⟨m⟩ := hanc s hs
        exact ⟨m.equiv,m.metric⟩)
    have hZ := E'.isRoundShrinkingCylinder_of_radiusAtlas B' D' hround (.refl Z) hfut
    obtain ⟨a⟩ := roundPair_rescaled_aeIsometry hQ hZ 1
    obtain ⟨a₀⟩ := roundPair_rescaled_aeIsometry hQ hQ 1
    exact ⟨a.symm.trans a₀⟩

end BryantBlueprint
