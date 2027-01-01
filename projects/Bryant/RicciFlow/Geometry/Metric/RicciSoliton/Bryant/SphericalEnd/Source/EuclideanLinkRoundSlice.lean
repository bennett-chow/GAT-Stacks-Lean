/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IsometricProductRoundSlice
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.Manifold.ModelHomeomorph
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Product-slice rigidity for the intrinsic three-dimensional Cheeger–Gromov limit -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open MetricFlow MetricFlowPair DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "D₃" => MorseModel 3
local notation "J₃" => 𝓘(ℝ, D₃)
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- A compact simply connected link in its standard Euclidean three-dimensional
charts can be used directly as the transverse factor in the tangent rigidity theorem. -/
theorem RadiusAtlas.round_slice_of_euclidean_link (h : SmoothRiemannianMetric (𝓡 3) N)
    (t : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous)
    (j : N × ℝ → (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩)
    (hd : ∀ x y, edist (j x) (j y) = riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) x y)
    (hr : ∀ x, 0 < D.radius ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩, j x⟩) :
    ∃ θ : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist t (θ x) (θ y) := by
  let L := (morseModelEuclideanEquiv 2).symm
  let K := (𝓡 3).transContinuousLinearEquiv L
  let : ChartedSpace D₃ N := ChartedSpace.transHomeomorph (M := N) L.toHomeomorph
  let : IsManifold J₃ ∞ N := ChartedSpace.isManifold_transHomeomorph (I := K) (J := J₃)
    L.toHomeomorph (fun _ => rfl)
  let e : N ≃ₘ⟮(𝓡 3),J₃⟯ N := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) N L).trans
    (ChartedSpace.transHomeomorphDiffeomorph K J₃ L.toHomeomorph (fun _ => rfl) ∞)
  let b := e.symm.prodCongr (_root_.Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let h' := Diffeomorph.pullbackMetricCross h e.symm
  have hprod : Diffeomorph.pullbackMetricCross (h.prod (euclideanMetric (E := ℝ))) b =
      h'.prod (euclideanMetric (E := ℝ)) := by
    rw [show b = e.symm.prodCongr (_root_.Diffeomorph.refl 𝓘(ℝ) ℝ ∞) from rfl,
      Diffeomorph.pullbackMetricCross_prodCongr,Diffeomorph.pullbackMetricCross_refl]
  apply D.round_slice_of_isometric_product h' t hf (j ∘ b) _ (fun x => hr (b x))
  intro x y
  rw [← hprod, Metric.edistOf_pullbackMetricCross]
  exact hd (b x) (b y)

end BryantBlueprint.PhysicalSourceSlabs
