/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadiusAt
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IsometricProductRoundSlice

/-! # Recognizing a physical tangent slice from translated source points -/
noncomputable section
open Set Function Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "Πst" => B.subsequencePairs D.index
local notation "𝒞" => D.correspondence
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "J₃" => 𝓘(ℝ,D₃)
variable {N : Type v} [TopologicalSpace N] [ChartedSpace D₃ N] [IsManifold J₃ ∞ N]
  [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- Distances, transition-row visibility, and a positive original curvature radius
on translated physical stage labels recognize the entire weak round slice.
The good time is retained only after the first subsequence extraction. -/
theorem RadiusAtlas.round_slice_of_translated_source_points (h : SmoothRiemannianMetric J₃ N)
    (t : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hs : ∀ o, (t : ℝ) ∈ (𝒞).times (o.map σ))
    {J : Set ℝ} (hJt : (t : ℝ) ∈ J)
    (hJ : ConvergesWithinOnCompacts (fun o => Πst (o.map σ)) ((𝒞).reindex (Option.map σ)) J)
    (z : ∀ n, N × ℝ → (Πst (some (σ n))).flow.Slice
      ⟨t, (𝒞).subset_domain (some (σ n)) (hs (some n))⟩)
    (hrows : ∀ x, TranslatedRowBounds ((𝒞).reindex (Option.map σ))
      (fun o => (Πst (o.map σ)).conjugate) hs (fun n => z n x))
    (hdist : ∀ x y, Tendsto (fun n => dist (z n x) (z n y)) atTop
      (𝓝 ((riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) x y).toReal)))
    (hrad : ∀ x, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop, c ≤
      curvatureRadius (B.originalSolution (D.index (σ n))) (z n x).val t) :
    ∃ θ : (V).flow.Slice ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist t (θ x) (θ y) := by
  let G := h.prod (euclideanMetric (E := ℝ))
  let L := RiemannianSlice.homeomorph G
  let : TopologicalSpace.SeparableSpace N :=
    (RiemannianSlice.homeomorph h).symm.surjective.denseRange.separableSpace
      (RiemannianSlice.homeomorph h).symm.continuous
  let : TopologicalSpace.SeparableSpace (RiemannianSlice G) :=
    L.surjective.denseRange.separableSpace L.continuous
  let z' (n : ℕ) (x : RiemannianSlice G) := z n (L.symm x)
  obtain ⟨κ,hκ,j,hj,hconv⟩ := exists_weak_isometric_marking_of_rows
    ((𝒞).reindex (Option.map σ)) (fun o => (Πst (o.map σ)).conjugate) hs
    (hJ.strictlyConvergesWithin_probability hs hJt) z' (fun x => hrows (L.symm x))
    (fun x y => by
      rw [RiemannianSlice.dist_eq G]
      exact hdist (L.symm x) (L.symm y))
  apply D.round_slice_of_isometric_product h t hf (j ∘ L)
  · exact fun x y => (hj.edist_eq (L x) (L y)).trans (RiemannianSlice.edist_eq G (L x) (L y))
  · intro x
    obtain ⟨c,hc,he⟩ := hrad x
    have ht (o : Option ℕ) : (t : ℝ) ∈ (𝒞).times (o.map (σ ∘ κ)) := by
      cases o with
      | none => exact hs none
      | some n => exact hs (some (κ n))
    have hv := D.tendsto_radius_of_reindexed_labels_at t.2 (hσ.comp hκ) ht hJt
      (hJ.comp_tendsto hκ.tendsto_atTop) (j (L x)) (fun n => z (κ n) x) (hconv (L x))
    exact hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hv
      (hκ.tendsto_atTop.eventually he))

end BryantBlueprint.PhysicalSourceSlabs
