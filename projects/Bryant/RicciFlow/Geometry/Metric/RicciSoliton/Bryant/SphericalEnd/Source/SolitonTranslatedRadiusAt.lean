/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadius
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessTools

/-! # Curvature radius at retained times of a further physical subsequence -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "Πst" => B.subsequencePairs D.index
local notation "𝒞" => D.correspondence

/-- Keeping the time only on the subsequence itself suffices. Thus the good
times in the almost-everywhere timewise convergence theorem can be used. -/
theorem RadiusAtlas.tendsto_radius_of_reindexed_labels_at {s : ℝ} (hs₀ : s < 0)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hs : ∀ o, s ∈ (𝒞).times (o.map κ))
    {J : Set ℝ} (hsJ : s ∈ J)
    (hJ : ConvergesWithinOnCompacts (fun o => Πst (o.map κ)) ((𝒞).reindex (Option.map κ)) J)
    (x : (Πst none).flow.Slice ⟨s, (𝒞).subset_domain none (hs none)⟩)
    (y : ∀ k, (Πst (some (κ k))).flow.Slice ⟨s, (𝒞).subset_domain _ (hs (some k))⟩)
    (hy : Tendsto (fun k => (𝒞).embedding (some (κ k)) ⟨s, hs (some k)⟩ (y k)) atTop
      (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ x))) :
    Tendsto (fun k => curvatureRadius (B.originalSolution (D.index (κ k))) (y k).val s)
      atTop (𝓝 (D.radius ⟨⟨s, (𝒞).subset_domain none (hs none)⟩, x⟩)) := by
  let C := (𝒞).reindex (Option.map κ)
  let v : ∀ o, (Πst (o.map κ)).flow.Slice (retainedSliceTime C hs o) :=
    fun o => match o with | none => x | some k => y k
  have he : Tendsto (fun k => C.embedding (some k) ⟨s, hs _⟩ (v (some k))) atTop
      (𝓝 (C.embedding none ⟨s, hs none⟩ (v none))) := hy
  have hpt := (hJ.pointConvergesWithin (D.ordConnected none) hs hsJ v he).1
  let z : (Πst none).flow.SpaceTime := ⟨retainedSliceTime C hs none, x⟩
  let ys (k : ℕ) : (Πst (some (κ k))).flow.SpaceTime := ⟨retainedSliceTime C hs (some k), y k⟩
  let v' (o : Option ℕ) : (Πst (o.map κ)).flow.SpaceTime := ⟨retainedSliceTime C hs o, v o⟩
  have hvs : extend (P := fun o => Πst (o.map κ)) z ys = v' := by
    funext o
    cases o <;> rfl
  apply D.supported_subsequence_radius_limit z hs₀ hκ ys
  rw [hvs]
  exact ⟨hpt.1, fun a b hab => (hpt.2 a b hab).mono_set
    (inter_subset_inter_left _ (empty_subset _))⟩

end BryantBlueprint.PhysicalSourceSlabs
