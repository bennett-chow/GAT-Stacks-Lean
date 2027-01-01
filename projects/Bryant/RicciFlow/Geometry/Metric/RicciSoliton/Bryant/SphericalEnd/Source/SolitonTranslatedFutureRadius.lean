/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedRadiusAt
import RicciFlow.Bamler.MetricFlow.TwoPointApproximation
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict

/-! # Uniform original radius at a time approached by retained future slices -/
noncomputable section
open Set Filter Manifold MeasureTheory Bamler DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.Correspondence
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "𝒞" => D.correspondence
local notation "Πst" => B.subsequencePairs D.index

/-- Actual original radius bounds on every bounded ball about one tracked label
pass to the entire retained slice, regardless of its topology or marked coverage. -/
theorem RadiusAtlas.radius_lower_on_retained_slice {s : ℝ} (hs₀ : s < 0)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hs : ∀ o, s ∈ (𝒞).times (o.map κ))
    {J : Set ℝ} (hsJ : s ∈ J)
    (hJ : ConvergesWithinOnCompacts (fun o => Πst (o.map κ)) ((𝒞).reindex (Option.map κ)) J)
    (o : ∀ i, (Πst (i.map κ)).flow.Slice ⟨s, (𝒞).subset_domain _ (hs i)⟩)
    (ho : Tendsto (fun n => (𝒞).embedding (some (κ n)) ⟨s, hs (some n)⟩ (o (some n))) atTop
      (𝓝 ((𝒞).embedding none ⟨s, hs none⟩ (o none))))
    {ρ : ℝ≥0∞} (hball : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ x : (Πst (some (κ n))).flow.Slice
      ⟨s, (𝒞).subset_domain (some (κ n)) (hs (some n))⟩, dist (o (some n)) x ≤ A →
      ρ ≤ curvatureRadius (B.originalSolution (D.index (κ n))) x.val s) :
    ∀ x, ρ ≤ D.radius ⟨⟨s, (𝒞).subset_domain none (hs none)⟩, x⟩ := by
  intro x
  let C := (𝒞).reindex (Option.map κ)
  obtain ⟨xs,hx⟩ := C.exists_tendsto_embedding_of_strictlyConvergesWithin hs
    (fun i => (Πst (i.map κ)).conjugate.probability ⟨s, (𝒞).subset_domain _ (hs i)⟩)
    (hJ.strictlyConvergesWithin_probability hs hsJ) ((Πst none).fullSupport _) x
  have hd : Tendsto (fun n => dist (o (some n)) (xs n)) atTop (𝓝 (dist (o none) x)) := by
    have hh := ho.dist hx
    change Tendsto (fun n => dist ((𝒞).embedding (some (κ n)) ⟨s, hs (some n)⟩ (o (some n)))
      ((𝒞).embedding (some (κ n)) ⟨s, hs (some n)⟩ (xs n))) atTop (𝓝 (dist
      ((𝒞).embedding none ⟨s,hs none⟩ (o none)) ((𝒞).embedding none ⟨s,hs none⟩ x))) at hh
    rw [((𝒞).isometry_embedding none ⟨s,hs none⟩).dist_eq (o none) x] at hh
    simpa only [(𝒞).isometry_embedding _ _ |>.dist_eq] using hh
  have hr := D.tendsto_radius_of_reindexed_labels_at hs₀ hκ hs hsJ hJ x xs hx
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  filter_upwards [hball (dist (o none) x + 1),
    hd.eventually_lt_const (lt_add_one (dist (o none) x))] with n hn hx
  exact hn _ hx.le

/-- The natural spacetime continuity of the original limit radius recovers its
uniform lower bound on an exceptional slice from a decreasing sequence of genuine
future slices. No marking at the exceptional time is assumed. -/
theorem RadiusAtlas.radius_lower_of_future_slices (s : (V).times) (hs₀ : (s : ℝ) < 0)
    (hf : (V).flow.IsFutureContinuousAt s)
    (t : ℕ → (V).times) (hm : Antitone t) (hst : ∀ n, s ≤ t n) (ht₀ : ∀ n, (t n : ℝ) < 0)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) {ρ : ℝ≥0∞}
    (hρ : ∀ᶠ n in atTop, ∀ y, ρ ≤ D.radius ⟨t n, y⟩) :
    ∀ x, ρ ≤ D.radius ⟨s,x⟩ := by
  intro x
  obtain ⟨w⟩ := ((V).conjugate.probability (t 0)).nonempty
  have hx : x ∈ (V).flow.sliceSupport s := (V).sliceSupport_eq_univ s ▸ mem_univ x
  obtain ⟨y,_,_,_,_,hy,_⟩ := (V).flow.exists_two_point_spaceTime_approximations_of_futureContinuous
    (D.setting.hConcentrated none) s hf (isLeftAccumulationTime_Iic s.2) t hm hst ht w x x hx hx
  have hr := (D.continuous ⟨s,x⟩ hs₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hy,Eventually.of_forall fun n => ht₀ n⟩)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hr (hρ.mono fun n hn => hn (y n))

end BryantBlueprint.PhysicalSourceSlabs
