/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedFutureRadius
import RicciFlow.MeasureTheory.Measure.MovingBallMass

/-! # A single bounded positive-mass ball locates every retained radius test -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bamler DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.Correspondence
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "𝒞" => D.correspondence
local notation "Πst" => B.subsequencePairs D.index

set_option maxHeartbeats 950000 in
-- Reducing the retained supported pairs involves both physical subsequences.
/-- The anchor need not converge. Positive distinguished mass in one bounded
ball about it forces each visibly convergent family to stay within bounded
distance of the anchor. The radius bound on the original balls then applies. -/
theorem RadiusAtlas.radius_lower_of_bounded_mass_ball {s : ℝ} (hs₀ : s < 0)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (hs : ∀ o, s ∈ (𝒞).times (o.map κ))
    {J : Set ℝ} (hsJ : s ∈ J)
    (hJ : ConvergesWithinOnCompacts (fun o => Πst (o.map κ)) ((𝒞).reindex (Option.map κ)) J)
    (o : ∀ n, (Πst (some (κ n))).flow.Slice ⟨s, (𝒞).subset_domain _ (hs (some n))⟩)
    {m : ℝ≥0∞} (hm : 0 < m) (r : ℝ)
    (hmass : ∀ᶠ n in atTop, m ≤ ((Πst (some (κ n))).conjugate.probability
      ⟨s, (𝒞).subset_domain _ (hs (some n))⟩).toMeasure (ball (o n) r))
    {ρ : ℝ≥0∞} (hball : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ x : (Πst (some (κ n))).flow.Slice
      ⟨s, (𝒞).subset_domain _ (hs (some n))⟩, dist (o n) x ≤ A →
      ρ ≤ curvatureRadius (B.originalSolution (D.index (κ n))) x.val s) :
    ∀ x, ρ ≤ D.radius ⟨⟨s, (𝒞).subset_domain none (hs none)⟩, x⟩ := by
  intro x
  let C := (𝒞).reindex (Option.map κ)
  let ν (i : Option ℕ) := (Πst (i.map κ)).conjugate.probability (retainedSliceTime C hs i)
  let e (i : Option ℕ) := C.embedding i ⟨s,hs i⟩
  have hν := hJ.strictlyConvergesWithin_probability hs hsJ
  obtain ⟨xs,hx⟩ := C.exists_tendsto_embedding_of_strictlyConvergesWithin hs ν hν
    ((Πst none).fullSupport _) x
  have hweak : Tendsto (fun n => (ν (some n)).map (e (some n))) atTop (𝓝 ((ν none).map (e none))) :=
    ProbabilityMeasure.tendsto_of_tendsto_wassersteinOnePrimal hν
  obtain ⟨A,_,hA⟩ := ProbabilityMeasure.exists_pos_eventually_lt_moving_ball hweak hx
    (a := 1 - m) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hm.ne')
  have hr := D.tendsto_radius_of_reindexed_labels_at hs₀ hκ hs hsJ hJ x xs hx
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  filter_upwards [hmass,hA,hball (r+A)] with n hn ha hrad
  apply hrad (xs n)
  by_contra! hd
  have hdis := Metric.ball_disjoint_ball (x := o n) (y := xs n) hd.le
  have hi := C.isometry_embedding (some n) ⟨s,hs (some n)⟩
  change 1-m < ((ν (some n)).map (e (some n))).toMeasure (ball (e (some n) (xs n)) A) at ha
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hi.continuous.measurable
      measurableSet_ball,
    hi.preimage_ball] at ha
  have hsub := measure_mono (μ := (ν (some n)).toMeasure) hdis.le_compl_left
  rw [prob_compl_eq_one_sub measurableSet_ball] at hsub
  exact ha.not_ge (hsub.trans (tsub_le_tsub_left hn 1))

end BryantBlueprint.PhysicalSourceSlabs
