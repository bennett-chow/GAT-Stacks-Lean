/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricHarmonicRemoval
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The same metric potential and its actual Poisson lift -/

noncomputable section
open Set Filter Manifold MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold I ∞ M] [T2Space M]

/-- The original potential has a local smooth representative across the same
spatial cubic set. The supplied v is the SAME genuine smooth Poisson lift;
only equality of its actual intrinsic source with the original one is used.
No weak/H1 extension or bound for assigned singular values is required. -/
theorem exists_smooth_extension_of_bounded_metric_poisson_remainder_and_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M)
    {O S : Set V} (op : IsOpen O) (closedS : IsClosed S)
    (inside : O ⊆ (extChartAt I α).target) {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {f v : V → ℝ} (sf : ContDiffOn ℝ ∞ f (O \ S)) (sv : ContDiffOn ℝ ∞ v O)
    (bounded : ∀ K, IsCompact K → K ⊆ O →
      ∃ B, ∀ x ∈ K \ S, ‖f x‖ ≤ B)
    (sameSource : ∀ y ∈ O \ S,
      laplacian (LeviCivita g) g (f ∘ extChartAt I α) ((extChartAt I α).symm y) =
      laplacian (LeviCivita g) g (v ∘ extChartAt I α) ((extChartAt I α).symm y))
    {p : V} (hp : p ∈ O) :
    ∃ (U : Set V) (F : V → ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ContDiffOn ℝ ∞ F U ∧ EqOn f F (U \ S) := by
  classical
  let T := O \ S
  let q : V → ℝ := T.piecewise (f - v) 0
  have ot : IsOpen T := op.sdiff closedS
  have equal : EqOn q (f - v) T := by
    intro y hy
    exact piecewise_eq_of_mem T (f - v) 0 hy
  have sq : ContDiffOn ℝ ∞ q T := (sf.sub (sv.mono sdiff_subset)).congr equal
  have mq : Measurable q :=
    (sf.sub (sv.mono sdiff_subset)).continuousOn.measurable_piecewise
      continuous_zero.continuousOn ot.measurableSet
  have bq : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖q x‖ ≤ B := by
    intro K compact sub
    obtain ⟨Bf, bf⟩ := bounded K compact sub
    obtain ⟨Bv, bv⟩ := compact.exists_bound_of_continuousOn (sv.continuousOn.mono sub)
    refine ⟨max (Bf + Bv) 0, ?_⟩
    intro y hy
    by_cases regular : y ∈ T
    · rw [equal regular]
      exact (norm_sub_le _ _).trans
        ((add_le_add (bf y ⟨hy, regular.2⟩) (bv y hy)).trans (le_max_left _ _))
    · rw [show q y = 0 from piecewise_eq_of_notMem T (f - v) 0 regular, norm_zero]
      exact le_max_right _ _
  have hq : ∀ y ∈ T, laplacian (LeviCivita g) g
      (q ∘ extChartAt I α) ((extChartAt I α).symm y) = 0 := by
    intro y hy
    let x := (extChartAt I α).symm y
    have target := inside hy.1
    have source : x ∈ (chartAt V α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target target
    have coordinateValue : extChartAt I α x = y := (extChartAt I α).right_inv target
    have coord : ContMDiffAt I I ∞ (extChartAt I α) x := contMDiffAt_extChartAt' source
    have sfLift : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ extChartAt I α) x := by
      apply ContMDiffAt.comp x _ coord
      rw [coordinateValue]
      exact (sf.contDiffAt (ot.mem_nhds hy)).contMDiffAt
    have svLift : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (v ∘ extChartAt I α) x := by
      apply ContMDiffAt.comp x _ coord
      rw [coordinateValue]
      exact (sv.contDiffAt (op.mem_nhds hy.1)).contMDiffAt
    have sqLift : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (q ∘ extChartAt I α) x := by
      apply ContMDiffAt.comp x _ coord
      rw [coordinateValue]
      exact (sq.contDiffAt (ot.mem_nhds hy)).contMDiffAt
    have germ : (q ∘ extChartAt I α) =ᶠ[𝓝 x]
        (fun m => f (extChartAt I α m) - v (extChartAt I α m)) := by
      have tend : Tendsto (extChartAt I α) (𝓝 x) (𝓝 y) := by
        have hc : Tendsto (extChartAt I α) (𝓝 x)
            (𝓝 (extChartAt I α x)) := coord.continuousAt
        rwa [coordinateValue] at hc
      filter_upwards [tend.eventually (ot.mem_nhds hy)] with z hz
      exact equal hz
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g sqLift
      (sfLift.sub svLift) germ,
      laplacian_sub_at_of_contMDiffAt (LeviCivita g) g sfLift svLift,
      sameSource y hy, sub_self]
  obtain ⟨U, w, ou, pu, sub, sw, ew⟩ :=
    exists_smooth_extension_of_bounded_metric_harmonic_and_cubic_tubes
      g α op closedS inside hR tube mq bq sq hq hp
  refine ⟨U, fun y => v y + w y, ou, pu, sub, (sv.mono sub).add sw, ?_⟩
  intro y hy
  have hqv := equal (show y ∈ T from ⟨sub hy.1, hy.2⟩)
  have hw := ew hy
  change q y = f y - v y at hqv
  dsimp only
  linarith only [hqv, hw]

end RicciFlow.VolumeDichotomy.Closing
