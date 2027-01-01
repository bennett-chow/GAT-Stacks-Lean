/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentThreeSplit
import RicciFlow.Analysis.Heat.Evolving.KernelScaling

/-! # Physical normalization of the two explicit unit geometric inputs -/
noncomputable section
open DifferentialGeometry.Geometry.Curvature
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N]

/-- Actual strong splitting, normalized staticity, entropy and radius all
use the same physical rescaling and the same kernel. No new geometric
conclusion is inferred from scale invariance alone. -/
theorem closedPast_physical_twoBranch_radius
    [NeZero (Module.finrank ℝ E)]
    {A η : ℝ} (H : ClosedPastUnitTwoBranchRadius E N A η) (hη : η ∈ Ioo (0 : ℝ) 1)
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) (hD : D.carrier.OrdConnected)
    (hreg : interior D.carrier ⊆ D.regular) {K : KernelFunction N} {a T u : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hwindow : Icc (splittingStart T η u) T ⊆ D.carrier)
    (ha : a ≤ splittingStart T η u) (hT : T ∈ D.carrier) (hu : 0 < u) (p : N)
    (hN : -A ≤ pointedNashEntropy S.base.metric K (T - u ^ 2) T p)
    (halt : IsStronglySplit S.base.metric K T η u p 3 ∨
      (IsStronglySplit S.base.metric K T η u p 1 ∧
        IsScaleNormalizedAlmostStatic S K T η u p)) :
    ENNReal.ofReal ((η / 2) * u) ≤ curvatureRadius S p T := by
  let c := (u ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hu)
  let S' := parabolicSolution S T c hc hT
  let K' := rescaledKernel (Module.finrank ℝ E) K c T
  have hmetric : S'.base.metric = rescaledMetricFamily S.base.metric c hc T := rfl
  have hcu : c * u ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hu).ne'
  have hscale : Real.sqrt c * u = 1 := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hu.le, inv_mul_cancel₀ hu.ne']
  have haT : a < T := ha.trans_lt
    ((splitting_time_order (T := T) hη.1 hη.2 hu).1.trans
      (splitting_time_order (T := T) hη.1 hη.2 hu).2)
  have hK' : IsEvolvingHeatKernel S'.base.metric (c * (a - T)) 0 K' := by
    rw [hmetric]
    simpa only [sub_self, mul_zero] using hK.rescaled haT hg hc T
  have ha' : c * (a - T) ≤ splittingStart 0 η 1 := by
    have hb := splittingStart_rescaled hc T T η u
    rw [sub_self, mul_zero, hscale] at hb
    rw [hb]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ha T) hc.le
  have hN' : -A ≤ pointedNashEntropy S'.base.metric K' (0 - 1) 0 p := by
    rw [hmetric]
    have has : a ≤ T - u ^ 2 := by
      have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη.2.le
      have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg u)
      dsimp only [splittingStart] at ha
      nlinarith
    have he := pointedNashEntropy_parabolic_rescale hK has
      (sub_lt_self T (sq_pos_of_pos hu)) le_rfl c hc T p
    have hs : c * (T - u ^ 2 - T) = -1 := by nlinarith only [hcu]
    rw [hs, sub_self, mul_zero] at he
    simpa only [zero_sub] using hN.trans_eq he.symm
  have halt' : IsStronglySplit S'.base.metric K' 0 η 1 p 3 ∨
      (IsStronglySplit S'.base.metric K' 0 η 1 p 1 ∧ IsAlmostStatic S' K' 0 η 1 p) := by
    rcases halt with h3 | ⟨h1, hstatic⟩
    · left
      rw [hmetric]
      simpa only [sub_self, mul_zero, hscale] using h3.rescaled hc T hη hu
    · right
      refine ⟨?_, ?_⟩
      · rw [hmetric]
        simpa only [sub_self, mul_zero, hscale] using h1.rescaled hc T hη hu
      · apply (isScaleNormalizedAlmostStatic_one_iff S' K' 0 η p).mp
        simpa only [sub_self, mul_zero, hscale] using hstatic.rescaled hc T hT
  have hwindow' : Icc (splittingStart 0 η 1) 0 ⊆ (parabolicInterval D T c hT).carrier := by
    apply parabolicInterval_Icc_subset_carrier T c hc hT
    have he := splittingStart_rescaled hc T T η u
    rw [sub_self, mul_zero, hscale] at he
    have hstart : T + splittingStart 0 η 1 / c = splittingStart T η u := by
      rw [he, mul_div_cancel_left₀ _ hc.ne']
      ring
    rw [hstart, zero_div, add_zero]
    exact hwindow
  have hb := H S' (parabolicSolution_isSolutionOn S hS T c hc hT)
    (parabolicInterval_ordConnected hD T c hc hT)
    (parabolicInterval_interior_subset_regular hreg T c hc hT) K' (c * (a - T)) 0 p
    hwindow' ha' hK' hN' halt'
  exact (closedPast_curvatureRadius_normalized_lower_iff S hT hu p).mp hb

end RicciFlow.VolumeDichotomy
