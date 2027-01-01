/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireLaplacian
import RicciFlow.VolumeDichotomy.RegularityTimeBaireLocal
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMetric
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # A uniform Laplacian bound, with the metric and the frozen slice at independent times -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- For each fixed jet bound the cost is continuous on the closed metric slab. -/
theorem regularityChartLaplacianCost_continuousOn
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d : ℝ}
    (hG : MetricFamilyLocallySmoothOn G c d) (hcd : c < d) (α : M) (m : ℕ) :
    ContinuousOn (fun p : ℝ × E => regularityChartLaplacianCost (G p.1) α m p.2)
      (Icc c d ×ˢ interior (extChartAt 𝓘(ℝ, E) α).target) := by
  classical
  unfold regularityChartLaplacianCost
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply ContinuousOn.mul
  · exact (chartInvGramOnE_contDiffOn_of_contMDiffOn (I := 𝓘(ℝ, E))
      G hG.contMDiffOn α i j).continuousOn.abs
  · apply continuousOn_const.add
    apply continuousOn_finsetSum
    intro k _
    exact ((chartChristoffelOnE_contDiffOn_of_contMDiffOn (I := 𝓘(ℝ, E))
      G hG.contMDiffOn (uniqueDiffOn_Icc hcd) α i j k).continuousOn.abs).mul continuousOn_const

/-- Baire chooses one relatively open patch of the retained time set. The same
constant bounds the Laplacian of any retained slice in all metrics of the slab. -/
theorem exists_closed_time_patch_uniform_laplacian [T2Space M]
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {c d : ℝ}
    (hG : MetricFamilyLocallySmoothOn G c d) (hcd : c < d) (α : M)
    (u : ℝ → E → ℝ) (v : ℝ → M → ℝ)
    {K J : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hJ : IsCompact J)
    (hJK : J ⊆ interior K) (hJchart : J ⊆ interior (extChartAt 𝓘(ℝ, E) α).target)
    {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (ht : ∀ z ∈ K, ContinuousOn (fun t => u t z) S)
    (hu : ∀ t ∈ S, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (hv : ∀ t ∈ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (heq : ∀ t ∈ S, ∀ z ∈ J, scalarOnE (I := 𝓘(ℝ, E)) α (v t) =ᶠ[𝓝 z] u t) :
    ∃ a b L : ℝ, a < b ∧ (S ∩ Ioo a b).Nonempty ∧ 0 ≤ L ∧
      ∀ t ∈ S ∩ Ioo a b, ∀ s ∈ Icc c d, ∀ x ∈ (chartAt E α).source,
      extChartAt 𝓘(ℝ, E) α x ∈ J → |laplacian (LeviCivita (G s)) (G s) (v t) x| ≤ L := by
  obtain ⟨m,a,b,hab,hpatch,hm⟩ := exists_time_interval_uniform_difference_bound
    u hK hconv hS hne ht hu
  have hcont := (regularityChartLaplacianCost_continuousOn hG hcd α m).mono
    (Set.prod_mono (Subset.rfl (s := Icc c d)) hJchart)
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod hJ).exists_bound_of_continuousOn hcont
  refine ⟨a,b,max 0 L,hab,hpatch,le_max_left _ _,?_⟩
  intro t ht' s hs x hx hz
  refine (laplacian_le_regularityChartLaplacianCost (G s) α x hx (hm t ht') (hu t ht'.1)
    (hJK hz) (hv t ht'.1) (heq t ht'.1 _ hz)).trans ?_
  have hb := hL (s,extChartAt 𝓘(ℝ, E) α x) ⟨hs,hz⟩
  exact (le_abs_self _).trans (hb.trans (le_max_right 0 L))

end RicciFlow.VolumeDichotomy
