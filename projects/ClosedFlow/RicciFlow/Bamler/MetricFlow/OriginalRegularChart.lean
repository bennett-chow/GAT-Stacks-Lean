/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.SlabLaw
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.RegularPartSmoothFlow
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Original Ricci flows and curvature radii produce the actual regular chart

The chart belongs to the original `metricFlowOfRicciFlowOn`, with its given full
kernel. A strict lower bound on the actual extended curvature radius supplies
curvature on the admitted two-sided window. The volume hypothesis remains the
original Riemannian ball-volume lower bound; deriving it from entropy is separate.
This is an input to Bamler III `Cl_rrm_RRstar_conv` and `Lem_tdrrm`, not the full
limit curvature-scale theorem or its infinite-scale conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

namespace Bamler.SmoothFlow
universe u
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The identity regular chart of the full original metric flow, retaining its
original interval Ricci law and its given full heat kernel. -/
def regularChartOfRicciFlowOn (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) :
    (metricFlowOfRicciFlowOn hJ hflow hK).RegularChart :=
  evolvingRegularChart hJ hJl (hflow.toSlabRicciFlow hJ)
    (fun c hc d hd hcd =>
      (metricFamilyLocallySmoothOn_of_locallySmoothOn (a := c) (b := d) hflow.metric_local_extension
        (hJ.out hc hd)).metricFamilySmoothOn hcd)
    (forall_isEvolvingHeatKernel_of_lt fun c hc d hd hcd => hK c d hcd (hJ.out hc hd))
    (RicciFlow.Geometry.isSuperRicciFlowOn_of_hasDerivWithinAt_eq fun t ht x v =>
      (hflow.equation t (interior_subset ht) x v v).mono interior_subset)

/-- The original points and times are unchanged by the regular-chart map. -/
@[simp] theorem regularChartOfRicciFlowOn_toSpaceTime (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (p : M × J) :
    (regularChartOfRicciFlowOn hJ hJl hflow hK).toSpaceTime p = ⟨p.2,p.1⟩ := rfl

/-- Every point of the full original metric flow is regular, including any admitted
terminal face; the time set only needs to have an earlier time at each point. -/
theorem regularPart_metricFlowOfRicciFlowOn_eq_univ (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) :
    (metricFlowOfRicciFlowOn hJ hflow hK).regularPart = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨regularChartOfRicciFlowOn hJ hJl hflow hK,
    self_mem_nhdsWithin, (x.point,x.time), rfl⟩

/-- The actual curvature radius produces the original chart bounds at every
smaller positive radius, including when that extended curvature radius is infinite.
Compactness supplies relative compactness of the actual original ball. -/
theorem regularChartOfRicciFlowOn_bounds_of_lt_curvatureRadius
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : OrdConnected D.carrier) (hDl : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    (x : M) {t ρ α : ℝ} (hρ : 0 < ρ)
    (hradius : ENNReal.ofReal ρ < curvatureRadius S x t)
    (hwindow : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ D.carrier)
    (hvolume : ENNReal.ofReal α ≤ riemannianVolumeMeasure (𝓡 n) M (S.base.metric t)
      (riemannianBallOf (S.base.metric t) x (ρ / 2))) :
    let φ := regularChartOfRicciFlowOn hD hDl hflow hK
    (φ.toChartFlow x t).Bounds ρ α ∧ Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ φ.openTimes := by
  dsimp only
  constructor
  · refine ⟨(hflow.toSlabRicciFlow hD).mono hwindow, ?_, ?_, hvolume⟩
    · change IsCompact (closure (riemannianBallOf (S.base.metric t) x ρ))
      exact isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
    · intro s hs y hy
      change s ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2) at hs
      change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 4
        (S.base.rm04 s y)) ≤ (ρ ^ 2)⁻¹
      have hb := isCurvatureRadius_of_lt S hρ hradius
      simpa only [inv_pow] using hb.2 s (hwindow hs)
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) y hy
  · intro s hs
    exact ⟨hwindow hs, self_mem_nhdsWithin⟩

end Bamler.SmoothFlow
