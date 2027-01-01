/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelSliceRebase
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal

/-! # Actual ordinary coordinates of a native closed-source regular chart

The coordinate map is the native support inclusion, rather than a newly
chosen identification of the source slice. No convergence or density input
is used to construct it.
-/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
  (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
  (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart)
  (t : φ.times) (ht : (t : ℝ) < h)

/-- The literal ordinary-manifold coordinate map of the native regular chart. -/
def closedActualSliceCoordinates : φ.Carrier → N := fun y =>
  (RiemannianSlice.ofManifold (g t)).symm
    (closedPoleFullSliceIsometry hh n g hg p ⟨t,φ.times_subset t.2⟩ ht (φ.slice t y))

@[simp] theorem closedActualSliceCoordinates_eq_val (y : φ.Carrier) :
    closedActualSliceCoordinates hh n g hg p φ t ht y = (φ.slice t y).val := rfl

/-- The coordinate map retains every actual local distance equality in the
native regular-chart data, independently of the chart dimension. -/
theorem closedActualSliceCoordinates_local_isometry (y : φ.Carrier) :
    ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (g t)
        (closedActualSliceCoordinates hh n g hg p φ t ht a)
        (closedActualSliceCoordinates hh n g hg p φ t ht b) =
        riemannianEDistOf (φ.metric t) a b := by
  obtain ⟨U,hU,hd⟩ := φ.localIsometry t y
  refine ⟨U,hU,fun a ha b hb => ?_⟩
  exact hd a ha b hb

/-- A dimension match turns the actual coordinates into a smooth local
Riemannian isometry. Positivity is derived from the closed source dimension. -/
theorem closedActualSliceCoordinates_smooth_metric
    (hdim : φ.dim = Module.finrank ℝ E) :
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ, E) ∞ (closedActualSliceCoordinates hh n g hg p φ t ht) ∧
      ∀ y, ∀ v w : TangentSpace (𝓡 φ.dim) y,
        (g t).inner (closedActualSliceCoordinates hh n g hg p φ t ht y)
          (mfderiv (𝓡 φ.dim) 𝓘(ℝ, E) (closedActualSliceCoordinates hh n g hg p φ t ht) y v)
          (mfderiv (𝓡 φ.dim) 𝓘(ℝ, E) (closedActualSliceCoordinates hh n g hg p φ t ht) y w) =
          (φ.metric t).inner y v w := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin,hdim] using (NeZero.ne (Module.finrank ℝ E))⟩
  have hd := contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
    (φ.metric t) (g t) (U := univ)
    (fun y _ => closedActualSliceCoordinates_local_isometry hh n g hg p φ t ht y)
  exact ⟨contMDiffOn_univ.mp hd.1,fun y => hd.2 y (mem_univ y)⟩

/-- The actual ordinary coordinate map is a local diffeomorphism, rather
than an arbitrary supplied comparison map. -/
theorem closedActualSliceCoordinates_localDiffeomorph
    (hdim : φ.dim = Module.finrank ℝ E) :
    IsLocalDiffeomorphOn (𝓡 φ.dim) 𝓘(ℝ, E) ∞
      (closedActualSliceCoordinates hh n g hg p φ t ht) univ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin,hdim] using (NeZero.ne (Module.finrank ℝ E))⟩
  exact isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (φ.metric t) (g t)
    (by simpa only [finrank_euclideanSpace_fin] using hdim) isOpen_univ
    (fun y _ => closedActualSliceCoordinates_local_isometry hh n g hg p φ t ht y)

end RicciFlow.VolumeDichotomy
