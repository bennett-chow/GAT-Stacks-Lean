/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartMeasure
import RicciFlow.Geometry.Manifold.IsolatedPoints

/-! # A nonempty actual closed-flow chart cannot have dimension zero -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.MetricFlow Bamler.MetricFlowPair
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
include ht

/-- Native charts allow dimension zero in general. A chart containing an
actual point on a strict interior ordinary closed-flow slice does not. -/
theorem closedActualSliceChart_dim_ne_zero
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) (y : φ.Carrier) : φ.dim ≠ 0 := by
  intro hz
  have hmap := closedActualSliceCoordinates_openEmbedding hh n g hg p φ t ht hinterior
  have hopen := hmap.isOpenMap _ (isOpen_singleton_of_eq_zero hz y)
  rw [image_singleton] at hopen
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (NeZero.pos _)
  let q := closedActualSliceCoordinates hh n g hg p φ t ht y
  let e := chartAt E q
  have he := e.isOpen_image_of_subset_source hopen
    (singleton_subset_iff.2 (mem_chart_source E q))
  rw [image_singleton] at he
  exact not_isOpen_singleton (e q) he

/-- Openness of the native slice chart supplies the reverse local isometry,
so its dimension equals the ordinary flow dimension. No dimension match is
assumed. The supplied chart point excludes an empty chart. -/
theorem closedActualSliceChart_dim_eq
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) (y : φ.Carrier) :
    φ.dim = Module.finrank ℝ E := by
  classical
  let : Nonempty φ.Carrier := ⟨y⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using
      closedActualSliceChart_dim_ne_zero hh n g hg p φ t ht hinterior y⟩
  let f := closedActualSliceCoordinates hh n g hg p φ t ht
  have hf := closedActualSliceCoordinates_openEmbedding hh n g hg p φ t ht hinterior
  obtain ⟨V,hV,hd⟩ := closedActualSliceCoordinates_local_isometry hh n g hg p φ t ht y
  have hle := finrank_le_of_riemannianEDistOf_eq (φ.metric t) (g t) hV hd
  obtain ⟨W,hWV,hWo,hyW⟩ := mem_nhds_iff.mp hV
  have hW : f '' W ∈ 𝓝 (f y) :=
    (hf.isOpenMap W hWo).mem_nhds (mem_image_of_mem f hyW)
  have hleft : Function.LeftInverse (Function.invFun f) f :=
    Function.leftInverse_invFun hf.injective
  have hinv : ∀ a ∈ f '' W, ∀ b ∈ f '' W,
      riemannianEDistOf (φ.metric t) (Function.invFun f a) (Function.invFun f b) =
        riemannianEDistOf (g t) a b := by
    rintro a ⟨a,ha,rfl⟩ b ⟨b,hb,rfl⟩
    rw [hleft a,hleft b]
    exact (hd a (hWV ha) b (hWV hb)).symm
  have hge := finrank_le_of_riemannianEDistOf_eq (g t) (φ.metric t) hW hinv
  simpa only [finrank_euclideanSpace_fin] using le_antisymm hle hge

end RicciFlow.VolumeDichotomy
