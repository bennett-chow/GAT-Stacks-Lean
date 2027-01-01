import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.ModelChart
import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.LocalIsometry

/-! The smooth atlas and pointwise metric compatibility of smooth model charts. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Z : Type*} [MetricSpace Z]

@[instance_reducible]
def riemannianModelChartedSpace (A : ∀ p : Z, RiemannianModelChart n p) :
    ChartedSpace (Euc n) Z where
  atlas := range fun p => (A p).chart
  chartAt := fun p => (A p).chart
  mem_chart_source := fun p => (A p).mem_source
  chart_mem_atlas := fun p => mem_range_self p

namespace RiemannianModelChart
variable {p q : Z} (C : RiemannianModelChart n p) (D : RiemannianModelChart n q)

theorem transition_distance :
    let T := C.chart.symm.trans D.chart
    ∀ x ∈ T.source, ∀ y ∈ T.source, riemannianEDistOf D.modelMetric (T x) (T y) =
      riemannianEDistOf C.modelMetric x y := by
  intro T x hx y hy
  have hxy := D.distance (C.chart.symm x) hx.2 (C.chart.symm y) hy.2
  have h' := C.distance (C.chart.symm x) (C.chart.map_target hx.1) (C.chart.symm y)
    (C.chart.map_target hy.1)
  rw [C.chart.right_inv hx.1, C.chart.right_inv hy.1] at h'
  exact hxy.trans h'.symm

variable [NeZero (Module.finrank ℝ (Euc n))]

theorem transition_smooth :
    let T := C.chart.symm.trans D.chart
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ T T.source := by
  intro T x hx
  exact (contMDiffAt_of_local_riemannianEDistOf_eq C.modelMetric D.modelMetric T hx
    (T.open_source.mem_nhds hx) (C.transition_distance D)).contMDiffWithinAt

theorem transition_inner :
    let T := C.chart.symm.trans D.chart
    ∀ x ∈ T.source, ∀ v w : Euc n,
      D.modelMetric.inner (T x) (mfderiv (𝓡 n) (𝓡 n) T x v) (mfderiv (𝓡 n) (𝓡 n) T x w) =
        C.modelMetric.inner x v w := by
  intro T x hx v w
  exact inner_mfderiv_of_local_riemannianEDistOf_eq C.modelMetric D.modelMetric T hx
    (T.open_source.mem_nhds hx) (C.transition_distance D) v w

end RiemannianModelChart

/-- Local smooth metric models with exact pairwise distances give a genuine smooth
manifold structure for the original topology of the metric space. -/
theorem riemannianModelChartedSpace_isManifold [NeZero (Module.finrank ℝ (Euc n))]
    (A : ∀ p : Z, RiemannianModelChart n p) :
    letI := riemannianModelChartedSpace A
    IsManifold (𝓡 n) ∞ Z := by
  let := riemannianModelChartedSpace A
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa [mfld_simps] using contMDiffOn_iff_contDiffOn.mp ((A p).transition_smooth (A q))

end DifferentialGeometry
