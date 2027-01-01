import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.Coordinates
import DifferentialGeometry.Geometry.Metric.Distance.Differential

/-! Local Myers–Steenrod for the intrinsic distances of smooth Riemannian metrics. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Euc n) M] [ChartedSpace (Euc n) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [T2Space (TangentBundle (𝓡 n) N)] [ConnectedSpace N] [NeZero (Module.finrank ℝ (Euc n))]

/-- If an open partial homeomorphism locally preserves the smooth intrinsic distances
of two manifolds, then it is smooth at the center. Neither metric need be complete. -/
theorem contMDiffAt_of_local_riemannianEDistOf_eq (g : SmoothRiemannianMetric (𝓡 n) M)
    (h : SmoothRiemannianMetric (𝓡 n) N) (e : OpenPartialHomeomorph M N) {p : M}
    (hp : p ∈ e.source) {V : Set M} (hV : V ∈ 𝓝 p)
    (hd : ∀ x ∈ V, ∀ y ∈ V, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ e p := by
  obtain ⟨D, hD, hpD, hs⟩ := exists_open_smooth_halfSquaredEDistOf g p
  obtain ⟨a, ha, P, hpP, hP⟩ := exists_distance_landmark_chart h (e p)
    (e.image_mem_nhds hp (inter_mem hV (hD.mem_nhds hpD)))
  choose b hb he using ha
  have htuple := HorizontalLift.contMDiffOn_euclideanTuple (I := 𝓡 n)
    (fun i => hs (b i) (hb i).2)
  have hpQ : ∀ᶠ x in 𝓝 p, e x ∈ P.source :=
    (e.continuousAt hp).tendsto.eventually (P.open_source.mem_nhds hpP)
  have hPe : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => P (e x)) p := by
    apply (htuple.contMDiffAt (hD.mem_nhds hpD)).congr_of_eventuallyEq
    filter_upwards [hpQ, hV] with x hx hy
    rw [← hP hx]
    apply PiLp.ext
    intro i
    change halfSquaredEDistOf h (a i) (e x) = halfSquaredEDistOf g (b i) x
    rw [← he i, halfSquaredEDistOf, halfSquaredEDistOf, hd x hy (b i) (hb i).1]
  have hinv := P.symm.contMDiffOn_toFun.contMDiffAt (P.open_target.mem_nhds (P.map_source hpP))
  apply (hinv.comp p hPe).congr_of_eventuallyEq
  filter_upwards [hpQ] with x hx
  exact (P.left_inv hx).symm

/-- The smoothness obtained from local distance preservation automatically identifies
the full Riemannian inner product by the intrinsic first-order distance formula. -/
theorem inner_mfderiv_of_local_riemannianEDistOf_eq [T2Space (TangentBundle (𝓡 n) M)]
    (g : SmoothRiemannianMetric (𝓡 n) M) (h : SmoothRiemannianMetric (𝓡 n) N)
    (e : OpenPartialHomeomorph M N) {p : M} (hp : p ∈ e.source) {V : Set M} (hV : V ∈ 𝓝 p)
    (hd : ∀ x ∈ V, ∀ y ∈ V, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y)
    (v w : TangentSpace (𝓡 n) p) :
    h.inner (e p) (mfderiv (𝓡 n) (𝓡 n) e p v) (mfderiv (𝓡 n) (𝓡 n) e p w) = g.inner p v w := by
  have hc := (contMDiffAt_of_local_riemannianEDistOf_eq g h e hp hV hd).mdifferentiableAt (by simp)
  apply (inner_mfderiv_eq_mul_of_eventually_riemannian_distance_eq g h e p 1 hc ?_ v w).trans
  · simp
  · filter_upwards [hV] with x hx
    rw [hd x hx p (mem_of_mem_nhds hV), one_mul]

end DifferentialGeometry.Geometry.Riemannian
