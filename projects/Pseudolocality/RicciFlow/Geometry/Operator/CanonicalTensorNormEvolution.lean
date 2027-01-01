/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci

/-! # Actual canonical covariant tensor norm evolution under Ricci flow -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- Exact norm evolution for an actual smooth tensor family under Ricci flow.
All spatial derivatives are canonical. The only tensor time input is its actual
pointwise derivative; no Bochner formula or norm evolution is assumed. -/
theorem canonical_tensor_norm_ricci_flow_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (ht : t ∈ Ioo a b) {s n : ℕ}
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (x : M) (Adot : Tensor0SSpace (𝕜 := ℝ) (I := I) s x)
    (hAt : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r => A r x v) (Adot v) t)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    let L := (ricciEndAt (g t) (metricRicciAt (g t) x)).toContinuousLinearMap
    let P := Adot - roughLap0SField (g t) (A t) x +
      covariantEndomorphismAction0S (A t x) L
    ∃ d : ℝ,
      HasDerivAt (fun r => normSq0S (g r) x s (A r x)) d t ∧
      d - laplacian (metricCov (g t)) (g t)
          (fun y => normSq0S (g t) y s (A t y)) x =
        2 * inner0S (g t) x s P (A t x) -
        2 * ∑ e : Fin n, normSq0S (g t) x s
          (tensor0SCurry s x (metricNabla0S (g t) (A t) x) (basis e)) := by
  classical
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun r => metricCov (g r)
      metricCompatible := fun r => leviCivitaConnectionOfMetric_isMetricCompatible (g r) }
  let Q := metricRicciAt (g t) x
  let L := (ricciEndAt (g t) Q).toContinuousLinearMap
  let D1 := metricNabla0S (g t) (A t)
  let D2 := metricNabla0S (g t) D1
  have hs (v w : TangentSpace I x) :
      (fun i : Fin 2 => if i = 0 then v else w) = vec2 v w := by
    funext i
    fin_cases i <;> simp [vec2]
  have hQ (v w : TangentSpace I x) :
      Q (fun i : Fin 2 => if i = 0 then v else w) =
        Q (fun i : Fin 2 => if i = 0 then w else v) := by
    simpa only [hs] using metricRicciAt_symm (g t) x v w
  have hL (v w : TangentSpace I x) : (G.metric t).inner x (L v) w =
      Q (fun i : Fin 2 => if i = 0 then v else w) := by
    simpa only [hs, G, L, LinearMap.coe_toContinuousLinearMap'] using
      ricciEnd_inner (g t) Q v w
  have hg (v w : TangentSpace I x) :
      HasDerivAt (fun r => (G.metric r).inner x v w) (-2 * Q (vec2 v w)) t := by
    change HasDerivAt (fun r => (g r).inner x v w)
      (-2 * metricRicciAt (g t) x (vec2 v w)) t
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact (hflow.equation t ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have h1 : TotalNabla0SRealizes (𝕜 := ℝ) (I := I) s
      (G.connection t) (A t) D1 :=
    totalNabla0S_realizes s (metricCov (g t)) (A t)
      (totalNabla0S_regularity s (metricCov (g t)) (metricCov_smooth (g t)) (A t))
  have h2 : TotalNabla0SRealizes (𝕜 := ℝ) (I := I) (s + 1)
      (G.connection t) D1 D2 :=
    totalNabla0S_realizes (s + 1) (metricCov (g t)) D1
      (totalNabla0S_regularity (s + 1) (metricCov (g t)) (metricCov_smooth (g t)) D1)
  have htrace : metricTrace0S2TensorInBasis basis (identityInvMetric (Idx := Fin n))
      (D2 x) = roughLap0SField (g t) (A t) x := by
    rw [roughLap0SField_apply]
    ext tail
    rw [roughLap0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (g t) basis
        (identityInvMetric (Idx := Fin n))
        (metricInverseInBasis_identity_of_orthonormal (g t) basis horth),
      metricTrace0S2TensorInBasis_apply]
  obtain ⟨hd, he⟩ := inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
    (G := G) Q L A D1 D2 A D1 D2 Adot Adot hQ hL hg hAt hAt h1 h2 h1 h2
      (metricCov_smooth (g t)) basis horth
  rw [htrace] at he
  let P := Adot - roughLap0SField (g t) (A t) x + covariantEndomorphismAction0S (A t x) L
  have hp : inner0S (g t) x s (A t x) P = inner0S (g t) x s P (A t x) :=
    inner0S_symm (g t) x (A t x) P
  let d := metricVariationPairing0S (g t) x s Q (A t x) (A t x) +
    inner0S (g t) x s Adot (A t x) + inner0S (g t) x s (A t x) Adot
  refine ⟨d, ?_, ?_⟩
  · simpa only [normSq0S_eq_inner, d] using hd
  · change d - laplacianAt G t (fun y => normSq0S (g t) y s (A t y)) x = _
    simp only [normSq0S_eq_inner, d]
    rw [he, hp]
    ring

end RicciFlow.Geometry.Operator
