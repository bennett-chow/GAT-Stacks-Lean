/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Operator.Hessian.TimeDerivative
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual Ricci-flow connection variation in intrinsic form -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The actual Levi-Civita time variation is the three intrinsic Ricci
covariant-derivative terms from the differentiated Koszul identity. -/
theorem ricci_flow_connection_variation_inner
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (ht : t ∈ Ioo a b) (x : M) (v w z : TangentSpace I x) :
    (g t).inner x (leviCivitaVariation g t x w v) z =
      -metricNablaRic (g t) x (vec3 v w z) - metricNablaRic (g t) x (vec3 w v z) +
        metricNablaRic (g t) x (vec3 z v w) := by
  classical
  have hab : a < b := ht.1.trans ht.2
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have htr : t ∈ (RealTimeInterval.closed a b hab.le).regular := ht
  have hgs (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, y) := by
    exact (hS.smoothMetric.pairSmoothAt
      ((RealTimeInterval.closed a b hab.le).regular_isOpen.mem_nhds htr) ![Y, Z]).of_le
        (by simp)
  have hg (y : M) (v w : TangentSpace I y) :
      HasDerivAt (fun r => (g r).inner y v w)
        (-2 * metricRicci (g t) y (vec2 v w)) t := by
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
    exact (hflow.equation t ⟨ht.1.le, ht.2.le⟩ y v w).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  let h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2 :=
    (-2 : ℝ) • metricRicci (g t)
  have hd (y : M) (V W : TangentSpace I y) :
      HasDerivAt (fun r => (g r).inner y V W) (h y (vec2 V W)) t := hg y V W
  have hk := leviCivita_variation_koszul g h t hd hgs x v w z
  have hslots (v w z : TangentSpace I x) : Fin.cons v (vec2 w z) = vec3 v w z := by
    funext i
    fin_cases i <;> rfl
  simp only [h, totalNabla0SFun_smul, Tensor0SSpace.smul_apply, smul_eq_mul, hslots] at hk
  change 2 * (g t).inner x (leviCivitaVariation g t x w v) z =
    -2 * metricNablaRic (g t) x (vec3 v w z) +
    -2 * metricNablaRic (g t) x (vec3 w v z) -
    -2 * metricNablaRic (g t) x (vec3 z v w) at hk
  linarith

end RicciFlow.Geometry.Operator
