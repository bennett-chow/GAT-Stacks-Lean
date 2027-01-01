/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSectionalProduct
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-! # Curvature convergence on arbitrary moving bivectors -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- On a fixed finite dimensional fiber, convergence on fixed tuples passes
to convergent moving tuples. No orthogonality or curvature sign is needed. -/
theorem moving_multilinear_apply_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (T₀ : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (hT : ∀ z, Tendsto (fun n => T n z) atTop (𝓝 (T₀ z)))
    {v : ℕ → Fin r → V} {v₀ : Fin r → V} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => T n (v n)) atTop (𝓝 (T₀ v₀)) := by
  classical
  let B := Module.finBasis ℝ V
  have expand (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) (z : Fin r → V) :
      A z = ∑ i : Fin r → Fin (Module.finrank ℝ V), (∏ a, B.repr (z a) (i a))*A (B ∘ i) := by
    calc
      A z = A.toMultilinearMap (fun k => ∑ j, B.repr (z k) j • B j) := by
        simp only [B.sum_repr]; rfl
      _ = _ := by
        rw [MultilinearMap.map_sum]
        exact Finset.sum_congr rfl (fun _ _ => A.toMultilinearMap.map_smul_univ _ _)
  rw [show (fun n => T n (v n)) = _ from funext (fun n => expand (T n) (v n)),
    expand T₀ v₀]
  exact tendsto_finsetSum _ (fun i _ => (tendsto_finsetProd _ fun k _ =>
    (((continuous_apply (i k)).comp B.continuous_coe_repr).tendsto _).comp
      (tendsto_pi_nhds.mp hv k)).mul (hT _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- C² convergence and converging finitely many tangent vectors give convergence
of the intrinsic algebraic curvature quadratic form evaluated on their bivector. -/
theorem moving_curvature_quadratic_tendsto
    {g : ℕ → SmoothRiemannianMetric I M} {G R : SmoothRiemannianMetric I M}
    {x : M} (hc : MetricCPConvergenceOn {x} 2 g G R)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {r : ℕ} (a : Fin r → ℝ)
    (v w : ℕ → Fin r → TangentSpace I x) (v₀ w₀ : Fin r → TangentSpace I x)
    (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (g (k n)) x) a (v n) (w n)) atTop
      (𝓝 (algebraicCurvatureOperatorQuadraticEval
        (metricAlgebraicCurvatureTensorAt G x) a v₀ w₀)) := by
  have hR (z : Fin 4 → TangentSpace I x) : Tendsto (fun n => metricRm04At (g (k n)) x z)
      atTop (𝓝 (metricRm04At G x z)) := by
    have hz : z = vec4 (z 0) (z 1) (z 2) (z 3) := by ext i; fin_cases i <;> rfl
    have h := (hc.tendsto_metricRm04StandardAt isCompact_singleton (mem_singleton x)
      (z 0) (z 1) (z 2) (z 3)).comp hk
    change Tendsto (fun n => metricRm04At (g (k n)) x (vec4 (z 0) (z 1) (z 2) (z 3))) atTop
      (𝓝 (metricRm04At G x (vec4 (z 0) (z 1) (z 2) (z 3)))) at h
    simpa only [← hz] using h
  apply tendsto_finsetSum _
  intro i _
  apply tendsto_finsetSum _
  intro j _
  apply Tendsto.const_mul
  apply moving_multilinear_apply_tendsto (fun n => metricRm04At (g (k n)) x)
    (metricRm04At G x) hR
  apply tendsto_pi_nhds.mpr
  intro d
  fin_cases d <;> first | exact tendsto_pi_nhds.mp hv _ | exact tendsto_pi_nhds.mp hw _

end RicciFlow.VolumeDichotomy
