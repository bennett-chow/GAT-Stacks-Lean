/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Metric.Family.Extension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
/-!
# DefectBound

Uniform actual super-Ricci defect bound on a compact metric slab.
Coefficient extensions are used only to prove bounds on the original metric;
no heat equation or metric evolution is extended.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A fixed locally smooth compact metric slab has one finite bound for its
actual super-Ricci defect. The constant is independent of a heat solution. -/
theorem MetricFamilyLocallySmoothOn.exists_metricDefect_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      |deriv (fun q => (g q).inner y V V) r + 2*ricciTensor (g r) y V V| ≤
        C * (g r).inner y V V := by
  obtain ⟨ε,hε,G,hG,hEq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab.le g hg
  let D := RealTimeInterval.openInterval (a-ε) (b+ε) a ⟨by linarith,by linarith⟩
  have hGS : MetricFamilySmoothOn D G := metricFamilySmoothOn_of_contMDiffOn D G hG
  have hreg : Icc a b ⊆ D.regular := fun r hr => ⟨by linarith [hr.1],
    by linarith [hr.2]⟩
  obtain ⟨C₁,hC₁,hb₁⟩ := hGS.exists_inner_time_deriv_bound isCompact_Icc hreg
  have hGc := hG.mono (prod_mono hreg (Subset.refl univ))
  have hRic := DifferentialGeometry.PDE.RicciFlow.ricciCont_of_joint G (Icc a b)
    (uniqueDiffOn_Icc hab) (fun α i j => chartGramMatrix_joint_contMDiffOn G (Icc a b) hGc α i j)
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_tensor_quadratic_bound_on_compact G
    (fun r y => metricRicciAt (G r) y) isCompact_Icc isCompact_univ
    (hGS.metricTensor_cont.mono hreg) hRic
  refine ⟨C₁+2*C₂,by positivity,fun r hr y V => ?_⟩
  have hrr : r ∈ Icc a b := ⟨hr.1.le,hr.2.le⟩
  have hevent : (fun q => (G q).inner y V V) =ᶠ[𝓝 r]
      (fun q => (g q).inner y V V) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
    rw [hEq q ⟨hq.1.le,hq.2.le⟩]
  have hd : deriv (fun q => (g q).inner y V V) r =
      deriv (fun q => (G q).inner y) r V V := by
    rw [← hevent.deriv_eq]
    exact (hGS.hasDerivAt_inner (hreg hrr) y V V).deriv
  have h₁ := hb₁ r hrr y V
  rw [← hd,hEq r hrr] at h₁
  have h₂ := hb₂ r hrr y (mem_univ y) V
  have hvec : (fun _ : Fin 2 => V) = vec2 V V := by
    funext i
    fin_cases i <;> rfl
  change |metricRicciAt (G r) y (fun _ => V)| ≤ C₂ * (G r).inner y V V at h₂
  rw [hvec] at h₂
  rw [metricRicciAt_apply_eq_ricciTensor,hEq r hrr] at h₂
  calc
    |deriv (fun q => (g q).inner y V V) r + 2*ricciTensor (g r) y V V| ≤
        |deriv (fun q => (g q).inner y V V) r| + 2*|ricciTensor (g r) y V V| := by
      simpa only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        abs_add_le (deriv (fun q => (g q).inner y V V) r) (2*ricciTensor (g r) y V V)
    _ ≤ (C₁+2*C₂) * (g r).inner y V V := by nlinarith
end RicciFlow.Analysis.Heat.Evolving
