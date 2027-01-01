/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Geometry.RicciFlow

/-! # A caloric function with constant gradient energy on a regular Ricci-flow chart -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The full evolving Bochner identity forces every Hessian component of a
smooth caloric local phase to vanish if its gradient energy is constant on
the space-time chart. No completeness or curvature sign enters. -/
theorem hessFun_eq_zero_of_caloric_constant_energy {J U : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : IsRicciFlowOn g J)
    (hU : IsOpen U) (hUJ : U ⊆ interior J) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hheat : ∀ t ∈ U, ∀ y, HasDerivAt (fun r => f r y)
      (laplacian (metricCov (g t)) (g t) (f t) y) t)
    {K : ℝ} (he : ∀ t ∈ U, ∀ y, normGradSqFun (g t) (f t) y = K)
    {t : ℝ} (ht : t ∈ U) (x : M) (v w : TangentSpace I x) :
    hessFun (g t) (f t) x v w = 0 := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
    intro y
    exact (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ y⟩)).comp y
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hh := heat_norm_gradient_evolution_ricci hU ht g (hf.of_le (by simp)) hs x
    (fun v w => by
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hg.hasDerivAt (hUJ ht) x v w)
    (hheat t ht)
  change deriv (fun r => normGradSqFun (g r) (f r) x) t -
    laplacian _ _ (normGradSqFun (g t) (f t)) x = _ at hh
  have hs' : normGradSqFun (g t) (f t) = fun _ => K := funext (he t ht)
  have ht' : (fun r => normGradSqFun (g r) (f r) x) =ᶠ[𝓝 t] fun _ => K :=
    Filter.mem_of_superset (hU.mem_nhds ht) fun r hr => he r hr x
  rw [ht'.deriv_eq, deriv_const, hs', laplacian_const, hessianSec_eq_hessTensorAt] at hh
  have hz := (normSq0S_eq_zero_iff (g t) x 2 (hessTensorAt (g t) (f t) x)).mp (by linarith)
  exact (hessTensorAt_apply (g t) (f t) x v w).symm.trans
    (congrArg (fun A => A (vec2 v w)) hz)

end BryantBlueprint.SphericalEnd
