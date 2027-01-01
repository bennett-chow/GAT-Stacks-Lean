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

/-! # Actual intrinsic Hessian time derivative for heat under Ricci flow -/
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

/-- The actual Hessian of a heat solution has its full connection-variation
term under Ricci flow. This untraced identity is local in time and space and
assumes no bound on the solution or its derivatives. -/
theorem heat_hessian_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun r => hessFun (g r) (u r) x v w)
      (hessFun (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x v w -
        mvfderiv (I := I) (u t) x (leviCivitaVariation g t x w v)) t := by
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
  have hs (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hr, mem_univ y⟩)
  let F : ℝ → M → ℝ := fun r => if r ∈ Ioo a b then u r else fun _ => 0
  have hFeq : F =ᶠ[𝓝 t] u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    simp only [F, ite_eq_left hr]
  have hFs (r : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F r) := by
    by_cases hr : r ∈ Ioo a b
    · simpa only [F, ite_eq_left hr] using hs r hr
    · simp only [F, ite_eq_right hr]
      exact contMDiff_const
  have hFj (y : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (t, y) := by
    have hh := hu.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, y) ∈ Ioo a b ×ˢ univ from
        ⟨ht, mem_univ y⟩))
    apply hh.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst : ContinuousAt (fun p : ℝ × M => p.1)
      (t, y)).eventually hFeq] with p hp
    exact congrFun hp p.2
  let ft := laplacian (LeviCivita (g t)) (g t) (u t)
  have hft : ContMDiff I 𝓘(ℝ, ℝ) ∞ ft := contMDiff_laplacian_leviCivita (g t) (hs t ht)
  have hFd (y : M) : HasDerivAt (fun r => F r y) (ft y) t :=
    (heq t ht y).congr_of_eventuallyEq (hFeq.mono fun r hr => congrFun hr y)
  let h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2 :=
    (-2 : ℝ) • metricRicci (g t)
  have hd (y : M) (V W : TangentSpace I y) :
      HasDerivAt (fun r => (g r).inner y V W) (h y (vec2 V W)) t := hg y V W
  have hmain := hessianSec_leviCivita_hasDerivAt g h t hd hgs F hFs ft hft hFj hFd x (vec2 v w)
  have hrep (q : SmoothRiemannianMetric I M) (f : M → ℝ)
      (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
      hessianSec (LeviCivita q) (leviCivita_contMDiffCovariantDerivativeLocally q)
        f hf x (vec2 v w) = hessFun q f x v w := by
    rw [hessSec_inner_cov (LeviCivita q)
      (leviCivita_contMDiffCovariantDerivativeLocally q) q
      (leviCivitaConnectionOfMetric_isMetricCompatible q) f hf x v w,
      hessFun_eq_cov_grad q hf x v w]
    rfl
  have hcorrection : (bilinearCovectorComp (leviCivitaVariation g t x)
      (duSec (F t) (hFs t) x)) (vec2 v w) =
      mvfderiv (I := I) (F t) x (leviCivitaVariation g t x w v) := by
    rw [← Tensor0SSpace.eval_eq, bilinearCovectorComp_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) (F t) x _
  change HasDerivAt _
    (hessianSec (LeviCivita (g t)) (leviCivita_contMDiffCovariantDerivativeLocally (g t))
      ft hft x (vec2 v w) -
      (bilinearCovectorComp (leviCivitaVariation g t x) (duSec (F t) (hFs t) x)) (vec2 v w)) t
    at hmain
  rw [hrep, hcorrection] at hmain
  have he : (fun r => hessFun (g r) (u r) x v w) =ᶠ[𝓝 t]
      (fun r => hessianSec (LeviCivita (g r))
        (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (F r) (hFs r) x (vec2 v w)) := by
    filter_upwards [hFeq] with r hr
    rw [hrep, hr]
  simpa only [F, ite_eq_left ht, ft] using hmain.congr_of_eventuallyEq he

end RicciFlow.Geometry.Operator
