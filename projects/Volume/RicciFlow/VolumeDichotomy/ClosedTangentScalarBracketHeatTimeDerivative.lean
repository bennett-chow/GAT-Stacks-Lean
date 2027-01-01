/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.TimeDerivative
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import RicciFlow.Analysis.Heat.Evolving.GradientComparison

/-! # Differentiating a genuine heat test on its original open Ricci-flow band

Only the actual open-band smoothness of the test is used. A zero extension
in the time variable is confined to the proof of the native variation formula;
no endpoint or outside-time regularity of the original test is assumed.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem actual_hessianSec_eq_tensor (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    hessianSec (LeviCivita g) (leviCivita_contMDiffCovariantDerivativeLocally g) f hf x =
      hessTensorAt g f x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    funext i
    fin_cases i <;> rfl
  rw [← hV, hessTensorAt_apply]
  exact hessianSec_metricCov_eq_hessFun g hf x (V 0) (V 1)

/-- The time derivative of the actual Laplacian of a genuine heat test is
Delta(Delta u)+2 Ric:Hess u, on its original open band. -/
theorem closedTangent_heat_test_laplacian_hasDerivAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ} (hband : Ioo a b ⊆ D.regular) (ht : t ∈ Ioo a b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hheat : ∀ r ∈ Ioo a b, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r) (x : M) :
    HasDerivAt (fun r => sliceLaplacian S.base.metric r (u r) x)
      (sliceLaplacian S.base.metric t (sliceLaplacian S.base.metric t (u t)) x +
        2 * inner0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
          (hessTensorAt (S.base.metric t) (u t) x)) t := by
  classical
  let U (r : ℝ) := if r ∈ Ioo a b then u r else fun _ : M => (0 : ℝ)
  have heq : U =ᶠ[𝓝 t] u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact ite_eq_left hr
  have hUs (r : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (U r) := by
    by_cases hr : r ∈ Ioo a b
    · simp only [U,ite_eq_left hr]
      exact hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨hr,mem_univ _⟩)
    · simp only [U,ite_eq_right hr]
      exact contMDiff_const
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hUj (y : M) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => U z.1 z.2) (t,y) := by
    have h := (hu (t,y) ⟨ht,mem_univ y⟩).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ y⟩)
    apply h.congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst : ContinuousAt (fun z : ℝ × M => z.1) (t,y)).eventually
      heq] with z hz
    exact congrFun hz z.2
  have hUd (y : M) : HasDerivAt (fun r => U r y)
      (sliceLaplacian S.base.metric t (u t) y) t :=
    (hheat t ht y).congr_of_eventuallyEq (heq.mono fun r hr => congrFun hr y)
  have hg (y : M) (v w : TangentSpace I y) :
      HasDerivAt (fun r => (S.base.metric r).inner y v w)
        ((-2 : ℝ)*metricRicci (S.base.metric t) y (vec2 v w)) t := by
    exact metricDerivAt S hS ⟨t,hband ht⟩ y v w
  have hgs (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (y : M) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2
        (fun z : ℝ × M => (S.base.metric z.1).inner z.2 (Y z.2) (Z z.2)) (t,y) :=
    (hS.smoothMetric.pairSmoothAt (x := y) (D.regular_isOpen.mem_nhds (hband ht)) ![Y,Z]).of_le
      (by simp)
  have main := laplacian_leviCivita_hasDerivAt_of_ricci_deriv S.base.metric (-2) t hg hgs
    U hUs (sliceLaplacian S.base.metric t (u t))
    (contMDiff_laplacian_leviCivita (S.base.metric t) hut) hUj hUd x
  have hLap : (fun r => sliceLaplacian S.base.metric r (u r) x) =ᶠ[𝓝 t]
      (fun r => laplacian (LeviCivita (S.base.metric r)) (S.base.metric r) (U r) x) := by
    filter_upwards [heq] with r hr
    rw [hr]
    rfl
  have result := main.congr_of_eventuallyEq hLap
  simp only [U,ite_eq_left ht] at result
  rw [actual_hessianSec_eq_tensor] at result
  simpa only [sliceLaplacian,metricRicci_apply,sub_neg_eq_add,neg_mul,neg_neg] using result

end RicciFlow.VolumeDichotomy
