/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-!
# Linearity and support of the actual heat adjoint

Finite sums of smooth tests commute with the heat adjoint. Its space-time
support is contained in the support of the input, even without input regularity:
local vanishing already forces both its spatial and temporal derivatives to vanish.

These statements need no regularity of the metric in time, no flow equation,
and no boundaryless, Hausdorff, or sigma-compactness hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem heatAdjoint_add (g : ℝ → SmoothRiemannianMetric I M)
    {u v : ℝ → M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v))
    (t : ℝ) (x : M) :
    heatAdjoint g (fun r y => u r y + v r y) t x =
      heatAdjoint g u t x + heatAdjoint g v t x := by
  have hut : DifferentiableAt ℝ (fun r => u r x) t := by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => u r x) :=
      hu.comp (contMDiff_id.prodMk contMDiff_const)
    exact (contMDiff_iff_contDiff.mp h).differentiable (by simp) t
  have hvt : DifferentiableAt ℝ (fun r => v r x) t := by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => v r x) :=
      hv.comp (contMDiff_id.prodMk contMDiff_const)
    exact (contMDiff_iff_contDiff.mp h).differentiable (by simp) t
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := hu.comp (contMDiff_const.prodMk contMDiff_id)
  have hvs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) := hv.comp (contMDiff_const.prodMk contMDiff_id)
  unfold heatAdjoint
  rw [deriv_fun_add hut hvt, laplacian_add_at (LeviCivita (g t)) (g t)
    (Eventually.of_forall (hus.mdifferentiable (by simp)))
    (Eventually.of_forall (hvs.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hus x) (gradientFun_mdiffAt (g t) hvs x)]
  ring

/-- The actual evolving heat adjoint commutes with a finite sum of smooth tests. -/
theorem heatAdjoint_finsetSum {ι : Type*} (g : ℝ → SmoothRiemannianMetric I M)
    (s : Finset ι) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i ∈ s, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u i)))
    (t : ℝ) (x : M) :
    heatAdjoint g (fun r y => ∑ i ∈ s, u i r y) t x =
      ∑ i ∈ s, heatAdjoint g (u i) t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold heatAdjoint
    rw [deriv_const, laplacian_const]
    ring
  | @insert i s hi ih =>
    have hui := hu i (Finset.mem_insert_self i s)
    have hus := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hsum : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun r y => ∑ j ∈ s, u j r y)) :=
      contMDiff_finsetSum (fun j hj => hus j hj)
    simp only [Finset.sum_insert hi]
    rw [heatAdjoint_add g hui hsum, ih hus]

/-- The heat adjoint cannot enlarge space-time support. No regularity of the
input function is required at points where it vanishes locally. -/
theorem tsupport_heatAdjoint_subset (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) :
    tsupport (fun p : ℝ × M => heatAdjoint g u p.1 p.2) ⊆ tsupport (Function.uncurry u) := by
  apply closure_minimal _ (isClosed_tsupport (Function.uncurry u))
  intro p hp
  by_contra hn
  have he : Function.uncurry u =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hs : u p.1 =ᶠ[𝓝 p.2] (fun _ => (0 : ℝ)) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  have ht : (fun t => u t p.2) =ᶠ[𝓝 p.1] (fun _ => (0 : ℝ)) :=
    he.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
  have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g p.1))
    (g p.1) hs).1
  apply hp
  change heatAdjoint g u p.1 p.2 = 0
  unfold heatAdjoint
  rw [ht.deriv_eq, deriv_const, hl, hs.eq_of_nhds]
  ring

end RicciFlow.Analysis.Parabolic
