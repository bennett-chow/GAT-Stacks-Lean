/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatAdjoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Exact time reversal for the actual Ricci-flow adjoint -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Flow
open RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual evolving-volume adjoint under backward time has the sign
`partial_tau - laplacian + scalar`. This identity needs no smoothness of the
scalar function, since both derivatives are consistently totalized. -/
theorem heatAdjoint_reverse_eq {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (v : ℝ → M → ℝ) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    heatAdjoint S.base.metric (fun r => v (T - r)) t x =
      deriv (fun r => v r x) (T - t) -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (v (T - t)) x +
          metricScalarAt (S.base.metric t) x * v (T - t) x := by
  rw [heatAdjoint_eq_ricci_at S hS ht, deriv_comp_const_sub (f := fun r => v r x)]
  ring

/-- A smooth actual adjoint solution on an open forward interval supplies the
pinned backward heat-potential interface on the exact reflected interval.
All of that interface's regularity fields and its equation are derived. -/
theorem isHeatPotOn_reverse_of_heatAdjoint_eq_zero {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 (T - a))
    (hreg : Ioo a T ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a T ×ˢ univ))
    (heq : ∀ t ∈ Ioo a T, ∀ x, heatAdjoint S.base.metric u t x = 0) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.openInterval 0 (T - a) τ₀ hτ₀)
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x)
      (fun r => u (T - r)) := by
  have hmap : MapsTo (fun p : ℝ × M => (T - p.1, p.2))
      (Ioo 0 (T - a) ×ˢ univ) (Ioo a T ×ˢ univ) := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  have hs := hu.comp ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd) hmap
  refine ⟨hs, hs.continuousOn, ?_, ?_⟩
  · intro r hr
    exact hs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hr, mem_univ x⟩)
  · intro r hr x
    have hr' : r ∈ Ioo 0 (T - a) := hr
    have htr : T - r ∈ Ioo a T := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    have htime : ContDiffOn ℝ ∞ (fun t => u t x) (Ioo a T) :=
      (hu.comp (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
        (fun t ht => ⟨ht, mem_univ x⟩)).contDiffOn
    have hd := (htime.differentiableOn (by simp) (T - r) htr).differentiableAt
      (isOpen_Ioo.mem_nhds htr)
    have hder := hd.hasDerivAt.comp r ((hasDerivAt_id r).const_sub T)
    have hval := heq (T - r) htr x
    rw [heatAdjoint_eq_ricci_at S hS (hreg htr)] at hval
    change HasDerivAt (fun s => u (T - s) x)
      (laplacian (LeviCivita (S.base.metric (T - r))) (S.base.metric (T - r))
        (u (T - r)) x + -metricScalarAt (S.base.metric (T - r)) x * u (T - r) x) r
    have hvalue : laplacian (LeviCivita (S.base.metric (T - r)))
        (S.base.metric (T - r)) (u (T - r)) x +
        -metricScalarAt (S.base.metric (T - r)) x * u (T - r) x =
        deriv (fun t => u t x) (T - r) * -1 := by linarith only [hval]
    rw [hvalue]
    exact hder

end RicciFlow.Geometry.Flow
