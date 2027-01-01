/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation
import DifferentialGeometry.Tensor.Multilinear.Bundle.Basis
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart

/-!
# Joint smoothness from tensor components

The coordinate criterion works relative to any time set. Its neighborhood
argument restricts only the spatial coordinate chart, so it remains valid
at closed time endpoints.
-/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness of every chart component implies joint bundle smoothness
of a covariant tensor family, relative to an arbitrary time set. -/
theorem tensorFamily_contMDiffOn_of_chartComponents
    {p : ℕ} {S : Set ℝ} (F : ∀ q : M × ℝ, Tensor0SSpace p I q.1)
    (hF : ∀ (α : M) (σ : Fin p → Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => F q (fun i => chartBasisVecFiber (I := I) α (σ i) q.1))
        ((chartAt H α).source ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun x : M => Tensor0SSpace p I x) q.1 (F q)) (univ ×ˢ S) := by
  classical
  intro q₀ hq₀
  let α := q₀.1
  let e := trivializationAt (Tensor0SModel p ℝ E) (fun x : M => Tensor0SSpace p I x) α
  let B := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (chartModelBasis E) p
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hnhd : (chartAt H α).source ×ˢ S ∈ 𝓝[univ ×ˢ S] q₀ := by
    have hc : {q : M × ℝ | q.1 ∈ (chartAt H α).source} ∈ 𝓝 q₀ :=
      continuous_fst.continuousAt ((chartAt H α).open_source.mem_nhds hαsource)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hc, self_mem_nhdsWithin] with q hq hS
    exact ⟨hq, hS.2⟩
  have hcoordinates {q : M × ℝ} (hq : q.1 ∈ e.baseSet)
      (σ : Fin p → Fin (Module.finrank ℝ E)) :
      B.repr (e ⟨q.1, F q⟩).2 σ =
        F q (fun i => chartBasisVecFiber (I := I) α (σ i) q.1) := by
    rw [continuousMultilinearMap_basis_repr]
    have hcoe : (e ⟨q.1, F q⟩).2 = e.linearMapAt ℝ q.1 (F q) :=
      (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hq) _).symm
    rw [hcoe]
    have heval := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem
      (I := I) α q.1 hq (Tensor0SSpace.toModel (F q))
      (fun i => chartModelBasis E (σ i))
    rw [Tensor0SSpace.toModel,
      (tensor0SSpaceContinuousLinearEquiv (I := I) p q.1).symm_apply_apply] at heval
    rw [heval]
    rfl
  have hcoord (σ : Fin p → Fin (Module.finrank ℝ E)) :
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => B.repr (e ⟨q.1, F q⟩).2 σ) (univ ×ˢ S) q₀ := by
    have hc := (hF α σ q₀ ⟨hαsource, hq₀.2⟩).mono_of_mem_nhdsWithin hnhd
    apply hc.congr_of_eventuallyEq
    · filter_upwards [hnhd] with q hq
      have hb : q.1 ∈ e.baseSet := by
        change q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
        exact hq.1
      exact hcoordinates hb σ
    · exact hcoordinates hαbase σ
  have hvec := contMDiffWithinAt_pi_space.mpr hcoord
  have h := B.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
    |>.comp_contMDiffWithinAt q₀ hvec
  apply h.congr
  · intro q _
    exact (B.equivFun.symm_apply_apply _).symm
  · exact (B.equivFun.symm_apply_apply _).symm

end RicciFlow.Geometry.Manifold
