/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.CovariantDifference
import RicciFlow.Geometry.Manifold.TensorFamily
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifferenceBounds
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula

/-!
# Time regularity of the actual connection correction

For a jointly smooth metric family, the difference of its induced tensor
connection from a fixed background connection is jointly smooth on a closed
slab as well. The proof uses the actual Christoffel formula in local charts,
then reconstructs the intrinsic bundle homomorphism.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] [T2Space M] in
private theorem christoffel_joint
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => chartChristoffel (g q.2) α i j k (extChartAt I α q.1))
      ((chartAt H α).source ×ˢ S) := by
  have hgt : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (S ×ˢ univ) :=
    hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)
  have hc := coordinate_model_contMDiffOn S α
    (fun q : ℝ × E => chartChristoffel (g q.1) α i j k q.2)
    (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hgt hS α i j k)
  apply hc.comp (contMDiffOn_snd.prodMk contMDiffOn_fst)
  intro q hq
  refine ⟨hq.2, ?_⟩
  rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source]
  exact hq.1

private theorem difference_chart_eval
    (g1 g0 : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ p) (α : M)
    (σ : Fin (p + 1) → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    covariantDifferenceFib g1 g0 p x (T x)
        (fun i => chartBasisVecFiber (I := I) α (σ i) x) =
      -∑ a : Fin p, ∑ k : Fin (Module.finrank ℝ E),
        (chartChristoffel g1 α (σ 0) (σ a.succ) k (extChartAt I α x) -
          chartChristoffel g0 α (σ 0) (σ a.succ) k (extChartAt I α x)) *
        T x (Function.update (fun i : Fin p => chartBasisVecFiber (I := I) α (σ i.succ) x)
          a (chartBasisVecFiber (I := I) α k x)) := by
  classical
  rw [covariantDifferenceFib_apply]
  change lapDiffFlux g1 g0 T x _ = _
  have hslots : (fun i : Fin (p + 1) => chartBasisVecFiber (I := I) α (σ i) x) =
      Fin.cons (chartBasisVecFiber (I := I) α (σ 0) x)
        (fun i : Fin p => chartBasisVecFiber (I := I) α (σ i.succ) x) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hslots, lapDiffFlux_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hxg : x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source]
    exact hx
  change T x (Function.update _ a (DifferentialGeometry.PDE.DeTurck.connectionDifference
    g1 g0 x (chartBasisVecFiber (I := I) α (σ a.succ) x)
      (chartBasisVecFiber (I := I) α (σ 0) x))) = _
  rw [DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum
    g1 g0 α hxg (σ a.succ) (σ 0)]
  change (T x).toMultilinearMap (Function.update _ a _) = _
  rw [(T x).toMultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Tensor0SSpace.map_update_smul _ _ _ _ _

/-- The actual zero-order coefficient relating two tensor connections is
jointly smooth when the moving metric is jointly smooth, including time
endpoints of a nondegenerate closed interval. -/
theorem covariantDifferenceFib_jointContMDiffOn
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (p : ℕ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel p (p + 1) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel p (p + 1) ℝ E)
        (E := fun x : M => TensorRSSpace p (p + 1) I x) q.1
        (covariantDifferenceFib (g q.2) g0 p q.1)) (univ ×ˢ S) := by
  classical
  apply contMDiffOn_clm_section_of_apply
  intro T
  apply tensorFamily_contMDiffOn_of_chartComponents
  intro α σ
  have hcomp (a : Fin p) (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : M × ℝ => T q.1
          (Function.update (fun i : Fin p => chartBasisVecFiber (I := I) α (σ i.succ) q.1)
            a (chartBasisVecFiber (I := I) α k q.1))) ((chartAt H α).source ×ˢ S) := by
    intro q hq
    have ht := TensorMultilinear.contMDiffAt_section_apply
      (fun x => T x) (T.contMDiff q.1)
      (fun i x => chartBasisVecFiber (I := I) α (if i = a then k else σ i.succ) x)
      (fun i => (chartBasisVec_contMDiffOn (I := I) α _).contMDiffAt
        ((chartAt H α).open_source.mem_nhds hq.1))
    have hh := (ht.comp q (contMDiffAt_fst (J := 𝓘(ℝ, ℝ)))).contMDiffWithinAt
      (s := (chartAt H α).source ×ˢ S)
    apply hh.congr
    · intro z _
      congr 1
      funext i
      by_cases hi : i = a <;> simp [Function.update, hi]
    · congr 1
      funext i
      by_cases hi : i = a <;> simp [Function.update, hi]
  have hc0 := g0.contMDiff.comp_contMDiffOn
    (contMDiffOn_fst (J := 𝓘(ℝ, ℝ)) (s := (univ : Set M) ×ˢ S))
  have hsum : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => -∑ a : Fin p, ∑ k : Fin (Module.finrank ℝ E),
        (chartChristoffel (g q.2) α (σ 0) (σ a.succ) k (extChartAt I α q.1) -
          chartChristoffel g0 α (σ 0) (σ a.succ) k (extChartAt I α q.1)) *
        T q.1 (Function.update (fun i : Fin p => chartBasisVecFiber (I := I) α (σ i.succ) q.1)
          a (chartBasisVecFiber (I := I) α k q.1))) ((chartAt H α).source ×ˢ S) := by
    apply ContMDiffOn.neg
    apply contMDiffOn_finsetSum
    intro a _
    apply contMDiffOn_finsetSum
    intro k _
    exact ((christoffel_joint g hS hg α (σ 0) (σ a.succ) k).sub
      (christoffel_joint (fun _ => g0) hS hc0 α (σ 0) (σ a.succ) k)).mul (hcomp a k)
  exact hsum.congr (fun q hq => difference_chart_eval (g q.2) g0 T α σ hq.1)

end RicciFlow.Geometry.Connection
