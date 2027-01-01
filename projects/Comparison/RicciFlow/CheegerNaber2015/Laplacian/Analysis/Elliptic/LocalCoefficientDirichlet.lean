/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.SmoothDirichletTrace
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension

/-! Actual smooth Dirichlet solutions for locally smooth positive coefficients. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Local smooth positive-definite coefficients on a neighborhood of the compact
closure suffice; no global elliptic extension or weak solution is supplied. -/
theorem exists_local_coefficient_dirichlet
    {Ω W : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    (a : E → Matrix (Fin d) (Fin d) ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) W)
    (hap : ∀ x ∈ W, (a x).PosDef) {u₀ f : E → ℝ}
    (hu₀ : MemW1p 2 u₀ Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hfs : ContDiffOn ℝ ∞ f Ω) :
    ∃ v : E → ℝ, MemW1p 2 v Ω ∧ MemH01 (fun x => v x - u₀ x) Ω ∧
      ContDiffOn ℝ ∞ v Ω ∧
      HasWeakDiv (fun x => -f x) (fun x => matMulE (a x) (smoothGradField v x)) Ω ∧
      ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ
        (fun y => (matMulE (a y) (smoothGradField v y)) i) x
          (EuclideanSpace.single i 1)) = -f x := by
  obtain ⟨B, hB, hBp, _⟩ := exists_smoothEllipticBilinearForm_extension
    hW hΩc hΩW a has hap
  obtain ⟨A, hA⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    hΩ.measurableSet subset_closure hΩc B.a
    (fun i j => (B.smooth_a i j).continuous.measurable)
    (fun i j => (B.smooth_a i j).continuous.continuousOn) (fun x _ => hBp x)
  obtain ⟨v, hv, ht, _, hs, hdiv, hclassical⟩ := exists_smooth_dirichlet_trace
    hd hΩ (hΩc.isBounded.subset subset_closure) A B
    (fun x _ => congrFun hA x) hu₀ hf hfs
  have heq : EqOn (fun x => matMulE (B.a x) (smoothGradField v x))
      (fun x => matMulE (a x) (smoothGradField v x)) Ω := by
    intro x hx
    change matMulE (B.a x) (smoothGradField v x) = _
    rw [hB x (subset_closure hx)]
  have heqa : (fun x => matMulE (B.a x) (smoothGradField v x))
      =ᵐ[volume.restrict Ω] (fun x => matMulE (a x) (smoothGradField v x)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact heq hx
  refine ⟨v, hv, ht, hs, hdiv.congr_ae EventuallyEq.rfl heqa, ?_⟩
  intro x hx
  rw [← hclassical x hx]
  apply Finset.sum_congr rfl
  intro i _
  have hg : (fun y => (matMulE (a y) (smoothGradField v y)) i)
      =ᶠ[𝓝 x] (fun y => (matMulE (B.a y) (smoothGradField v y)) i) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact congrArg (fun w : E => w i) (heq hy).symm
  rw [hg.fderiv_eq]
end DeGiorgi
