/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.InhomogeneousSmoothRepresentative
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension

/-! Interior regularity of a given weak solution for actual local coefficients. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A given canonical H1 weak solution of the actual local elliptic equation
has a smooth interior representative. No new solution or boundary regularity is asserted. -/
theorem exists_smooth_representative_local_coeff
    {Ω W : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    (a : E → Matrix (Fin d) (Fin d) ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) W)
    (hap : ∀ x ∈ W, (a x).PosDef) {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hfs : ContDiffOn ℝ ∞ f Ω)
    (hweak : HasWeakDiv (fun x => -f x) (fun x => matMulE (a x) (hu.weakGrad x)) Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v ∧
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
  have hdivA : HasWeakDiv (fun x => -f x) (fun x => matMulE (A.a x) (hu.weakGrad x)) Ω := by
    apply hweak.congr_ae EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [congrFun hA x, hB x (subset_closure hx)]
  obtain ⟨v, hs, huv, hdiv, hclassical⟩ :=
    exists_smooth_representative_of_inhomogeneous_weak_equation hΩ hu hf hfs
      ((bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ hu hf).mpr hdivA) B
      (fun x _ => congrFun hA x)
  have heq : EqOn (fun x => matMulE (B.a x) (smoothGradField v x))
      (fun x => matMulE (a x) (smoothGradField v x)) Ω := by
    intro x hx
    change matMulE (B.a x) (smoothGradField v x) = _
    rw [hB x (subset_closure hx)]
  have heqa : (fun x => matMulE (B.a x) (smoothGradField v x))
      =ᵐ[volume.restrict Ω] (fun x => matMulE (a x) (smoothGradField v x)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact heq hx
  refine ⟨v, hs, huv, hdiv.congr_ae EventuallyEq.rfl heqa, ?_⟩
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
