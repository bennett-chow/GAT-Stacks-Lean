/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPoissonLocal

/-! # The literal classical local Poisson equation -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi
open DifferentialGeometry.Analysis
open scoped ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A smooth positive coefficient and smooth local forcing admit an actual
smooth local solution of `div(a grad v)=F`. All elliptic and weak-solution
auxiliaries are constructed internally. -/
theorem exists_local_classical_poisson_lift
    {O Ω U : Set V} (hd : 2 ≤ d) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsCompact (closure Ω))
    (hΩO : closure Ω ⊆ O) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    {F : V → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧ ∀ x ∈ U,
      (∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField v y) i) x
        (EuclideanSpace.single i 1)) = F x := by
  have hUO : U ⊆ O := subset_closure.trans (hUΩ.trans
    (subset_closure.trans hΩO))
  obtain ⟨v, hv, hdiv⟩ := exists_local_smooth_poisson_lift_of_local_source
    hd hO hΩ hΩb hΩc hΩO hU hUc hUΩ a ha hpos hF.neg
  have hactual : HasWeakDiv F
      (fun x => matMulE (a x) (smoothGradField v x)) U := by
    simpa only [Pi.neg_apply, neg_neg] using hdiv
  have hZ : ContDiffOn ℝ 1
      (fun x => matMulE (a x) (smoothGradField v x)) U :=
    contDiffOn_matMulE_smoothGradField hU
      (fun i j => ((ha i j).mono hUO).of_le (by norm_cast))
      (hv.of_le (by norm_cast))
  have hZi (i : Fin d) : ContDiffOn ℝ 1
      (fun x => matMulE (a x) (smoothGradField v x) i) U :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hZ
  have hclass := hasWeakDiv_of_contDiffOn hU hZi
  have hDc : ContinuousOn (fun x => ∑ i : Fin d, fderiv ℝ
      (fun y => matMulE (a y) (smoothGradField v y) i) x
      (EuclideanSpace.single i 1)) U := by
    apply continuousOn_finsetSum
    intro i _
    exact ((hZi i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const
  exact ⟨v, hv, hclass.eqOn_of_continuousOn hU hactual hDc
    (hF.continuousOn.mono hUO)⟩

end RicciFlow.VolumeDichotomy.Closing
