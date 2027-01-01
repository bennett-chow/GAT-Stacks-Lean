import Continuation.DiracWeakCutoff.WeakProduct
import Continuation.DiracH2GraphMollifier.WeakCoefficientProduct
import Continuation.DiracWeakCutoff.WeakPartialAdd

/-! Ordered second weak product derivatives on the actual L2 representatives.
Only value, first and ordered second coordinates are used; no third derivative is assumed. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped ContDiff Topology
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every partial of a smooth coefficient field is smooth. -/
theorem coefficientPartial_contDiff (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (i : Fin d) : ContDiff ℝ ∞ (coefficientPartial B i) :=
  (hB.fderiv_right (by simp)).clm_apply contDiff_const

variable [FiniteDimensional ℝ V] [CompleteSpace W]

/-- The compact coefficient product rule on the original Lp classes. -/
theorem weak_partial_compact_coefficient_Lp
    (i : Fin d) (U Ui : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    (B : E → V →L[ℝ] W) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((compactCoefficientPartialLp B hB hBc i U +
        compactCoefficientLp B hB.continuous hBc Ui) x))
      (fun x => L (compactCoefficientLp B hB.continuous hBc U x)) Set.univ := by
  intro L
  apply (IndexTheory.Index.WeakCoefficientProduct.hasWeakPartialDeriv_coefficient_product
    i U Ui hweak hB L).congr_ae
  · simp only [Measure.restrict_univ]
    filter_upwards [compactCoefficientProductPartialLp_apply_ae B hB hBc i U Ui] with x hx
    exact congrArg L hx
  · simp only [Measure.restrict_univ]
    filter_upwards [compactCoefficientLp_apply_ae B hB.continuous hBc U] with x hx
    exact congrArg L hx

/-- Differentiate the actual first product partial in the specified order.
The conclusion uses all four product terms and needs no third weak derivative. -/
theorem weak_second_partial_compact_coefficient_Lp
    (i j : Fin d) (U Ui Uj Uij : Lp V 2 (volume : Measure E))
    (hwi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    (hwj : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj x)) (fun x => L (U x)) Set.univ)
    (hwij : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uij x)) (fun x => L (Ui x)) Set.univ)
    (B : E → V →L[ℝ] W) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    (∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((compactCoefficientPartialLp B hB hBc i U +
        compactCoefficientLp B hB.continuous hBc Ui) x))
      (fun x => L (compactCoefficientLp B hB.continuous hBc U x)) Set.univ) ∧
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (((compactCoefficientPartialLp (coefficientPartial B i)
          (coefficientPartial_contDiff B hB i)
          (coefficientPartial_hasCompactSupport B hBc i) j U +
        compactCoefficientPartialLp B hB hBc i Uj) +
        (compactCoefficientPartialLp B hB hBc j Ui +
          compactCoefficientLp B hB.continuous hBc Uij)) x))
      (fun x => L ((compactCoefficientPartialLp B hB hBc i U +
        compactCoefficientLp B hB.continuous hBc Ui) x)) Set.univ := by
  refine ⟨weak_partial_compact_coefficient_Lp i U Ui hwi B hB hBc, ?_⟩
  apply weak_partial_add_Lp j
  · exact weak_partial_compact_coefficient_Lp j U Uj hwj
      (coefficientPartial B i) (coefficientPartial_contDiff B hB i)
      (coefficientPartial_hasCompactSupport B hBc i)
  · exact weak_partial_compact_coefficient_Lp j Ui Uij hwij B hB hBc

end Smoothability.DiracWeakCutoff
