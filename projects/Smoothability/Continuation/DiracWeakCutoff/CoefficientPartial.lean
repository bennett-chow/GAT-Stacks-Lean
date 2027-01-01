import Continuation.DiracWeakCutoff.CompactCoefficientMap
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Actual first partials of a fixed smooth compact coefficient field. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped ContDiff Topology
open IndexTheory.Index.FirstOrderWeakPartials
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The literal basis first partial of the original coefficient field. -/
def coefficientPartial (B : E → V →L[ℝ] W) (i : Fin d) : E → V →L[ℝ] W :=
  fun x => fderiv ℝ B x (EuclideanSpace.single i 1)

/-- Smoothness produces continuity of the actual coefficient first partial. -/
theorem coefficientPartial_continuous (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (i : Fin d) : Continuous (coefficientPartial B i) :=
  (hB.continuous_fderiv (by simp)).clm_apply continuous_const

/-- First differentiation retains the actual compact support. -/
theorem coefficientPartial_hasCompactSupport (B : E → V →L[ℝ] W)
    (hBc : HasCompactSupport B) (i : Fin d) : HasCompactSupport (coefficientPartial B i) :=
  hBc.fderiv_apply ℝ (EuclideanSpace.single i 1)

/-- Multiplication by the actual first derivative is the previously produced L2 multiplier. -/
def compactCoefficientPartialLp (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (i : Fin d) :
    Lp V 2 (volume : Measure E) →L[ℝ] Lp W 2 (volume : Measure E) :=
  compactCoefficientLp (coefficientPartial B i)
    (coefficientPartial_continuous B hB i) (coefficientPartial_hasCompactSupport B hBc i)

/-- The derivative multiplier acts by the literal coefficient derivative almost everywhere. -/
theorem compactCoefficientPartialLp_apply_ae (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (i : Fin d)
    (u : Lp V 2 (volume : Measure E)) :
    compactCoefficientPartialLp B hB hBc i u =ᵐ[volume]
      fun x => (fderiv ℝ B x (EuclideanSpace.single i 1)) (u x) :=
  compactCoefficientLp_apply_ae _ _ _ u

/-- The classical first product rule, in derivative-first order. -/
theorem coefficient_product_partial (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (i : Fin d) {q : E → V} (hq : ContDiff ℝ 1 q) (x : E) :
    fderiv ℝ (fun y => B y (q y)) x (EuclideanSpace.single i 1) =
      coefficientPartial B i x (q x) + B x (fderiv ℝ q x (EuclideanSpace.single i 1)) := by
  rw [fderiv_clm_apply (hB.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp only [coefficientPartial, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_comm]

/-- Both terms in the actual product derivative are L2; their bounds are produced internally. -/
theorem coefficient_product_partial_memLp (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (i : Fin d)
    {q : E → V} (hq : ContDiff ℝ 1 q) (hqL2 : MemLp q 2 volume)
    (hdqL2 : MemLp (fun x => fderiv ℝ q x (EuclideanSpace.single i 1)) 2 volume) :
    MemLp (fun x => fderiv ℝ (fun y => B y (q y)) x
      (EuclideanSpace.single i 1)) 2 volume :=
  MemLp.ae_eq (Eventually.of_forall fun x => (coefficient_product_partial B hB i hq x).symm)
    ((memLp_compact_coefficient_apply (coefficientPartial_continuous B hB i)
      (coefficientPartial_hasCompactSupport B hBc i) hqL2).add
        (memLp_compact_coefficient_apply hB.continuous hBc hdqL2))

end Smoothability.DiracWeakCutoff
