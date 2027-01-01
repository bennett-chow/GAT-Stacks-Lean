import Continuation.DiracH2Upper.CompactCoefficientLp

/-! The bounded operator on actual L2 classes produced by a fixed continuous
compactly supported matrix field. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped Topology
open IndexTheory.Index.FirstOrderWeakPartials
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (a : EuclideanSpace ℝ (Fin d) → V →L[ℝ] W) (ha : Continuous a) (hc : HasCompactSupport a)

private def coefficientValue (u : Lp V 2 (volume : Measure E)) :
    Lp W 2 (volume : Measure E) :=
  (memLp_compact_coefficient_apply ha hc (Lp.memLp u)).toLp (fun x => a x (u x))

private theorem coefficientValue_coe (u : Lp V 2 (volume : Measure E)) :
    coefficientValue a ha hc u =ᵐ[volume] fun x => a x (u x) :=
  MemLp.coeFn_toLp _

private def coefficientLinear :
    Lp V 2 (volume : Measure E) →ₗ[ℝ] Lp W 2 (volume : Measure E) where
  toFun := coefficientValue a ha hc
  map_add' u v := by
    apply Lp.ext
    filter_upwards [coefficientValue_coe a ha hc (u + v),
      coefficientValue_coe a ha hc u, coefficientValue_coe a ha hc v,
      Lp.coeFn_add u v, Lp.coeFn_add (coefficientValue a ha hc u)
        (coefficientValue a ha hc v)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₅, h₄, Pi.add_apply, map_add, h₂, h₃]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [coefficientValue_coe a ha hc (r • u), coefficientValue_coe a ha hc u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (coefficientValue a ha hc u)] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₄, h₃, Pi.smul_apply, map_smul, h₂, RingHom.id_apply]

/-- Multiplication by the actual compact coefficient field as a bounded real
linear map on the unchanged ordinary Euclidean L2 spaces. -/
def compactCoefficientLp :
    Lp V 2 (volume : Measure E) →L[ℝ] Lp W 2 (volume : Measure E) := by
  let C := (ha.bounded_above_of_compact_support hc).choose
  have hC := (ha.bounded_above_of_compact_support hc).choose_spec
  refine (coefficientLinear a ha hc).mkContinuous C (fun u => ?_)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientValue_coe a ha hc u] with x hx
  change ‖coefficientValue a ha hc u x‖ ≤ C * ‖u x‖
  rw [hx]
  exact ((a x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- The completed coefficient map has exactly the intended pointwise action almost everywhere. -/
theorem compactCoefficientLp_apply_ae (u : Lp V 2 (volume : Measure E)) :
    compactCoefficientLp a ha hc u =ᵐ[volume] fun x => a x (u x) :=
  coefficientValue_coe a ha hc u

/-- On an actual L2 function, multiplication retains its original product class. -/
theorem compactCoefficientLp_toLp {f : E → V} (hf : MemLp f 2 volume) :
    compactCoefficientLp a ha hc (hf.toLp f) =
      (memLp_compact_coefficient_apply ha hc hf).toLp (fun x => a x (f x)) := by
  apply Lp.ext
  filter_upwards [compactCoefficientLp_apply_ae a ha hc (hf.toLp f), hf.coeFn_toLp,
    (memLp_compact_coefficient_apply ha hc hf).coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Smoothability.DiracWeakCutoff
