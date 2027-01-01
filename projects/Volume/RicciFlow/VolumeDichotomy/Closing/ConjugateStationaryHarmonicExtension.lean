/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.DivergenceOperator
import Mathlib.Topology.Separation.Hausdorff

/-! # Harmonicity of a smooth extension across a dense regular complement -/

noncomputable section
open Set Filter DifferentialGeometry.Analysis
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The original harmonic equation holds at every point of a smooth extension,
including the deleted set. Values and derivatives are transferred only by actual
regular-complement germs; density is used only after continuity of the extended
operator has been proved. -/
theorem scalarEllipticOperator_zero_on_smooth_extension
    {O S : Set V} (openO : IsOpen O) (closedS : IsClosed S) (dense : Dense Sᶜ)
    {a : V → Matrix (Fin d) (Fin d) ℝ} {b : V → Fin d → ℝ} {u v : V → ℝ}
    (ca : ∀ i j, ContinuousOn (fun x => a x i j) O)
    (cb : ∀ i, ContinuousOn (fun x => b x i) O)
    (sv : ContDiffOn ℝ ∞ v O) (equal : EqOn u v (O \ S))
    (harmonic : ∀ x ∈ O \ S, scalarEllipticOperator a b u x = 0) :
    ∀ x ∈ O, scalarEllipticOperator a b v x = 0 := by
  have dv := sv.fderiv_of_isOpen openO (m := ∞) (by simp)
  have ddv := dv.fderiv_of_isOpen openO (m := ∞) (by simp)
  have continuous : ContinuousOn (scalarEllipticOperator a b v) O := by
    unfold scalarEllipticOperator
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (ca i j).mul ((ddv.continuousOn.clm_apply continuousOn_const).clm_apply
        continuousOn_const)).add
      (continuousOn_finsetSum _ fun i _ =>
        (cb i).mul (dv.continuousOn.clm_apply continuousOn_const))
  have off : EqOn (scalarEllipticOperator a b v) (fun _ => 0) (O \ S) := by
    intro x hx
    have germ : u =ᶠ[𝓝 x] v := by
      filter_upwards [(openO.sdiff closedS).mem_nhds hx] with y hy
      exact equal hy
    have first := germ.fderiv_eq (𝕜 := ℝ)
    have second := (germ.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    simpa only [scalarEllipticOperator, first, second] using harmonic x hx
  exact off.of_subset_closure continuous continuousOn_const sdiff_subset
    (by simpa only [Set.sdiff_eq] using dense.open_subset_closure_inter openO)

/-- The same literal divergence-form harmonic equation follows from the smooth
extended scalar operator, without changing the coefficient matrix. -/
theorem divergence_zero_on_smooth_extension
    {O S : Set V} (openO : IsOpen O) (closedS : IsClosed S) (dense : Dense Sᶜ)
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u v : V → ℝ}
    (sa : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (sv : ContDiffOn ℝ ∞ v O) (equal : EqOn u v (O \ S))
    (su : ContDiffOn ℝ ∞ u (O \ S))
    (harmonic : ∀ x ∈ O \ S,
      (∑ i : Fin d, fderiv ℝ
        (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1)) = 0) :
    ∀ x ∈ O, (∑ i : Fin d, fderiv ℝ
      (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField v y) i) x
      (EuclideanSpace.single i 1)) = 0 := by
  let b x j := ∑ i : Fin d, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)
  have scalar : ∀ x ∈ O \ S, scalarEllipticOperator a b u x = 0 := by
    intro x hx
    rw [← divergence_matMulE_smoothGradField_eq_scalarEllipticOperator a
      (fun i j => ((sa i j).contDiffAt (openO.mem_nhds hx.1)).differentiableAt (by simp))
      ((su.contDiffAt ((openO.sdiff closedS).mem_nhds hx)).of_le (by simp))]
    exact harmonic x hx
  have all := scalarEllipticOperator_zero_on_smooth_extension openO closedS dense
    (fun i j => (sa i j).continuousOn)
    (fun j => continuousOn_finsetSum _ fun i _ =>
      (((sa i j).fderiv_of_isOpen openO (m := ∞) (by simp)).continuousOn.clm_apply
        continuousOn_const)) sv equal scalar
  intro x hx
  rw [divergence_matMulE_smoothGradField_eq_scalarEllipticOperator a
    (fun i j => ((sa i j).contDiffAt (openO.mem_nhds hx)).differentiableAt (by simp))
    ((sv.contDiffAt (openO.mem_nhds hx)).of_le (by simp))]
  exact all x hx

end RicciFlow.VolumeDichotomy.Closing
