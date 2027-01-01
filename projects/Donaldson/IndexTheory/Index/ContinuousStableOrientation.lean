import IndexTheory.Index.OrientationTransferNaturality
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.ContinuousStableOrientation
open Set Module Topology
variable {B K U L W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- A norm-continuous family of genuine stable comparison maps has locally
constant determinant-cancelled relative orientation in its actual fixed
coordinates. The proof includes rank zero and keeps both finite factors. -/
theorem locally_constant (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w : Basis ω ℝ W)
    (e : B → (K × U) ≃L[ℝ] (L × W))
    (he : Continuous (fun x => (e x).toContinuousLinearMap))
    (j : (ι ⊕ κ) ≃ (ν ⊕ ω)) (x₀ : B) :
    ∃ O : Set B, IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O,
      OrientationFactorCancellation.stableOrientationTransfer b u l w (e x).toLinearEquiv j =
        OrientationFactorCancellation.stableOrientationTransfer b u l w (e x₀).toLinearEquiv j := by
  let : FiniteDimensional ℝ K := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ U := u.finiteDimensional_of_finite
  let c := fun x => (e x).trans (e x₀).symm
  have hc : Continuous (fun x => (c x).toContinuousLinearMap) :=
    (continuous_const (y := (e x₀).symm.toContinuousLinearMap)).clm_comp he
  have hd : Continuous (fun x => (c x).toLinearEquiv.toLinearMap.det) :=
    ContinuousLinearMap.continuous_det.comp hc
  let O := {x | 0 < (c x).toLinearEquiv.toLinearMap.det}
  have ho : IsOpen O := isOpen_lt continuous_const hd
  have hx : x₀ ∈ O := by
    have h : c x₀ = ContinuousLinearEquiv.refl ℝ (K × U) := by
      apply ContinuousLinearEquiv.ext
      funext v
      exact (e x₀).symm_apply_apply v
    change 0 < (c x₀).toLinearEquiv.toLinearMap.det
    rw [h]
    change (0 : ℝ) < (LinearMap.id : (K × U) →ₗ[ℝ] (K × U)).det
    simp
  refine ⟨O,ho,hx,?_⟩
  intro x hpos
  have hmap (o : Orientation ℝ (K × U) (ι ⊕ κ)) :
      Orientation.map (ι ⊕ κ) (e x).toLinearEquiv o =
        Orientation.map (ι ⊕ κ) (e x₀).toLinearEquiv o := by
    have hp : Orientation.map (ι ⊕ κ) (c x).toLinearEquiv o = o :=
      (Orientation.map_eq_iff_det_pos o (c x).toLinearEquiv
        (Module.finrank_eq_card_basis (b.prod u)).symm).mpr hpos
    have hh : (c x).toLinearEquiv.trans (e x₀).toLinearEquiv = (e x).toLinearEquiv := by
      apply LinearEquiv.ext
      intro v
      exact (e x₀).apply_symm_apply (e x v)
    rw [← hh,← StableOrientationChoice.orientation_map_trans]
    change Orientation.map (ι ⊕ κ) (e x₀).toLinearEquiv
      (Orientation.map (ι ⊕ κ) (c x).toLinearEquiv o) = _
    rw [hp]
  apply Equiv.ext
  intro o
  unfold OrientationFactorCancellation.stableOrientationTransfer
  simp only [Equiv.trans_apply]
  rw [hmap]
end IndexTheory.Index.ContinuousStableOrientation
#lint- only unusedArguments simpNF synTaut
