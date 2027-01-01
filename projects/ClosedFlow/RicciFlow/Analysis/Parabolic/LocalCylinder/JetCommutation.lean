/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCommutation
import RicciFlow.Analysis.Calculus.CoordinateJetEnergy

/-! # Recursive actual coordinate jet commutators on a closed slab -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Exact recursive equation for the actual next coordinate jet. Its source
is the actual spatial derivative of the previous operator, together with the
actual coefficient-gradient and drift-gradient commutators. This identity
retains the top endpoint and imposes no source or higher-jet bound. -/
theorem cylinderOperator_coordinateJet_succ
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x) (i : ι) (v : Fin k → ι) :
    cylinderOperator a b e A drift
      (fun s y => coordinateJetComponent e (k + 1) (u s) (Fin.cons i v) y) t x =
      fderiv ℝ (fun y => cylinderOperator a b e A drift
        (fun s z => coordinateJetComponent e k (u s) v z) t y) x (e i) +
      (∑ j, ∑ l, fderiv ℝ (fun y => A t y j l) x (e i) *
        fderiv ℝ (fderiv ℝ (coordinateJetComponent e k (u t) v)) x (e j) (e l)) +
      fderiv ℝ (coordinateJetComponent e k (u t) v) x (fderiv ℝ (drift t) x (e i)) := by
  let f : ℝ → E → ℝ := fun s y => coordinateJetComponent e k (u s) v y
  have hd := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn hU hu k
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ U) := by
    let L : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ (E [×k]→L[ℝ] ℝ)).flipMultilinear (fun j => e (v j))
    exact L.contDiff.comp_contDiffOn hd
  have heq (s : ℝ) (hs : s ∈ Icc a b) (y : E) (hy : y ∈ U) :
      coordinateJetComponent e (k + 1) (u s) (Fin.cons i v) y =
        fderiv ℝ (f s) y (e i) := by
    have hslice : ContDiffAt ℝ (k + 1) (u s) y :=
      ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨hs, hz⟩)).contDiffAt (hU.mem_nhds hy)).of_le (by simp)
    have hvec : (fun j : Fin (k + 1) => e ((Fin.cons i v : Fin (k + 1) → ι) j)) =
        Fin.cons (e i) (fun j => e (v j)) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp
    change iteratedFDeriv ℝ (k + 1) (u s) y (fun j => e ((Fin.cons i v : Fin (k + 1) → ι) j)) = _
    rw [hvec]
    exact (fderiv_coordinateJetComponent_apply e k hslice v (e i)).symm
  rw [cylinderOperator_congr_on hU e A drift
    (fun s y => coordinateJetComponent e (k + 1) (u s) (Fin.cons i v) y)
    (fun s y => fderiv ℝ (f s) y (e i)) heq ht hx]
  exact cylinderOperator_directional_commutator hab hU e A drift f hf ht hx hA hB (e i)

end RicciFlow.Analysis.Parabolic.LocalCylinder
