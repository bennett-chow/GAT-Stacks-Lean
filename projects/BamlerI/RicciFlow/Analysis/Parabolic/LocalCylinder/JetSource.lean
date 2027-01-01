/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetCommutation

/-! # Actual recursively differentiated sources of a scalar parabolic PDE -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The actual source of each coordinate jet, recursively expressed only in
spatial derivatives of the original coefficients and scalar field. -/
def coordinateJetSource (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ) :
    (k : ℕ) → (Fin k → ι) → E → ℝ
  | 0, _ => fun x => c x * u x
  | k + 1, v => fun x =>
    fderiv ℝ (coordinateJetSource e A drift c u k (Fin.tail v)) x (e (v 0)) +
    (∑ i, ∑ j, fderiv ℝ (fun y => A y i j) x (e (v 0)) *
      fderiv ℝ (fderiv ℝ (coordinateJetComponent e k u (Fin.tail v))) x (e i) (e j)) +
    fderiv ℝ (coordinateJetComponent e k u (Fin.tail v)) x (fderiv ℝ drift x (e (v 0)))

/-- Every actual coordinate jet satisfies the original operator with the
recursively computed spatial source. No source estimate is assumed. -/
theorem cylinderOperator_coordinateJet_eq_source
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ U, DifferentiableAt ℝ (drift t) x)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ U,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    (k : ℕ) (v : Fin k → ι) {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) :
    cylinderOperator a b e A drift
      (fun s y => coordinateJetComponent e k (u s) v y) t x =
        coordinateJetSource e (A t) (drift t) (c t) (u t) k v x := by
  induction k generalizing x with
  | zero =>
    simpa only [coordinateJetComponent, iteratedFDeriv_zero_apply, coordinateJetSource] using
      hPDE t ht x hx
  | succ k ih =>
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv, cylinderOperator_coordinateJet_succ hab hU e A drift u k hu ht hx
      (hA t ht x hx) (hB t ht x hx)]
    simp only [coordinateJetSource, Fin.cons_zero, Fin.tail_cons]
    have he : (fun y => cylinderOperator a b e A drift
        (fun s z => coordinateJetComponent e k (u s) (Fin.tail v) z) t y) =ᶠ[nhds x]
        coordinateJetSource e (A t) (drift t) (c t) (u t) k (Fin.tail v) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy => ih (Fin.tail v) hy⟩
    rw [he.fderiv_eq]

/-- The recursive actual source is smooth on the original open spatial
set when the original coefficients and scalar field are smooth there. -/
theorem contDiffOn_coordinateJetSource
    {U : Set E} (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U)
    (hB : ContDiffOn ℝ ∞ drift U) (hc : ContDiffOn ℝ ∞ c U)
    (hu : ContDiffOn ℝ ∞ u U) (k : ℕ) (v : Fin k → ι) :
    ContDiffOn ℝ ∞ (coordinateJetSource e A drift c u k v) U := by
  have hjet (j : ℕ) (w : Fin j → ι) :
      ContDiffOn ℝ ∞ (coordinateJetComponent e j u w) U := by
    have hh : ContDiffOn ℝ ∞ (fun p : ℝ × E => u p.2) (univ ×ˢ U) :=
      hu.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
    have hd := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
      (G := fun (_ : ℝ) y => u y) hU hh j
    let L : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ (E [×j]→L[ℝ] ℝ)).flipMultilinear (fun i => e (w i))
    exact (L.contDiff.comp_contDiffOn hd).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨mem_univ 0, hy⟩)
  induction k with
  | zero => exact hc.mul hu
  | succ k ih =>
    have hj := hjet k (Fin.tail v)
    have hd := hj.fderiv_of_isOpen hU (m := ∞) (by simp)
    have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
    have hs := ((ih (Fin.tail v)).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := e (v 0)))
    have hsum : ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j,
        fderiv ℝ (fun y => A y i j) x (e (v 0)) *
          fderiv ℝ (fderiv ℝ (coordinateJetComponent e k u (Fin.tail v))) x (e i) (e j)) U := by
      apply ContDiffOn.sum
      intro i hi
      apply ContDiffOn.sum
      intro j hj'
      exact (((hA i j).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
        contDiffOn_const).mul ((hdd.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    exact (hs.add hsum).add
      (hd.clm_apply ((hB.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const))

end RicciFlow.Analysis.Parabolic.LocalCylinder
