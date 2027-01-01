import IndexTheory.Index.MatrixWeakDerivative

/-! AE support of an actual vector-valued weak partial derivative. The supplied
derivative is the original L2 element, and the conclusion concerns its AE
representative, without asserting pointwise support of an Lp representative. -/

noncomputable section
namespace IndexTheory.Index.WeakPartialSupport
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open HermitianSectionH1

variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A supplied actual L2 weak partial derivative vanishes AE off every closed
set supporting its value AE. Only the given coordinate weak relation is used. -/
theorem ae_zero_off_closed_of_weak_partial
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {K : Set E} (hK : IsClosed K)
    (hU : ∀ᵐ x ∂volume, x ∉ K → U x = 0) :
    ∀ᵐ x ∂volume, x ∉ K → G x = 0 := by
  let b := Module.finBasis ℝ V
  let L (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
    (b.coord j).toContinuousLinearMap
  have hU0 : (fun x => U x) =ᵐ[volume.restrict Kᶜ] 0 := by
    exact (ae_restrict_iff' hK.measurableSet.compl).2 hU
  have hcoord (j : Fin (Module.finrank ℝ V)) :
      (fun x => L j (G x)) =ᵐ[volume.restrict Kᶜ] 0 := by
    have hrestrict := DeGiorgi.HasWeakPartialDeriv.restrict
      hK.isOpen_compl (subset_univ Kᶜ) (hweak (L j))
    have hzero : DeGiorgi.HasWeakPartialDeriv i (0 : E → ℝ)
        (fun x => L j (U x)) Kᶜ := by
      intro φ _ _ _
      have he : (fun x => L j (U x) *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Kᶜ] 0 := by
        filter_upwards [hU0] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        rw [hx, map_zero, zero_mul]
      rw [integral_congr_ae he]
      simp
    exact hrestrict.ae_eq hK.isOpen_compl hzero
      (((clm_memLp (L j) (Lp.memLp G)).restrict Kᶜ).locallyIntegrable (by norm_num))
      locallyIntegrable_zero
  have hall : ∀ᵐ x ∂volume.restrict Kᶜ, ∀ j, L j (G x) = 0 :=
    ae_all_iff.mpr hcoord
  apply (ae_restrict_iff' hK.measurableSet.compl).1
  filter_upwards [hall] with x hx
  apply b.ext_elem
  intro j
  have hj := hx j
  change b.repr (G x) j = 0 at hj
  simpa only [map_zero, Finsupp.zero_apply] using hj

end IndexTheory.Index.WeakPartialSupport
