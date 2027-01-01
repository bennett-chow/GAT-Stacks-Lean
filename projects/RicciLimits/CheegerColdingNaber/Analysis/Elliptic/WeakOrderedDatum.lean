/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakMaximumPrinciple

/-! Weak upper bounds from genuinely ordered Sobolev boundary data. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A weak subsolution with genuine H01 difference from an H1 datum bounded
above by k is bounded above by k almost everywhere. No boundary continuity is
assumed, and the subsolution need not be homogeneous. -/
theorem IsSubsolution.ae_le_of_datum_le
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {A : EllipticCoeff d Ω} {u h : E → ℝ} (hh : IsSubsolution A h)
    (hu : MemW1pWitness 2 u Ω) (hhu : MemW01p 2 (fun x => h x - u x) Ω)
    {k : ℝ} (huk : ∀ᵐ x ∂volume.restrict Ω, u x ≤ k) : ∀ᵐ x ∂volume.restrict Ω, h x ≤ k := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let hw := MemW1p.someWitness hh.1
  let hwk := hw.subConst hΩ k
  let huk' := hu.subConst hΩ k
  have hdif : MemW01p 2 (fun x => (h x - k) - (u x - k)) Ω := by
    simpa only [sub_sub_sub_cancel_right] using hhu
  have hβder (s : ℝ) : ‖deriv Real.smoothTransition s‖ ≤ Mst := by
    exact_mod_cast smoothTransition_nnnorm_deriv_le s
  let ψ := fun x => Real.smoothTransition (h x - k)
  have hψ0 : MemH01 ψ Ω := MemW01p.comp_smooth_of_eq_zero_on_datum hΩ huk' hdif
    Real.smoothTransition Real.smoothTransition.contDiff Real.smoothTransition.zero hβder
    (huk.mono fun x hx => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx))
  let hψ : MemW1pWitness 2 ψ Ω := hwk.compSmoothBounded hΩ Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.zero
    ⟨(Mst : ℝ), by simpa only [Real.norm_eq_abs] using hβder⟩
  have htest := hh.2 hw ψ hψ0 hψ (fun x => Real.smoothTransition.nonneg (h x - k))
  let b := bilinFormIntegrandOfCoeff A hw hψ
  have hrepr (x : E) : b x = deriv Real.smoothTransition (h x - k) *
      inner ℝ (hw.weakGrad x) (matMulE (A.a x) (hw.weakGrad x)) := by
    change inner ℝ (matMulE (A.a x) (hw.weakGrad x))
      (deriv Real.smoothTransition (h x - k) • hw.weakGrad x) = _
    rw [real_inner_smul_right, real_inner_comm]
  have hβpos (s : ℝ) : 0 ≤ deriv Real.smoothTransition s :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hbpos : 0 ≤ᵐ[volume.restrict Ω] b := by
    filter_upwards [A.coercive] with x hx
    rw [hrepr]
    exact mul_nonneg (hβpos _) ((mul_nonneg A.hlam.le (sq_nonneg _)).trans (hx _))
  have hzero : bilinFormOfCoeff A hw hψ = 0 :=
    le_antisymm htest (integral_nonneg_of_ae hbpos)
  have hbae : b =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hbpos
      (integrable_bilinFormIntegrandOfCoeff A hw hψ)).mp hzero
  have hψgrad : hψ.weakGrad =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hbae, A.coercive] with x hbx hAx
    have he : deriv Real.smoothTransition (h x - k) *
        (A.lam * ‖hw.weakGrad x‖ ^ 2) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left (hAx (hw.weakGrad x)) (hβpos (h x - k))
      rw [← hrepr, hbx] at hm
      exact hm
    have hz : deriv Real.smoothTransition (h x - k) = 0 ∨ hw.weakGrad x = 0 := by
      have hp := hβpos (h x - k)
      have hg := sq_nonneg ‖hw.weakGrad x‖
      have hn : deriv Real.smoothTransition (h x - k) * ‖hw.weakGrad x‖ ^ 2 = 0 := by
        nlinarith [A.hlam]
      rcases mul_eq_zero.mp hn with hβ | hG
      · exact Or.inl hβ
      · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp hG))
    change deriv Real.smoothTransition (h x - k) • hw.weakGrad x = 0
    exact hz.elim (fun hβ => by rw [hβ, zero_smul]) (fun hG => by rw [hG, smul_zero])
  have hψLp : gradLpOfWitness hψ = 0 := by
    apply Lp.ext
    filter_upwards [hψ.weakGrad_memLp.coeFn_toLp, hψgrad,
      Lp.coeFn_zero E 2 (volume.restrict Ω)] with x hx hzx h0
    change hψ.weakGrad_memLp.toLp _ x = _
    rw [hx, hzx, h0]
  have hψAE := ae_eq_zero_of_memH01_of_gradLpOfWitness_eq_zero hd hΩ hΩb hψ0 hψ hψLp
  filter_upwards [hψAE] with x hx
  exact sub_nonpos.mp (Real.smoothTransition.zero_iff_nonpos.mp hx)

end DeGiorgi
