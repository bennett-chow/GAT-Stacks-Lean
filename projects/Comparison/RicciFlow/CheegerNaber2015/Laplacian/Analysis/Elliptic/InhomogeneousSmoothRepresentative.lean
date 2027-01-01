/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.SmoothLocalSobolev
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative

/-! Interior smooth representatives for actual inhomogeneous weak equations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smooth scalar forcing and smooth elliptic coefficients give a genuine
smooth interior representative of an actual weak solution. The original weak
solution is preserved almost everywhere, and the classical divergence equation
holds pointwise. No regularity at the domain boundary is asserted. -/
theorem exists_smooth_representative_of_inhomogeneous_weak_equation
    {Ω : Set E} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hfs : ContDiffOn ℝ ∞ f Ω)
    (hweak : ∀ v, MemH01 v Ω → ∀ hv : MemW1pWitness 2 v Ω,
      bilinFormOfCoeff A hu hv = ∫ x in Ω, f x * v x)
    (B : SmoothEllipticBilinearForm d univ) (hAB : EqOn A.a B.a Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v ∧
      HasWeakDiv (fun x => -f x) (fun x => matMulE (B.a x) (smoothGradField v x)) Ω ∧
      ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ
        (fun y => (matMulE (B.a y) (smoothGradField v y)) i) x
          (EuclideanSpace.single i 1)) = -f x := by
  have hlocal : ∀ x ∈ Ω, ∃ (V : Set E) (v : E → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiffOn ℝ ∞ v V ∧
        v =ᵐ[volume.restrict V] u := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    let U := Metric.ball x (r / 2)
    let V := Metric.ball x (r / 4)
    have hU : IsOpen U := Metric.isOpen_ball
    have hV : IsOpen V := Metric.isOpen_ball
    have hUc : IsCompact (closure U) := by
      rw [closure_ball x (half_pos hr).ne']
      exact isCompact_closedBall _ _
    have hUΩ : closure U ⊆ Ω := by
      rw [closure_ball x (half_pos hr).ne']
      exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
    have hUsub : U ⊆ Ω := subset_closure.trans hUΩ
    have hVc : IsCompact (closure V) := by
      rw [closure_ball x (div_pos hr (by norm_num)).ne']
      exact isCompact_closedBall _ _
    have hVU : closure V ⊆ U := by
      rw [closure_ball x (div_pos hr (by norm_num)).ne']
      exact Metric.closedBall_subset_ball (by linarith : r / 4 < r / 2)
    let AU := A.restrict hUsub
    let huU := hu.restrict hU hUsub
    have hweakU : ∀ v, MemH01 v U → ∀ hv : MemW1pWitness 2 v U,
        bilinFormOfCoeff AU huU hv = ∫ x in U, f x * v x := by
      intro v hv0 hv
      exact bilinFormOfCoeff_restrict_eq_integral hΩ hU hUsub hu hweak hv0 hv
    have hreg (k : ℕ) : MemWkp k 2 u V := by
      have hfU := memWkp_of_contDiffOn_of_isCompact_closure hΩ hU hUc hUΩ
        (hfs.of_le (by simp)) (by norm_num : (1 : ENNReal) ≤ 2) k
      exact (memWkp_add_two_of_bilinFormOfCoeff_eq_integral k hU hV hVc hVU
        huU hfU hweakU B (rho := 1) one_ne_zero (by
          intro y hy i j
          change A.a y i j = 1 * B.a y i j
          rw [hAB (hUsub hy), one_mul])).le_of_le (by omega)
    obtain ⟨v, hv, huv⟩ :=
      EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two hV hreg
    exact ⟨V, v, hV, Metric.mem_ball_self (div_pos hr (by norm_num)),
      (subset_closure.trans hVU).trans hUsub, hv, huv.symm⟩
  obtain ⟨v, hvc, hvu⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume
    (fun x hx => by
      obtain ⟨V, w, hV, hxV, hVΩ, hw, hwu⟩ := hlocal x hx
      exact ⟨V, w, hV, hxV, hVΩ, hw.continuousOn, hwu⟩)
  have hvs : ContDiffOn ℝ ∞ v Ω := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨V, w, hV, hxV, hVΩ, hw, hwu⟩ := hlocal x hx
    have hvuV : v =ᵐ[volume.restrict V] u :=
      hvu.filter_mono (ae_mono (Measure.restrict_mono hVΩ le_rfl))
    have heq : EqOn v w V := Measure.eqOn_open_of_ae_eq
      (hvuV.trans hwu.symm) hV (hvc.mono hVΩ) hw.continuousOn
    exact ⟨V, hV, hxV, (hw.mono inter_subset_right).congr (fun y hy => heq hy.2)⟩
  let hv : MemW1pWitness 2 v Ω :=
    { memLp := hu.memLp.ae_eq hvu.symm
      weakGrad := hu.weakGrad
      weakGrad_component_memLp := hu.weakGrad_component_memLp
      isWeakGrad := fun i => (hu.isWeakGrad i).congr_ae hvu.symm EventuallyEq.rfl }
  have hgrad := hv.weakGrad_ae_eq_smoothGradField (by norm_num) hΩ
    (hvs.of_le (by norm_cast))
  have hdiv := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ hu hf).mp hweak
  have hdivB : HasWeakDiv (fun x => -f x)
      (fun x => matMulE (B.a x) (smoothGradField v x)) Ω := by
    apply hdiv.congr_ae EventuallyEq.rfl
    filter_upwards [hgrad, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    change matMulE (A.a x) (hv.weakGrad x) = _
    rw [hx, hAB hxΩ]
  refine ⟨v, hvs, hvu.symm, hdivB, ?_⟩
  have hflux : ContDiffOn ℝ 1 (fun x => matMulE (B.a x) (smoothGradField v x)) Ω :=
    contDiffOn_matMulE_smoothGradField hΩ
      (fun i j => (B.smooth_a i j).contDiffOn.of_le (by norm_cast))
      (hvs.of_le (by norm_cast))
  intro x hx
  exact (hdivB.eqOn_sum_fderiv hΩ hfs.continuousOn.neg
    (fun i => (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hflux) hx).symm
end DeGiorgi
