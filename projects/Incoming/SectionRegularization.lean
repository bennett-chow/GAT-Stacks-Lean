/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionLawInputs

/-! # The section law off the zeros controls the whole resolution -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G


open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

omit [T2Space G] [CompactSpace G] in
private theorem local_max {f : G → ℝ} {U : Set G} (ho : IsOpen U)
    (smooth : ContMDiffOn I 𝓘(ℝ) ∞ f U) {x : G} (hx : x ∈ U)
    (hm : IsLocalMax f x) (v : TangentSpace I x) : localDdc f x v (J x v) ≤ 0 := by
  let e := linearChart (modelIso E) x
  have he := isStandardChartFor_linearChart (modelIso E) x
  have hxs : x ∈ e.source := mem_linearChart_source (modelIso E) x
  have hΛ : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm ho
  have hxΛ : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hxs, by simpa only [mem_preimage, e.left_inv hxs] using hx⟩
  have hat := (contDiffOn_comp_symm_of_standardChart he smooth).contDiffAt (hΛ.mem_nhds hxΛ)
  rw [← ddC_eq_localDdc_of_standardChart he ho smooth hx hxs, he.2.2 x hxs v]
  refine flat_ddC_nonpos_of_isLocalMax _ _ _ (hat.of_le (by norm_cast)) ?_ _
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := e.continuousAt_symm (e.map_source hxs)
    rwa [ContinuousAt, e.left_inv hxs] at h
  change ∀ᶠ y in 𝓝 (e x), f (e.symm y) ≤ f (e.symm (e x))
  rw [e.left_inv hxs]
  exact ht.eventually hm

private theorem supporting_log {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) :
    a / (δ + a) * Real.log b - Real.log (δ + b) ≤
      a / (δ + a) * Real.log a - Real.log (δ + a) := by
  have pa : 0 < δ + a := by positivity
  have pb : 0 < δ + b := by positivity
  have sm : δ / (δ + a) + a / (δ + a) = 1 := by rw [← add_div, div_self pa.ne']
  have he : δ / (δ + a) * 1 + a / (δ + a) * (b / a) = (δ + b) / (δ + a) := by
    field_simp
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (0 : ℝ) < 1 by norm_num)
    (div_pos hb ha) (div_nonneg hd.le pa.le) (div_nonneg ha.le pa.le) sm
  simp only [smul_eq_mul, he, Real.log_one, mul_zero, zero_add,
    Real.log_div hb.ne' ha.ne', Real.log_div pb.ne' pa.ne'] at h
  linarith

omit [T2Space G] [CompactSpace G] in
/-- At a positive value the tangent inequality for the logarithm gives
a smooth local maximum. At a zero the regularized log has a minimum. -/
theorem section_regularization (t : C^∞⟮I, G; ℝ⟯) (χ : Form E G 2) :
    SectionRegularization t χ := by
  rintro ⟨-, ht, law⟩ δ hd x v
  have reg : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (δ + t y)) := by
    have ca : ContMDiff I 𝓘(ℝ) ∞ (fun y => δ + t y) := contMDiff_const.add t.contMDiff
    exact fun y => (Real.contDiffAt_log.mpr
      (add_pos_of_pos_of_nonneg hd (ht y)).ne').contMDiffAt.comp y (ca y)
  rcases (ht x).eq_or_lt with he | hp
  · have hm : IsLocalMax (fun y => -Real.log (δ + t y)) x := by
      filter_upwards with y
      change -Real.log (δ + t y) ≤ -Real.log (δ + t x)
      rw [← he, add_zero]
      exact neg_le_neg (Real.log_le_log hd (le_add_of_nonneg_right (ht y)))
    have h := local_max isOpen_univ reg.neg.contMDiffOn (mem_univ x) hm v
    rw [localDdc_neg] at h
    rw [← he, add_zero, div_self hd.ne', one_mul]
    exact le_add_of_nonneg_right (neg_nonpos.mp h)
  · let U := {y | 0 < t y}
    let a := t x / (δ + t x)
    have ho : IsOpen U := isOpen_lt continuous_const t.contMDiff.continuous
    have sl : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => Real.log (t y)) U :=
      fun y hy => ((Real.contDiffAt_log.mpr (ne_of_gt hy)).contMDiffAt.comp y
        (t.contMDiff y)).contMDiffWithinAt
    have left : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => a * Real.log (t y)) U :=
      contMDiffOn_const.mul sl
    have hm : IsLocalMax (fun y => a * Real.log (t y) - Real.log (δ + t y)) x := by
      filter_upwards [ho.mem_nhds hp] with y hy
      exact supporting_log hp hy hd
    have h := local_max ho (left.sub reg.contMDiffOn) hp hm v
    rw [localDdc_sub ho left reg.contMDiffOn hp, localDdc_const_mul, law x hp] at h
    have sum : δ / (δ + t x) + a = 1 := by
      unfold a
      rw [← add_div, div_self (by positivity)]
    rw [show δ / (δ + t x) = 1 - a from eq_sub_of_add_eq sum]
    linarith

end MMPCheck.Projective
end
