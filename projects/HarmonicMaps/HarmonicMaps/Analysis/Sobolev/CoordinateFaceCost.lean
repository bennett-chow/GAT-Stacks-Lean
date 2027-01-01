/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CoordinateSlices
import HarmonicMaps.MeasureTheory.CoordinateLattice
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Actual tangential face costs and one common lattice offset

Two scalar H1 maps supply measurable raw costs, exact finite bulk totals,
and one offset retaining prescribed almost-everywhere data. Exceptional raw
costs are handled before selection. Private scalar averaging reuses the
coordinate-lattice integral and the positive-measure average sublevel.

Source: Chapter3, l:minimizing:actual_tangential_grid and
 e:minimizing:actual_tangential_grid, complete working revision V210.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

private theorem face_cost_coordinate_preserving (i : Fin (d + 1)) :
    MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) volume :=
  (PiLp.volume_preserving_toLp _).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm

private theorem sum_omit_each_coordinate (g : Fin (d + 1) → ℝ) :
    (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.erase i, g j) =
      (d : ℝ) * ∑ j, g j := by
  classical
  have h (i : Fin (d + 1)) :
      (∑ j ∈ Finset.univ.erase i, g j) + g i = ∑ j, g j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have H := congrArg (fun f : Fin (d + 1) → ℝ => ∑ i, f i) (funext h)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
  nlinarith

/-- For two actual scalar H1 maps, the measurable tangential face costs retain
the original maps and stored weak gradients. The exact total is d times the
two bulk energies plus d+1 times the weighted squared discrepancy in dimension
d+1. The nonnegative weight may be zero; the usual choice is eta^(-2).
No compact support or additional finite-cost hypothesis is needed. -/
theorem MemW1pWitness.exists_measurable_tangential_face_costs
    {u v : E → ℝ} (hu : MemW1pWitness 2 u univ)
    (hv : MemW1pWitness 2 v univ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : Fin (d + 1) → ℝ → ℝ≥0∞,
      (∀ i, Measurable (C i)) ∧
      (∀ i, ∀ᵐ t : ℝ ∂volume,
        C i t = ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (
            let x : E := WithLp.toLp 2
              ((MeasurableEquiv.piFinSuccAbove
                (fun _ : Fin (d + 1) => ℝ) i).symm (t, y))
            (∑ j ∈ Finset.univ.erase i,
              ((hu.weakGrad x j) ^ 2 + (hv.weakGrad x j) ^ 2)) +
              a * (u x - v x) ^ 2)) ∧
      (∀ i, ∀ᵐ t : ℝ ∂volume, C i t < ∞) ∧
      (∑ i : Fin (d + 1), ∫⁻ t : ℝ, C i t) =
        ENNReal.ofReal ((d : ℝ) *
          ((∫ x : E, ‖hu.weakGrad x‖ ^ 2) +
            ∫ x : E, ‖hv.weakGrad x‖ ^ 2) +
          ((d + 1 : ℕ) : ℝ) * a * ∫ x : E, (u x - v x) ^ 2) := by
  classical
  let F : Fin (d + 1) → E → ℝ := fun i x =>
    (∑ j ∈ Finset.univ.erase i,
      ((hu.weakGrad x j) ^ 2 + (hv.weakGrad x j) ^ 2)) +
      a * (u x - v x) ^ 2
  have hFnonneg (i : Fin (d + 1)) (x : E) : 0 ≤ F i x := by
    dsimp only [F]
    positivity
  have hum : MemLp u 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hvm : MemLp v 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hv.memLp
  have hgu (j : Fin (d + 1)) :
      Integrable (fun x : E => (hu.weakGrad x j) ^ 2) volume := by
    have h := (hu.weakGrad_component_memLp j).integrable_sq
    simpa only [Measure.restrict_univ] using h
  have hgv (j : Fin (d + 1)) :
      Integrable (fun x : E => (hv.weakGrad x j) ^ 2) volume := by
    have h := (hv.weakGrad_component_memLp j).integrable_sq
    simpa only [Measure.restrict_univ] using h
  have huv : Integrable (fun x : E => (u x - v x) ^ 2) volume :=
    (hum.sub hvm).integrable_sq
  have hF (i : Fin (d + 1)) : Integrable (F i) volume :=
    (integrable_finsetSum _ fun j _ => (hgu j).add (hgv j)).add (huv.const_mul a)
  let e (i : Fin (d + 1)) : (ℝ × (Fin d → ℝ)) ≃ᵐ E :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
  let raw : Fin (d + 1) → ℝ → ℝ≥0∞ := fun i t =>
    ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (F i (e i (t, y)))
  have hprod (i : Fin (d + 1)) :
      AEMeasurable (fun z : ℝ × (Fin d → ℝ) => ENNReal.ofReal (F i (e i z)))
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    (hF i).aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
      (face_cost_coordinate_preserving i).quasiMeasurePreserving
  have hraw (i : Fin (d + 1)) : AEMeasurable (raw i) volume :=
    (hprod i).lintegral_prod_right'
  let C : Fin (d + 1) → ℝ → ℝ≥0∞ := fun i => (hraw i).mk (raw i)
  have heq (i : Fin (d + 1)) : C i =ᵐ[volume] raw i := (hraw i).ae_eq_mk.symm
  have htotal (i : Fin (d + 1)) :
      (∫⁻ t : ℝ, C i t) = ENNReal.ofReal (∫ x : E, F i x) := by
    rw [lintegral_congr_ae (heq i)]
    change (∫⁻ t : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (F i (e i (t, y)))) = _
    rw [← lintegral_prod _ (hprod i)]
    exact ((face_cost_coordinate_preserving i).lintegral_comp_emb
      (e i).measurableEmbedding (fun x => ENNReal.ofReal (F i x))).trans
        (ofReal_integral_eq_lintegral_ofReal (hF i)
          (Filter.Eventually.of_forall (hFnonneg i))).symm
  have hG (x : E) :
      (∑ i : Fin (d + 1), F i x) =
        (d : ℝ) * (‖hu.weakGrad x‖ ^ 2 + ‖hv.weakGrad x‖ ^ 2) +
          ((d + 1 : ℕ) : ℝ) * a * (u x - v x) ^ 2 := by
    dsimp only [F]
    rw [Finset.sum_add_distrib, sum_omit_each_coordinate]
    simp only [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hEu : Integrable (fun x : E => ‖hu.weakGrad x‖ ^ 2) volume := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using
      integrable_finsetSum Finset.univ (fun j _ => hgu j)
  have hEv : Integrable (fun x : E => ‖hv.weakGrad x‖ ^ 2) volume := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using
      integrable_finsetSum Finset.univ (fun j _ => hgv j)
  refine ⟨C, (fun i => (hraw i).measurable_mk), heq, ?_, ?_⟩
  · intro i
    apply ae_lt_top (hraw i).measurable_mk
    rw [htotal i]
    exact ENNReal.ofReal_ne_top
  · simp_rw [htotal]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (hFnonneg i))]
    congr 1
    rw [← integral_finsetSum _ (fun i _ => hF i)]
    simp_rw [hG]
    rw [integral_add (by exact (hEu.add hEv).const_mul (d : ℝ))
      (by exact huv.const_mul (((d + 1 : ℕ) : ℝ) * a)), integral_const_mul,
      integral_add hEu hEv, integral_const_mul]

end DeGiorgi
end


noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace DeGiorgi

private theorem integral_single_coordinate_lattice_cost
    {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin (d + 1))
    {C : ℝ → ℝ≥0∞} (hC : Measurable C) :
    (∫⁻ o in Set.pi univ (fun _ : Fin (d + 1) => Ioc (0 : ℝ) ℓ),
      ∑' z : ℤ, C (o i + ℓ * (z : ℝ))) =
      ENNReal.ofReal ℓ ^ d * ∫⁻ t : ℝ, C t := by
  classical
  let S := {j : Fin (d + 1) // j = i}
  let : Fintype S := Subtype.fintype (fun j : Fin (d + 1) => j = i)
  let : Unique S := {
    default := ⟨i, rfl⟩
    uniq := fun j => Subtype.ext j.property }
  let f : (S → ℝ) → ℝ≥0∞ := fun y => C (y default)
  have hf : Measurable f := hC.comp (measurable_pi_apply default)
  have hsum (o : Fin (d + 1) → ℝ) :
      (∑' z : S → ℤ, f (fun j => o j + ℓ * (z j : ℝ))) =
        ∑' z : ℤ, C (o i + ℓ * (z : ℝ)) :=
    (Equiv.funUnique S ℤ).tsum_eq (fun z => C (o i + ℓ * (z : ℝ)))
  have hint : (∫⁻ y, f y) = ∫⁻ t : ℝ, C t :=
    (volume_preserving_piUnique (fun _ : S => ℝ)).lintegral_comp hC
  have hcard : Fintype.card {j : Fin (d + 1) // ¬j = i} = d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hS : Fintype.card S = 1 := Fintype.card_unique
    change d + 1 - Fintype.card S = d
    rw [hS, Nat.add_sub_cancel]
  have H := lintegral_coordinate_subtuple_lattice_sum hℓ
    (fun j : Fin (d + 1) => j = i) hf
  calc
    _ = ∫⁻ o in Set.pi univ (fun _ : Fin (d + 1) => Ioc (0 : ℝ) ℓ),
        ∑' z : S → ℤ, f (fun j => o j + ℓ * (z j : ℝ)) :=
      lintegral_congr fun o => (hsum o).symm
    _ = ENNReal.ofReal ℓ ^ Fintype.card {j : Fin (d + 1) // ¬j = i} *
        ∫⁻ y : S → ℝ, f y := H
    _ = _ := by rw [hcard, hint]

private theorem exists_offset_with_face_cost_and_ae_property
    {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (C : Fin (d + 1) → ℝ → ℝ≥0∞) (hC : ∀ i, Measurable (C i))
    (P : (Fin (d + 1) → ℝ) → Prop) (hP : ∀ᵐ o ∂volume, P o) :
    ∃ o : Fin (d + 1) → ℝ, (∀ i, 0 < o i ∧ o i < ℓ) ∧ P o ∧
      (∑ i : Fin (d + 1), ∑' z : ℤ, C i (o i + ℓ * (z : ℝ))) ≤
        (∑ i : Fin (d + 1), ∫⁻ t : ℝ, C i t) / ENNReal.ofReal ℓ := by
  classical
  let B : Set (Fin (d + 1) → ℝ) := Set.pi univ (fun _ => Ioc (0 : ℝ) ℓ)
  let F : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun o =>
    ∑ i : Fin (d + 1), ∑' z : ℤ, C i (o i + ℓ * (z : ℝ))
  have hFi (i : Fin (d + 1)) : Measurable (fun o : Fin (d + 1) → ℝ =>
      ∑' z : ℤ, C i (o i + ℓ * (z : ℝ))) :=
    Measurable.tsum fun z => (hC i).comp ((measurable_pi_apply i).add measurable_const)
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => hFi i
  have hvol : volume B = ENNReal.ofReal ℓ ^ (d + 1) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hB0 : volume B ≠ 0 := by
    rw [hvol]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hℓ).ne'
  have hBtop : volume B ≠ ∞ := by
    rw [hvol]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hint : (∫⁻ o in B, F o) =
      ENNReal.ofReal ℓ ^ d * ∑ i : Fin (d + 1), ∫⁻ t : ℝ, C i t := by
    change (∫⁻ o in B, ∑ i : Fin (d + 1),
      ∑' z : ℤ, C i (o i + ℓ * (z : ℝ))) = _
    rw [lintegral_finsetSum _ (fun i _ => hFi i)]
    dsimp only [B]
    simp_rw [integral_single_coordinate_lattice_cost hℓ _ (hC _)]
    exact (Finset.mul_sum _ _ _).symm
  have hboundary : ∀ᵐ o : Fin (d + 1) → ℝ ∂volume, ∀ i, o i ≠ ℓ := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun i =>
      Measure.ae_eval_ne (fun _ : Fin (d + 1) => (volume : Measure ℝ)) i ℓ
  have hpositive := measure_le_setLAverage_pos hB0 hBtop hF.aemeasurable.restrict
  obtain ⟨o, ho, hPo, hno⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hpositive.ne' (ae_restrict_of_ae (hP.and hboundary))
  refine ⟨o, (fun i => ⟨(ho.1 i (mem_univ i)).1,
    lt_of_le_of_ne (ho.1 i (mem_univ i)).2 (hno i)⟩), hPo, ?_⟩
  have hcost := ho.2
  rw [setLAverage_eq, hint, hvol, pow_succ,
    ENNReal.mul_div_mul_left _ _
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hℓ).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hcost
  exact hcost

end DeGiorgi
end


noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- One positive-mesh offset retains any prescribed almost-everywhere offset
property and controls the SAME two maps' actual tangential face costs by the
exact bulk budget divided by the mesh. The raw costs at every selected level
are finite; no independently selected offset or abstract cost premise is used. -/
theorem MemW1pWitness.exists_coordinate_lattice_tangential_cost
    {u v : E → ℝ} (hu : MemW1pWitness 2 u univ)
    (hv : MemW1pWitness 2 v univ) {a : ℝ} (ha : 0 ≤ a)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (P : (Fin (d + 1) → ℝ) → Prop)
    (hP : ∀ᵐ o ∂volume, P o) :
    let cost : Fin (d + 1) → ℝ → ℝ≥0∞ := fun i t =>
      ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (
        let x : E := WithLp.toLp 2
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (d + 1) => ℝ) i).symm (t, y))
        (∑ j ∈ Finset.univ.erase i,
          ((hu.weakGrad x j) ^ 2 + (hv.weakGrad x j) ^ 2)) +
          a * (u x - v x) ^ 2)
    ∃ o : Fin (d + 1) → ℝ,
      (∀ i, 0 < o i ∧ o i < ℓ) ∧ P o ∧
      (∀ (i : Fin (d + 1)) (z : ℤ), cost i (o i + ℓ * (z : ℝ)) < ∞) ∧
      (∑ i : Fin (d + 1), ∑' z : ℤ, cost i (o i + ℓ * (z : ℝ))) ≤
        ENNReal.ofReal ((d : ℝ) *
          ((∫ x : E, ‖hu.weakGrad x‖ ^ 2) +
            ∫ x : E, ‖hv.weakGrad x‖ ^ 2) +
          ((d + 1 : ℕ) : ℝ) * a * ∫ x : E, (u x - v x) ^ 2) /
          ENNReal.ofReal ℓ := by
  classical
  dsimp only
  let cost : Fin (d + 1) → ℝ → ℝ≥0∞ := fun i t =>
    ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (
      let x : E := WithLp.toLp 2
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (d + 1) => ℝ) i).symm (t, y))
      (∑ j ∈ Finset.univ.erase i,
        ((hu.weakGrad x j) ^ 2 + (hv.weakGrad x j) ^ 2)) +
        a * (u x - v x) ^ 2)
  obtain ⟨C, hC, heq, hfinite, htotal⟩ :=
    hu.exists_measurable_tangential_face_costs hv ha
  have hlevels : ∀ᵐ o : Fin (d + 1) → ℝ ∂volume,
      ∀ (i : Fin (d + 1)) (z : ℤ),
        C i (o i + ℓ * (z : ℝ)) = cost i (o i + ℓ * (z : ℝ)) ∧
          C i (o i + ℓ * (z : ℝ)) < ∞ := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro z
    have ht := (measurePreserving_add_right (volume : Measure ℝ)
      (ℓ * (z : ℝ))).quasiMeasurePreserving
    have he := Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (d + 1) => (volume : Measure ℝ)) i
    have H := (ht.comp he).ae ((heq i).and (hfinite i))
    simpa only [cost, volume_pi, Function.comp_apply] using H
  obtain ⟨o, ho, hPo, hbound⟩ := exists_offset_with_face_cost_and_ae_property hℓ C hC
    (fun o => P o ∧ ∀ (i : Fin (d + 1)) (z : ℤ),
      C i (o i + ℓ * (z : ℝ)) = cost i (o i + ℓ * (z : ℝ)) ∧
        C i (o i + ℓ * (z : ℝ)) < ∞) (hP.and hlevels)
  refine ⟨o, ho, hPo.1, ?_, ?_⟩
  · intro i z
    change cost i (o i + ℓ * (z : ℝ)) < ∞
    rw [← (hPo.2 i z).1]
    exact (hPo.2 i z).2
  · have hsum : (∑ i : Fin (d + 1), ∑' z : ℤ, cost i (o i + ℓ * (z : ℝ))) =
        ∑ i : Fin (d + 1), ∑' z : ℤ, C i (o i + ℓ * (z : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact tsum_congr fun z => (hPo.2 i z).1.symm
    rw [hsum, ← htotal]
    exact hbound

end DeGiorgi
end
