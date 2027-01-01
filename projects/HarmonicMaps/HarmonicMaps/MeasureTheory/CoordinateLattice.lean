/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Average

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# One good coordinate lattice offset with weighted costs

The exact complementary-coordinate volume and full-cube normalization are
retained. One offset works for every coordinate subset and integer translate.
Finite quantitative control requires a finite budget; zero weights do not
control the corresponding unweighted costs.

Source: Chapter3 V145, l:minimizing:weighted_lattice_offset and
e:minimizing:weighted_lattice_cost.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Averaging all mesh-lattice translates over the fundamental cube exactly
recovers the full integral, in any finite number of coordinates, including zero.
No integrability bound is assumed for the nonnegative extended integral. -/
theorem lintegral_coordinate_lattice_sum {ι : Type*} [Fintype ι]
    {h : ℝ} (hh : 0 < h) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in Set.pi univ (fun _ : ι => Ioc (0 : ℝ) h),
      ∑' z : ι → ℤ, f (fun i => a i + h * (z i : ℝ))) = ∫⁻ x, f x := by
  classical
  let : AddAction (ι → ℤ) (ι → ℝ) := {
    vadd z a := fun i => a i + h * (z i : ℝ)
    zero_vadd a := by
      funext i
      change a i + h * ((0 : ℤ) : ℝ) = a i
      simp only [Int.cast_zero, mul_zero, add_zero]
    add_vadd z w a := by
      funext i
      change a i + h * ((z i + w i : ℤ) : ℝ) =
        (a i + h * (w i : ℝ)) + h * (z i : ℝ)
      rw [Int.cast_add]
      ring }
  have : MeasurableConstVAdd (ι → ℤ) (ι → ℝ) :=
    ⟨fun _ => measurable_id.add measurable_const⟩
  have : VAddInvariantMeasure (ι → ℤ) (ι → ℝ) volume :=
    ⟨fun z s hs => (measurePreserving_add_right volume
      (fun i => h * (z i : ℝ))).measure_preimage hs.nullMeasurableSet⟩
  let B : Set (ι → ℝ) := Set.pi univ (fun _ => Ioc (0 : ℝ) h)
  have hB : IsAddFundamentalDomain (ι → ℤ) B volume := by
    apply IsAddFundamentalDomain.mk'
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet
    intro x
    choose z hz huniq using (fun i : ι => existsUnique_add_zsmul_mem_Ioc hh (x i) 0)
    refine ⟨z, ?_, ?_⟩
    · intro i _
      change x i + h * (z i : ℝ) ∈ Ioc (0 : ℝ) h
      simpa only [zsmul_eq_mul, zero_add, mul_comm] using hz i
    · intro w hw
      funext i
      apply huniq i
      have hwi := hw i (mem_univ i)
      change x i + h * (w i : ℝ) ∈ Ioc (0 : ℝ) h at hwi
      simpa only [zsmul_eq_mul, zero_add, mul_comm] using hwi
  have heq := hB.lintegral_eq_tsum'' f
  change (∫⁻ x, f x) = ∑' z : ι → ℤ,
    ∫⁻ a in B, f (fun i => a i + h * (z i : ℝ)) at heq
  have hm (z : ι → ℤ) : Measurable
      (fun a : ι → ℝ => f (fun i => a i + h * (z i : ℝ))) :=
    hf.comp (measurable_id.add measurable_const)
  rw [lintegral_tsum (fun z => (hm z).aemeasurable)]
  exact heq.symm

end MeasureTheory
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Restriction to a coordinate subtype is nonsingular for the actual finite
product measure, including the empty and full coordinate subtypes. -/
theorem Measure.quasiMeasurePreserving_pi_subtype
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    QuasiMeasurePreserving (fun x : (∀ i, α i) => fun i : Subtype p => x i)
      (Measure.pi μ) (Measure.pi fun i : Subtype p => μ i) := by
  change QuasiMeasurePreserving
    (Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd α p) _ _
  exact (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi fun i : Subtype p => μ i)
    (ν := Measure.pi fun i : {i // ¬p i} => μ i)).comp
      (measurePreserving_piEquivPiSubtypeProd μ p).quasiMeasurePreserving

/-- Almost every full-dimensional offset is good for every coordinate subtuple
and every translate of that subtuple by the actual mesh lattice. No measurability
of the good sets beyond their full-measure hypothesis is required. -/
theorem ae_forall_coordinate_subtuple_lattice_translates
    {d : ℕ} (h : ℝ) (G : ∀ s : Finset (Fin d), Set (s → ℝ))
    (hG : ∀ s : Finset (Fin d), ∀ᵐ y : s → ℝ ∂volume, y ∈ G s) :
    ∀ᵐ a : Fin d → ℝ ∂volume, ∀ s : Finset (Fin d), ∀ z : s → ℤ,
      (fun i : s => a i + h * (z i : ℝ)) ∈ G s := by
  classical
  apply ae_all_iff.mpr
  intro s
  apply ae_all_iff.mpr
  intro z
  have hp : Measure.QuasiMeasurePreserving (fun a : Fin d → ℝ => fun i : s => a i)
      volume volume := by
    have hfin : Subtype.fintype (fun i : Fin d => i ∈ s) =
        Finset.Subtype.fintype s := Subsingleton.elim _ _
    have hproj := Measure.quasiMeasurePreserving_pi_subtype
      (fun _ : Fin d => (volume : Measure ℝ)) (fun i => i ∈ s)
    rw [hfin] at hproj
    simpa only [volume_pi] using hproj
  let c : s → ℝ := fun i => h * (z i : ℝ)
  have hm := measurePreserving_add_right (volume : Measure (s → ℝ)) c
  have hmq := hm.quasiMeasurePreserving
  have ht := (hmq.comp hp).ae (hG s)
  change ∀ᵐ a : Fin d → ℝ ∂volume,
    (fun i : s => a i + h * (z i : ℝ)) ∈ G s at ht
  exact ht

/-- A positive-mesh open fundamental cube contains one offset that is
simultaneously good on every coordinate subtuple and all its lattice translates. -/
theorem exists_coordinate_subtuple_lattice_offset
    {d : ℕ} {h : ℝ} (hh : 0 < h) (G : ∀ s : Finset (Fin d), Set (s → ℝ))
    (hG : ∀ s : Finset (Fin d), ∀ᵐ y : s → ℝ ∂volume, y ∈ G s) :
    ∃ a : Fin d → ℝ, (∀ i, 0 < a i ∧ a i < h) ∧
      ∀ s : Finset (Fin d), ∀ z : s → ℤ,
        (fun i : s => a i + h * (z i : ℝ)) ∈ G s := by
  classical
  let B : Set (Fin d → ℝ) := Set.pi univ (fun _ => Ioo (0 : ℝ) h)
  have hB : (volume : Measure (Fin d → ℝ)) B ≠ 0 := by
    change volume (Set.pi univ (fun _ : Fin d => Ioo (0 : ℝ) h)) ≠ 0
    rw [volume_pi_pi]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hh).ne'
  obtain ⟨a, ha, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hB
    (ae_restrict_of_ae (ae_forall_coordinate_subtuple_lattice_translates h G hG))
  refine ⟨a, ?_, hgood⟩
  intro i
  exact ha i (mem_univ i)

end MeasureTheory
end

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Integrating a function of selected coordinates over a finite product
multiplies its integral by the mass of the complementary coordinates. -/
theorem lintegral_pi_subtype {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p]
    {f : (∀ i : Subtype p, α i) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (fun i : Subtype p => x i) ∂Measure.pi μ) =
      (Measure.pi (fun i : {i // ¬p i} => μ i)) univ *
        ∫⁻ y, f y ∂Measure.pi (fun i : Subtype p => μ i) := by
  have he := measurePreserving_piEquivPiSubtypeProd μ p
  calc
    _ = ∫⁻ z, f z.1 ∂(Measure.pi (fun i : Subtype p => μ i)).prod
        (Measure.pi (fun i : {i // ¬p i} => μ i)) :=
      he.lintegral_comp (hf.comp measurable_fst)
    _ = _ := by
      have hm : Measurable (fun z : (∀ i : Subtype p, α i) ×
          (∀ i : {i // ¬p i}, α i) => f z.1) := hf.comp measurable_fst
      rw [lintegral_prod _ hm.aemeasurable]
      simp_rw [lintegral_const]
      rw [lintegral_mul_const _ hf, mul_comm]

/-- Averaging lattice samples of a coordinate subtuple over the full cube
retains exactly the volume of the complementary-coordinate cube. -/
theorem lintegral_coordinate_subtuple_lattice_sum
    {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h)
    (p : ι → Prop) [DecidablePred p]
    {f : (Subtype p → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in Set.pi univ (fun _ : ι => Ioc (0 : ℝ) h),
      ∑' z : Subtype p → ℤ, f (fun i => a i + h * (z i : ℝ))) =
      ENNReal.ofReal h ^ Fintype.card {i // ¬p i} * ∫⁻ y, f y := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) h)
  let F : (Subtype p → ℝ) → ℝ≥0∞ := fun a =>
    ∑' z : Subtype p → ℤ, f (fun i => a i + h * (z i : ℝ))
  have hF : Measurable F := Measurable.tsum fun z =>
    hf.comp (measurable_id.add measurable_const)
  have hμ : μ univ = ENNReal.ofReal h := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hprod : (Measure.pi (fun _ : {i // ¬p i} => μ)) univ =
      ENNReal.ofReal h ^ Fintype.card {i // ¬p i} := by
    rw [Measure.pi_univ]
    simp only [hμ, Finset.prod_const, Finset.card_univ]
  have hmain := lintegral_pi_subtype (fun _ : ι => μ) p hF
  have hsub : (∫⁻ y, F y ∂Measure.pi (fun _ : Subtype p => μ)) = ∫⁻ y, f y := by
    have ht := lintegral_coordinate_lattice_sum hh hf
    simpa only [volume_pi, Measure.restrict_pi_pi] using ht
  have hfull : (∫⁻ a in Set.pi univ (fun _ : ι => Ioc (0 : ℝ) h),
      ∑' z : Subtype p → ℤ, f (fun i => a i + h * (z i : ℝ))) =
      ∫⁻ a, F (fun i : Subtype p => a i) ∂Measure.pi (fun _ : ι => μ) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hfull, hmain, hprod, hsub]

/-- A common offset can satisfy all full-measure coordinate restrictions and
one weighted total lattice-cost bound simultaneously. Complementary-coordinate
volumes and the full-cube normalization are retained explicitly. -/
theorem exists_coordinate_lattice_offset_weighted_cost
    {d : ℕ} {h : ℝ} (hh : 0 < h)
    (G : ∀ s : Finset (Fin d), Set (s → ℝ))
    (hG : ∀ s : Finset (Fin d), ∀ᵐ y : s → ℝ ∂volume, y ∈ G s)
    (f : ∀ s : Finset (Fin d), (s → ℝ) → ℝ≥0∞)
    (hf : ∀ s, Measurable (f s)) (w : Finset (Fin d) → ℝ≥0∞) :
    ∃ a : Fin d → ℝ,
      (∀ i, 0 < a i ∧ a i < h) ∧
      (∀ s : Finset (Fin d), ∀ z : s → ℤ,
        (fun i : s => a i + h * (z i : ℝ)) ∈ G s) ∧
      (∑ s : Finset (Fin d), w s *
        ∑' z : s → ℤ, f s (fun i : s => a i + h * (z i : ℝ))) ≤
        (∑ s : Finset (Fin d), w s *
          (ENNReal.ofReal h ^ Fintype.card {i : Fin d // i ∉ s} *
            ∫⁻ y, f s y)) / ENNReal.ofReal h ^ d := by
  classical
  let B : Set (Fin d → ℝ) := Set.pi univ (fun _ => Ioc (0 : ℝ) h)
  let F : (Fin d → ℝ) → ℝ≥0∞ := fun a =>
    ∑ s : Finset (Fin d), w s *
      ∑' z : s → ℤ, f s (fun i : s => a i + h * (z i : ℝ))
  have hFs (s : Finset (Fin d)) : Measurable (fun a : Fin d → ℝ =>
      ∑' z : s → ℤ, f s (fun i : s => a i + h * (z i : ℝ))) := by
    apply Measurable.tsum
    intro z
    apply (hf s).comp
    exact Measurable.of_eval fun i => (measurable_pi_apply (i : Fin d)).add measurable_const
  have hF : Measurable F := Finset.measurable_sum _ fun s _ =>
    measurable_const.mul (hFs s)
  have hvol : volume B = ENNReal.ofReal h ^ d := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioc, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hB0 : volume B ≠ 0 := by rw [hvol]; exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hh).ne'
  have hBtop : volume B ≠ ∞ := by rw [hvol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hint : (∫⁻ a in B, F a) =
      ∑ s : Finset (Fin d), w s *
        (ENNReal.ofReal h ^ Fintype.card {i : Fin d // i ∉ s} * ∫⁻ y, f s y) := by
    rw [show F = (fun a => ∑ s : Finset (Fin d), w s *
      ∑' z : s → ℤ, f s (fun i : s => a i + h * (z i : ℝ))) from rfl]
    have hm (s : Finset (Fin d)) : Measurable (fun a : Fin d → ℝ =>
        w s * ∑' z : s → ℤ, f s (fun i : s => a i + h * (z i : ℝ))) :=
      measurable_const.mul (hFs s)
    rw [lintegral_finsetSum _ (fun s _ => hm s)]
    apply Finset.sum_congr rfl
    intro s _
    rw [lintegral_const_mul _ (hFs s)]
    congr 1
    have hfin : Subtype.fintype (fun i : Fin d => i ∈ s) =
        Finset.Subtype.fintype s := Subsingleton.elim _ _
    have hs := lintegral_coordinate_subtuple_lattice_sum
      hh (fun i : Fin d => i ∈ s) (hf s)
    rw [hfin] at hs
    exact hs
  have hgood := ae_forall_coordinate_subtuple_lattice_translates h G hG
  have hboundary : ∀ᵐ a : Fin d → ℝ ∂volume, ∀ i, a i ≠ h := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i h
  have hpositive := measure_le_setLAverage_pos hB0 hBtop hF.aemeasurable.restrict
  obtain ⟨a, ha, hga, hna⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hpositive.ne' (ae_restrict_of_ae (hgood.and hboundary))
  refine ⟨a, ?_, hga, ?_⟩
  · intro i
    exact ⟨(ha.1 i (mem_univ i)).1,
      lt_of_le_of_ne (ha.1 i (mem_univ i)).2 (hna i)⟩
  · have hcost := ha.2
    rw [setLAverage_eq, hint, hvol] at hcost
    exact hcost

end MeasureTheory
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Almost every offset works for both signs of every coordinate lattice level
and every member of a countable full-measure family fixed beforehand. The mesh
may be arbitrary. This allows intersection with other maps and cost-good events
before choosing an offset. Dimension zero is included. -/
theorem ae_forall_signed_coordinate_lattice_mem
    {d : ℕ} {κ : Type*} [Countable κ] (ℓ : ℝ)
    (G : κ → Set ℝ) (hG : ∀ k, ∀ᵐ t : ℝ ∂volume, t ∈ G k) :
    ∀ᵐ a : Fin d → ℝ ∂volume,
      ∀ (i : Fin d) (k : κ) (z : ℤ) (neg : Bool),
        (if neg then -(a i + ℓ * (z : ℝ)) else a i + ℓ * (z : ℝ)) ∈ G k := by
  classical
  let H : Set ℝ := {t | ∀ k, t ∈ G k ∧ -t ∈ G k}
  have hH : ∀ᵐ t : ℝ ∂volume, t ∈ H := ae_all_iff.mpr fun k =>
    (hG k).and ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (hG k))
  let F : ∀ s : Finset (Fin d), Set (s → ℝ) := fun s => {y | ∀ i : s, y i ∈ H}
  have hF (s : Finset (Fin d)) : ∀ᵐ y : s → ℝ ∂volume, y ∈ F s := by
    apply ae_all_iff.mpr
    intro i
    have h := (Measure.quasiMeasurePreserving_eval
      (fun _ : s => (volume : Measure ℝ)) i).ae hH
    simpa only [volume_pi] using h
  have hoff := ae_forall_coordinate_subtuple_lattice_translates ℓ F hF
  filter_upwards [hoff] with a hall
  intro i k z neg
  have h := hall Finset.univ (fun _ => z)
  have hi := h ⟨i, Finset.mem_univ i⟩ k
  cases neg
  · exact hi.1
  · exact hi.2

end MeasureTheory

end
