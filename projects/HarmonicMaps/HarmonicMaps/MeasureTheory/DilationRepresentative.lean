/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Affine
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Simultaneous translation and dilation representatives

A single joint-orbit construction upgrades per-parameter a.e. invariance to
one everywhere target-valued representative with all prescribed translations
and positive dilations. The legacy dilation theorem is the zero-plane case.


Source: Chow--Jiang--Naber, Chapter4 `l:measure:joint_invariant_representative`,
complete working book V111.
-/
open Filter Set
open scoped ENNReal
noncomputable section
namespace MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [Measure.IsAddHaarMeasure ν]
  [TopologicalSpace F] [T2Space F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- Per-parameter almost-everywhere translation and dilation invariance admit
one representative satisfying both invariances everywhere on the same plane.
The target set need only contain the original map almost everywhere. -/
theorem exists_translation_dilation_invariant_representative
    {f : E → F} (hf : AEMeasurable f ν) (L : Submodule ℝ E)
    (htrans : ∀ a ∈ L, (fun x => f (a + x)) =ᵐ[ν] f)
    (hdil : ∀ r : ℝ, 0 < r → (fun x => f (r • x)) =ᵐ[ν] f)
    {K : Set F} (hK : ∀ᵐ x ∂ν, f x ∈ K) :
    ∃ g : E → F, g =ᵐ[ν] f ∧ (∀ x, g x ∈ K) ∧
      (∀ a ∈ L, ∀ x, g (a + x) = g x) ∧
      ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = g x := by
  classical
  let w := hf.mk f
  have hw : Measurable w := hf.measurable_mk
  have hfw : f =ᵐ[ν] w := hf.ae_eq_mk
  have hwK : ∀ᵐ x ∂ν, w x ∈ K := by
    filter_upwards [hK, hfw] with x hx he
    rwa [← he]
  obtain ⟨x₀, hx₀⟩ := hwK.exists
  let k₀ := w x₀
  have hkw : k₀ ∈ K := hx₀
  have hwtrans (a : E) (ha : a ∈ L) : (fun x => w (a + x)) =ᵐ[ν] w := by
    filter_upwards [(measurePreserving_add_left ν a).quasiMeasurePreserving.ae hfw,
      htrans a ha, hfw] with x hx hi he
    exact hx.symm.trans (hi.trans he)
  have hwdil (r : ℝ) (hr : 0 < r) : (fun x => w (r • x)) =ᵐ[ν] w := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul ν hr.ne').ae hfw,
      hdil r hr, hfw] with x hx hi he
    exact hx.symm.trans (hi.trans he)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hμ : μ ≠ 0 := by simp [μ, Measure.restrict_eq_zero]
  let := NeZero.mk hμ
  let μL : Measure L := (Module.finBasis ℝ L).addHaar
  let κ : Measure (ℝ × L) := μ.prod μL
  have hκ : κ ≠ 0 := by
    apply Measure.measure_univ_ne_zero.mp
    change (μ.prod μL) univ ≠ 0
    rw [← univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  let := NeZero.mk hκ
  let O (x : E) (p : ℝ × L) := w ((p.2 : E) + p.1 • x)
  have hpos : ∀ᵐ p : ℝ × L ∂κ, 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μL)).ae
      (ae_restrict_mem measurableSet_Ioi)
  have horbit : ∀ᵐ x : E ∂ν, ∀ᵐ p : ℝ × L ∂κ, O x p = w x := by
    apply (Measure.ae_ae_comm (μ := κ) (ν := ν)
      (measurableSet_eq_fun (hw.comp (by fun_prop))
        (hw.comp measurable_snd))).mp
    filter_upwards [hpos] with p hp
    filter_upwards [(Measure.quasiMeasurePreserving_smul ν hp.ne').ae
      (hwtrans (p.2 : E) p.2.property), hwdil p.1 hp] with x ht hd
    exact ht.trans hd
  have hscale (r : ℝ) (hr : 0 < r) :
      Measure.QuasiMeasurePreserving (fun t : ℝ => t * r) μ μ := by
    have h := quasiMeasurePreserving_add_smul_restrict volume (0 : ℝ) hr.ne' (Ioi 0)
    have hpre : (fun t : ℝ => 0 + r • t) ⁻¹' Ioi 0 = Ioi 0 := by
      ext t
      simp only [mem_preimage, mem_Ioi, smul_eq_mul, zero_add, mul_pos_iff_of_pos_left hr]
    rw [hpre] at h
    simpa only [zero_add, smul_eq_mul, mul_comm r, μ] using h
  have hshear (b : L) :
      MeasurePreserving (fun p : ℝ × L => (p.1, p.2 + p.1 • b)) κ κ := by
    exact (MeasurePreserving.id μ).skew_product
      (g := fun t a => a + t • b) (by fun_prop)
      (ae_of_all _ fun t => (measurePreserving_add_right μL (t • b)).map_eq)
  let P (x : E) : Prop := ∃ c ∈ K, ∀ᵐ p : ℝ × L ∂κ, O x p = c
  have hP : ∀ᵐ x : E ∂ν, P x := by
    filter_upwards [horbit, hwK] with x hx hk
    exact ⟨w x, hk, hx⟩
  have horbit_trans (x : E) {c : F} (hc : ∀ᵐ p : ℝ × L ∂κ, O x p = c)
      (b : L) : ∀ᵐ p : ℝ × L ∂κ, O ((b : E) + x) p = c := by
    simpa only [O, Submodule.coe_add, Submodule.coe_smul, smul_add, add_assoc] using
      (hshear b).quasiMeasurePreserving.ae hc
  have horbit_dil (x : E) {c : F} (hc : ∀ᵐ p : ℝ × L ∂κ, O x p = c)
      (r : ℝ) (hr : 0 < r) : ∀ᵐ p : ℝ × L ∂κ, O (r • x) p = c := by
    have hp := MeasureTheory.QuasiMeasurePreserving.prodMap (hscale r hr)
      (MeasurePreserving.id μL).quasiMeasurePreserving
    have pulled := hp.ae hc
    change ∀ᵐ p : ℝ × L ∂κ, w ((p.2 : E) + (p.1 * r) • x) = c at pulled
    simpa only [O, mul_smul] using pulled
  have hPtrans (b : L) (x : E) : P ((b : E) + x) ↔ P x := by
    constructor
    · rintro ⟨c, hc, he⟩
      refine ⟨c, hc, ?_⟩
      simpa only [Submodule.coe_neg, neg_add_cancel_left] using
        horbit_trans ((b : E) + x) he (-b)
    · rintro ⟨c, hc, he⟩
      exact ⟨c, hc, horbit_trans x he b⟩
  have hPdil (r : ℝ) (hr : 0 < r) (x : E) : P (r • x) ↔ P x := by
    constructor
    · rintro ⟨c, hc, he⟩
      refine ⟨c, hc, ?_⟩
      simpa only [inv_smul_smul₀ hr.ne'] using
        horbit_dil (r • x) he r⁻¹ (inv_pos.mpr hr)
    · rintro ⟨c, hc, he⟩
      exact ⟨c, hc, horbit_dil x he r hr⟩
  let g (x : E) := if hx : P x then hx.choose else k₀
  have hg (x : E) (hx : P x) : g x ∈ K ∧ ∀ᵐ p : ℝ × L ∂κ, O x p = g x := by
    simpa only [g, dite_eq_left hx] using hx.choose_spec
  have hgK (x : E) : g x ∈ K := by
    by_cases hx : P x
    · exact (hg x hx).1
    · simpa only [g, dite_eq_right hx] using hkw
  have hgw : g =ᵐ[ν] w := by
    filter_upwards [hP, horbit] with x hx ho
    obtain ⟨p, hp, hp'⟩ := ((hg x hx).2.and ho).exists
    exact hp.symm.trans hp'
  refine ⟨g, hgw.trans hfw.symm, hgK, ?_, ?_⟩
  · intro a ha x
    let b : L := ⟨a, ha⟩
    by_cases hx : P x
    · have hax := (hPtrans b x).mpr hx
      obtain ⟨p, hp, hp'⟩ := ((hg (a + x) hax).2.and
        (horbit_trans x (hg x hx).2 b)).exists
      exact hp.symm.trans hp'
    · have hax : ¬P (a + x) := mt (hPtrans b x).mp hx
      simp only [g, dite_eq_right hx, dite_eq_right hax]
  · intro r hr x
    by_cases hx : P x
    · have hrx := (hPdil r hr x).mpr hx
      obtain ⟨p, hp, hp'⟩ := ((hg (r • x) hrx).2.and
        (horbit_dil x (hg x hx).2 r hr)).exists
      exact hp.symm.trans hp'
    · have hrx := mt (hPdil r hr x).mp hx
      simp only [g, dite_eq_right hx, dite_eq_right hrx]

/-- A map invariant a.e. under each positive dilation has one everywhere invariant
representative, with values in any prescribed almost-everywhere target set. -/
theorem exists_dilation_invariant_representative
    {f : E → F} (hf : AEMeasurable f ν)
    (hinv : ∀ r : ℝ, 0 < r → (fun x => f (r • x)) =ᵐ[ν] f)
    {K : Set F} (hK : ∀ᵐ x ∂ν, f x ∈ K) :
    ∃ g : E → F, g =ᵐ[ν] f ∧ (∀ x, g x ∈ K) ∧
      ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = g x := by
  have hzero (a : E) (ha : a ∈ (⊥ : Submodule ℝ E)) :
      (fun x => f (a + x)) =ᵐ[ν] f := by
    have ha0 : a = 0 := ha
    subst a
    exact Eventually.of_forall fun x => by simp only [zero_add]
  obtain ⟨g, hgf, hgK, _, hgd⟩ :=
    exists_translation_dilation_invariant_representative hf ⊥ hzero hinv hK
  exact ⟨g, hgf, hgK, hgd⟩

end MeasureTheory

end
