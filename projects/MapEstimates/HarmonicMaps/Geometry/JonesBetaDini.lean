/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBetaMeasurability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import HarmonicMaps.Geometry.JonesBetaScale
import HarmonicMaps.Geometry.JonesBetaRadius
import HarmonicMaps.MeasureTheory.LogarithmicMeasure

/-!
# Continuous Jones integrals from strictly active geometric endpoints

The shell crossing the stopping radius is charged to its upper endpoint.
The coefficient log(q^-1)q^(-(k+2)) is explicit. Extended integrals may
remain infinite; finiteness is supplied separately by applications.
Source: Chow--Jiang--Naber, v49 Chapter8, geometric comparison preceding
`e:annular:beta_control1`.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The continuous active-radius Jones integral is bounded by its strictly
active geometric endpoints. A shell crossing the cutoff is charged to its
upper endpoint, which is necessarily strictly above the cutoff. This holds
for arbitrary measures and retains infinite values on both sides. -/
theorem Measure.lintegral_jonesBetaSq_le_geometric_sum (μ : Measure E) (k : ℕ) (x : E)
    {R q c : ℝ} (hR : 0 < R) (hq : 0 < q) (hq1 : q < 1) (hc : 0 ≤ c) :
    (∫⁻ s in Ioc c R, μ.jonesBetaSq k x s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
        ENNReal.ofReal (Real.log q⁻¹) * ENNReal.ofReal q⁻¹ ^ (k + 2) *
          ∑' j : ℕ, if c < R * q ^ j then μ.jonesBetaSq k x (R * q ^ j) else 0 := by
  let ρ (j : ℕ) : ℝ := R * q ^ j
  let ν : Measure ℝ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)
  let J (j : ℕ) : Set ℝ := if c < ρ j then Ioc (ρ (j + 1)) (ρ j) else ∅
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.log q⁻¹) * ENNReal.ofReal q⁻¹ ^ (k + 2)
  have hρ (j : ℕ) : 0 < ρ j := mul_pos hR (pow_pos hq j)
  have hstep (j : ℕ) : ρ (j + 1) = q * ρ j := by dsimp [ρ]; rw [pow_succ]; ring
  have hρle (j : ℕ) : ρ (j + 1) ≤ ρ j := by
    rw [hstep]
    exact mul_le_of_le_one_left (hρ j).le hq1.le
  have hcover : Ioc c R ⊆ ⋃ j : ℕ, J j := by
    intro s hs
    have hs0 : 0 < s := hc.trans_lt hs.1
    have hsR : s / R ≤ 1 := (div_le_one hR).mpr hs.2
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near_of_lt_one
      (div_pos hs0 hR) hsR hq hq1
    have hlo : ρ (j + 1) < s := by
      have h := (lt_div_iff₀ hR).mp hjlo
      simpa only [ρ, mul_comm] using h
    have hhi : s ≤ ρ j := by
      have h := (div_le_iff₀ hR).mp hjhi
      simpa only [ρ, mul_comm] using h
    have hactive : c < ρ j := hs.1.trans_le hhi
    refine mem_iUnion.mpr ⟨j, ?_⟩
    simpa only [J, hactive, ↓reduceIte] using (show s ∈ Ioc (ρ (j + 1)) (ρ j)
      from ⟨hlo, hhi⟩)
  have hmass (j : ℕ) : ν (Ioc (ρ (j + 1)) (ρ j)) =
      ENNReal.ofReal (Real.log q⁻¹) := by
    dsimp only [ν]
    rw [volume_withDensity_inv_Ioc (hρ (j + 1)) (hρle j), hstep]
    congr 2
    field_simp [(hρ j).ne', hq.ne']
  have hterm (j : ℕ) :
      (∫⁻ s in J j, μ.jonesBetaSq k x s ∂ν) ≤
        C * (if c < ρ j then μ.jonesBetaSq k x (ρ j) else 0) := by
    by_cases hactive : c < ρ j
    · simp only [J, hactive, ↓reduceIte]
      calc
        (∫⁻ s in Ioc (ρ (j + 1)) (ρ j), μ.jonesBetaSq k x s ∂ν) ≤
            ∫⁻ _s in Ioc (ρ (j + 1)) (ρ j),
              ENNReal.ofReal q⁻¹ ^ (k + 2) * μ.jonesBetaSq k x (ρ j) ∂ν := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro s hs
          have hs0 : 0 < s := (hρ (j + 1)).trans hs.1
          have hlo : q * ρ j < s := by simpa only [hstep] using hs.1
          have hratio : ρ j / s ≤ q⁻¹ := by
            apply (div_le_iff₀ hs0).mpr
            calc
              ρ j = q⁻¹ * (q * ρ j) := by
                rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
              _ ≤ q⁻¹ * s := mul_le_mul_of_nonneg_left hlo.le (inv_nonneg.mpr hq.le)
          apply (μ.jonesBetaSq_le_of_radius_le k x hs0 hs.2).trans
          exact mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hratio) (k + 2)) _
        _ = C * μ.jonesBetaSq k x (ρ j) := by
          rw [setLIntegral_const, hmass]
          dsimp only [C]
          ac_rfl
    · simp only [J, hactive, ↓reduceIte, setLIntegral_empty, mul_zero, le_refl]
  change (∫⁻ s in Ioc c R, μ.jonesBetaSq k x s ∂ν) ≤
    C * ∑' j : ℕ, if c < ρ j then μ.jonesBetaSq k x (ρ j) else 0
  calc
    (∫⁻ s in Ioc c R, μ.jonesBetaSq k x s ∂ν) ≤
        ∫⁻ s in ⋃ j : ℕ, J j, μ.jonesBetaSq k x s ∂ν := lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ s in J j, μ.jonesBetaSq k x s ∂ν :=
      lintegral_iUnion_le J _
    _ ≤ ∑' j : ℕ, C * (if c < ρ j then μ.jonesBetaSq k x (ρ j) else 0) :=
      ENNReal.tsum_le_tsum hterm
    _ = C * ∑' j : ℕ, if c < ρ j then μ.jonesBetaSq k x (ρ j) else 0 :=
      ENNReal.tsum_mul_left


end MeasureTheory


open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual logarithmic Jones integral above a measurable moving cutoff is
measurable in its center. The interval is `(c x, R]`; no sign assumptions or
finite-value assertion are required for this measurability statement. -/
theorem Measure.measurable_lintegral_jonesBetaSq_above_cutoff
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (k : ℕ)
    {c : E → ℝ} (hc : Measurable c) (R : ℝ) :
    Measurable (fun x => ∫⁻ s in Ioc (c x) R, μ.jonesBetaSq k x s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) := by
  let S : Set (E × ℝ) := {p | c p.1 < p.2 ∧ p.2 ≤ R}
  have hS : MeasurableSet S :=
    (measurableSet_lt (hc.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hF : Measurable (S.indicator (fun p : E × ℝ => μ.jonesBetaSq k p.1 p.2)) :=
    (μ.measurable_jonesBetaSq k).indicator hS
  have hh := hF.lintegral_prod_right'
    (ν := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  have heq : (fun x => ∫⁻ s, S.indicator
      (fun p : E × ℝ => μ.jonesBetaSq k p.1 p.2) (x, s)
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) =
      (fun x => ∫⁻ s in Ioc (c x) R, μ.jonesBetaSq k x s
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) := by
    funext x
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
  rwa [heq] at hh

/-- Integration of the true geometric-radius comparison over the original
center set. The cutoff is assumed nonnegative only almost everywhere there.
A crossing shell is charged to its active upper endpoint; no cutoff is moved
to another center. The extended integrals may be infinite. -/
theorem Measure.lintegral_lintegral_jonesBetaSq_above_cutoff_le_geometric_sum
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (k : ℕ) (A : Set E)
    {c : E → ℝ} (hc : Measurable c)
    (hc₀ : ∀ᵐ x ∂μ.restrict A, 0 ≤ c x)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (hq₁ : q < 1) :
    (∫⁻ x in A, ∫⁻ s in Ioc (c x) R, μ.jonesBetaSq k x s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ) ≤
      ENNReal.ofReal (Real.log q⁻¹) * ENNReal.ofReal q⁻¹ ^ (k + 2) *
        ∑' j : ℕ, ∫⁻ x in A ∩ {x | c x < R * q ^ j},
          μ.jonesBetaSq k x (R * q ^ j) ∂μ := by
  classical
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.log q⁻¹) *
    ENNReal.ofReal q⁻¹ ^ (k + 2)
  let f (j : ℕ) (x : E) : ℝ≥0∞ :=
    if c x < R * q ^ j then μ.jonesBetaSq k x (R * q ^ j) else 0
  have hf (j : ℕ) : Measurable (f j) :=
    ((μ.measurable_jonesBetaSq k).comp
      (measurable_id.prodMk measurable_const)).ite
        (measurableSet_lt hc measurable_const) measurable_const
  have hsum : Measurable (fun x => ∑' j, f j x) := Measurable.tsum hf
  have hpoint : ∀ᵐ x ∂μ.restrict A,
      (∫⁻ s in Ioc (c x) R, μ.jonesBetaSq k x s
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
        C * ∑' j, f j x := by
    filter_upwards [hc₀] with x hx
    exact μ.lintegral_jonesBetaSq_le_geometric_sum k x hR hq hq₁ hx
  have heq : (∫⁻ x in A, ∑' j, f j x ∂μ) =
      ∑' j : ℕ, ∫⁻ x in A ∩ {x | c x < R * q ^ j},
        μ.jonesBetaSq k x (R * q ^ j) ∂μ := by
    rw [lintegral_tsum (fun j => (hf j).aemeasurable)]
    congr 1
    funext j
    change (∫⁻ x in A, {x | c x < R * q ^ j}.indicator
      (fun x => μ.jonesBetaSq k x (R * q ^ j)) x ∂μ) = _
    have hcut : MeasurableSet {x | c x < R * q ^ j} :=
      measurableSet_lt hc measurable_const
    rw [lintegral_indicator hcut, Measure.restrict_restrict hcut, inter_comm]
  calc
    _ ≤ ∫⁻ x in A, C * ∑' j, f j x ∂μ := lintegral_mono_ae hpoint
    _ = C * ∫⁻ x in A, ∑' j, f j x ∂μ := lintegral_const_mul C hsum
    _ = _ := by rw [heq]

end MeasureTheory

end
