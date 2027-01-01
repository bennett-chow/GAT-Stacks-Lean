/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeChordMeasure

/-! # Two dominated averages on a common chart -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- One common upper level bounds the difference of averages without
a factor two. Use independent samples for the squared difference. -/
def nativeChartOverlapContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (σ μ ν : Measure X) [IsFiniteMeasure σ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D A : ℝ) (u v : X → ℝ),
    0 ≤ D → μ ≤ ENNReal.ofReal D • σ → ν ≤ ENNReal.ofReal D • σ →
    Integrable u σ → Integrable v σ → (∀ᵐ x ∂σ, v x ≤ A) →
    Integrable (fun a : X × X => (u a.2 - u a.1) ^ 2) (σ.prod σ) →
    |(∫ x, v x ∂ν) - ∫ x, v x ∂μ| ≤ D * ∫ x, |v x - A| ∂σ ∧
    ((∫ x, u x ∂ν) - ∫ x, u x ∂μ) ^ 2 ≤ D ^ 2 * ∫ a, (u a.2 - u a.1) ^ 2 ∂σ.prod σ

private theorem mean_square_bound {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] (g : X → ℝ)
    (hg : Integrable g π) (hi : Integrable (fun x => g x ^ 2) π) :
    (∫ x, g x ∂π) ^ 2 ≤ ∫ x, g x ^ 2 ∂π := by
  let m := ∫ x, g x ∂π
  have h := integral_mono ((hg.const_mul (2 * m)).sub (integrable_const (m ^ 2))) hi
    (fun x => by
      change 2 * m * g x - m ^ 2 ≤ g x ^ 2
      nlinarith only [sq_nonneg (g x - m)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul] at h
  simpa [m, show ∀ t : ℝ, 2 * t * t - t ^ 2 = t ^ 2 by intro t; ring] using h

private theorem mean_common_level {X : Type*} [MeasurableSpace X] {σ : Measure X}
    [IsFiniteMeasure σ] {D A : ℝ} {v : X → ℝ} (hD : 0 ≤ D)
    (hv : Integrable v σ) (ha : ∀ᵐ x ∂σ, v x ≤ A)
    (π : Measure X) [IsProbabilityMeasure π] (hπ : π ≤ ENNReal.ofReal D • σ) :
    0 ≤ A - (∫ x, v x ∂π) ∧ A - (∫ x, v x ∂π) ≤ D * ∫ x, |v x - A| ∂σ := by
  have hvπ := (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure hπ
  have hpos : ∀ᵐ x ∂σ, 0 ≤ A - v x := ha.mono fun _ hx => sub_nonneg.mpr hx
  have hp := Measure.ae_smul_measure hpos (ENNReal.ofReal D)
  have hl : 0 ≤ ∫ x, A - v x ∂π := integral_nonneg_of_ae (hp.filter_mono (ae_mono hπ))
  have hi := ((integrable_const A).sub hv).smul_measure
    (ENNReal.ofReal_ne_top (r := D))
  have hb := integral_mono_measure hπ hp hi
  have he : (∫ x, A - v x ∂σ) = ∫ x, |v x - A| ∂σ := by
    refine integral_congr_ae (hpos.mono fun x hx => ?_)
    change A - v x = |v x - A|
    rw [abs_sub_comm, abs_of_nonneg hx]
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hD, he] at hb
  rw [integral_sub (integrable_const A) hvπ] at hl hb
  simpa using And.intro hl hb

/-- The scalar means are the expectation of a difference on the
product. Use the tangent to the square at that expectation. -/
theorem native_chart_overlap : nativeChartOverlapContract := by
  intro X _ σ μ ν _ _ _ D A u v hD hμ hν hu hv ha hi
  obtain ⟨hl, hr⟩ := mean_common_level hD hv ha μ hμ
  obtain ⟨hl', hr'⟩ := mean_common_level hD hv ha ν hν
  refine ⟨abs_le.mpr ⟨by linarith only [hr', hl], by linarith only [hr, hl']⟩, ?_⟩
  have hdom := Measure.prod_mono hμ hν
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hdom
  have hsq := hi.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (a := ENNReal.ofReal D) (b := ENNReal.ofReal D))
  have hp := integral_mono_measure hdom (ae_of_all _ fun a => sq_nonneg (u a.2 - u a.1)) hsq
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD,
    ← sq] at hp
  have hm := ((hu.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ).comp_fst ν
  have hn := ((hu.smul_measure ENNReal.ofReal_ne_top).mono_measure hν).comp_snd μ
  have hb := mean_square_bound (μ.prod ν) (fun a => u a.2 - u a.1) (hn.sub hm)
    (hsq.mono_measure hdom)
  rw [integral_sub hn hm, integral_fun_snd, integral_fun_fst] at hb
  simpa using hb.trans hp

end DifferentialGeometry.PDE.RicciFlow
end
