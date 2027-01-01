/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Both adapted volume gauges on the common regular locus

Use one smooth reference volume for the actual terminal and outgoing
metrics. In the scalar equation the adapted volumes include n!, while
the Riemannian volume measures used in the ball estimates do not.
-/

open Filter Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

private lemma change_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q r : X → ℝ} (hp : Measurable p) (hq : Measurable q) (hq₀ : ∀ x, 0 < q x)
    (hr : ∀ x, r x = p x / q x) :
    μ.withDensity (fun x => ENNReal.ofReal (p x)) =
      (μ.withDensity (fun x => ENNReal.ofReal (q x))).withDensity
        (fun x => ENNReal.ofReal (r x)) := by
  have hm : Measurable r := by
    rw [show r = (fun x => p x / q x) from funext hr]
    exact hp.div hq
  have h₁ : Measurable (fun x => ENNReal.ofReal (q x)) := ENNReal.measurable_ofReal.comp hq
  have h₂ : Measurable (fun x => ENNReal.ofReal (r x)) := ENNReal.measurable_ofReal.comp hm
  rw [← withDensity_mul μ h₁ h₂]
  apply withDensity_congr_ae
  refine Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply, hr, ← ENNReal.ofReal_mul (hq₀ x).le, mul_div_cancel₀ _ (hq₀ x).ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

/-- The difference of logarithmic Ricci forms is computed on the common
smooth open set, so no current supported on the deletion occurs. -/
theorem outgoing_gauge_curvature (ρ ρplus ρminus : DifferentialForm II N 2)
    (p m P : N → ℝ) (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x)
    (hs : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (p x)))
    (ht : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (m x)))
    (hplus : ρplus = ρ - manifoldDdc JJ _ hs)
    (hminus : ρminus = ρ - manifoldDdc JJ _ ht)
    (hP : ∀ x, P x = Real.log (m x / p x)) :
    ∃ h : ContMDiff II 𝓘(ℝ) ∞ P, manifoldDdc JJ P h = ρplus - ρminus := by
  have e : P = fun x => Real.log (m x) + (-1) * Real.log (p x) + 0 := by
    funext x
    rw [hP, Real.log_div (hm x).ne' (hp x).ne', neg_one_mul, add_zero, sub_eq_add_neg]
  rw [e]
  refine ⟨contMDiff_affine ht hs (-1) 0, ?_⟩
  rw [manifoldDdc_affine ht hs (-1) 0, hplus, hminus, neg_one_smul]
  abel

/-- The scalar speed is expressed using the outgoing adapted density p.
The incoming adapted density m controls the terminal determinant. The
conclusion supplies the determinant and measure identities in the volume
argument for the actual Riemannian volume of g. -/
theorem outgoing_density_of_metrics [T2Space N] [SigmaCompactSpace N]
    (h k : SmoothRiemannianMetric II N) (g : ℝ → SmoothRiemannianMetric II N)
    (Θ : DifferentialForm II N 2) (ω₁ : ℝ → DifferentialForm II N 2)
    (p m P : N → ℝ) (V : ℝ → N → ℝ)
    {T R₀ : ℝ} (hT : 0 < T) (hk : MetricOfForm k Θ)
    (hg : ∀ t ∈ Ioo 0 T, MetricOfForm (g t) (ω₁ t))
    (hpm : Measurable p) (hmm : Measurable m) (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x)
    (hP : ∀ x, P x = Real.log (m x / p x))
    (hR : ∀ x, riemannianVolumeDensity h k x ≤ R₀ * m x)
    (speed : ∀ t ∈ Ioo 0 T, ∀ x, V t x =
      2 * Real.log (riemannianVolumeDensity h (g t) x / p x)) :
    let n := Module.finrank ℂ E
    let μ₀ := riemannianVolumeMeasure II N h
    let Ωplus := μ₀.withDensity (fun x => ENNReal.ofReal ((n.factorial : ℝ) * p x))
    let Ωminus := μ₀.withDensity (fun x => ENNReal.ofReal ((n.factorial : ℝ) * m x))
    let R := fun x => riemannianVolumeDensity h k x / m x
    (IsReal11 Θ ∧ ∀ y, PosAt Θ y) ∧
    (∀ s ∈ Ioo 0 T, IsReal11 (ω₁ s) ∧ ∀ y, PosAt (ω₁ s) y) ∧
    (∀ x, 0 ≤ R x ∧ R x ≤ R₀) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, Real.exp (V t x / 2 - P x) = volumeRatio (ω₁ t) Θ x * R x) ∧
    Ωminus = Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (P x))) ∧
    ∀ᶠ t in 𝓝[>] 0, riemannianVolumeMeasure II N (g t) = Ωplus.withDensity
      (fun x => ENNReal.ofReal (Real.exp (V t x / 2) / (n.factorial : ℝ))) := by
  intro n μ₀ Ωplus Ωminus R
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : Measurable (fun x => (n.factorial : ℝ) * p x) := measurable_const.mul hpm
  have hp₀ := fun x => mul_pos hn (hp x)
  have hv : ∀ t ∈ Ioo 0 T, ∀ x, Real.exp (V t x / 2) = riemannianVolumeDensity h (g t) x / p x := by
    intro t ht x
    rw [speed t ht, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      Real.exp_log (div_pos (riemannianVolumeDensity_pos h (g t) x) (hp x))]
  refine ⟨⟨metricOfForm_isReal11 hk, metricOfForm_posAt hk⟩,
    (fun t ht => ⟨metricOfForm_isReal11 (hg t ht), metricOfForm_posAt (hg t ht)⟩),
    (fun x => ⟨(div_pos (riemannianVolumeDensity_pos h k x) (hm x)).le,
      (div_le_iff₀ (hm x)).mpr (hR x)⟩), ?_, ?_, ?_⟩
  · intro t ht x
    have he : volumeRatio (ω₁ t) Θ x = riemannianVolumeDensity k (g t) x := by
      rw [metricDensityRatioPOUContract E N k (g t) x,
        metricDensityRatio_eq_volumeRatio (g t) k _ _ (hg t ht) hk]
    dsimp only [R]
    rw [Real.exp_sub, hv t ht, hP, Real.exp_log (div_pos (hm x) (hp x)),
      div_div_div_cancel_right₀ (hp x).ne', he, ← mul_div_assoc,
      mul_comm (riemannianVolumeDensity k (g t) x), riemannianVolumeDensity_mul]
  · refine change_density μ₀ (p := fun x => (n.factorial : ℝ) * m x)
      (measurable_const.mul hmm) hq hp₀ ?_
    intro x
    rw [hP, Real.exp_log (div_pos (hm x) (hp x)), mul_div_mul_left _ _ hn.ne']
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds] with t ht htT
  rw [riemannianVolumeMeasure_eq_withDensity h (g t)]
  refine change_density μ₀ (riemannianVolumeDensity_contMDiff h (g t)).continuous.measurable
    hq hp₀ ?_
  intro x
  rw [hv t ⟨ht, htT⟩, div_div, mul_comm (p x)]

end MMPCheck.Projective
