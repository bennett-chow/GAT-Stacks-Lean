/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SobolevCompactness
import HarmonicMaps.MeasureTheory.Affine

/-!
# Sobolev compactness on arbitrary Euclidean balls

Affine change of variables extends the actual H¹ compactness theorem from the
unit ball to every positive-radius ball. Strong L² convergence, almost-everywhere
convergence, and closed target constraints are transported with the measures.
-/
open MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- H¹ bounds on any positive-radius ball give strong L² and a.e. subsequence
convergence to a map in the same prescribed closed target. -/
theorem exists_subsequence_tendstoL2_ball
    (b : E) {r : ℝ} (hr : 0 < r)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball b r))
    {A Λ : ℝ} (hA : ∀ i, (∫ x in Metric.ball b r, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in Metric.ball b r, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.ball b r), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T), StrictMono s ∧
      MemLp v 2 (volume.restrict (Metric.ball b r)) ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
        (volume.restrict (Metric.ball b r))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r),
        Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball b r), v x ∈ K := by
  let S : E → E := fun x => b + r • x
  let Tinv : E → E := fun x => -(r⁻¹ • b) + r⁻¹ • x
  have hST (x : E) : S (Tinv x) = x := by
    simp only [S, Tinv, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hpre : S ⁻¹' Metric.ball b r = Metric.ball (0 : E) 1 := by
    simpa only [smul_zero, add_zero, mul_one] using
      Metric.preimage_add_smul_ball b (0 : E) hr 1
  have hpreT : Tinv ⁻¹' Metric.ball (0 : E) 1 = Metric.ball b r := by
    rw [← hpre]
    ext x
    simp only [mem_preimage, hST]
  let hs (i : ℕ) (a : Fin n) :
      MemW1pWitness 2 (fun x => us i (S x) a) (Metric.ball (0 : E) 1) :=
    MemW1pWitness.restrict Metric.isOpen_ball (by rw [hpre])
      ((hus i a).compAddSmul b hr.ne')
  let J : ℝ := |(r ^ d)⁻¹|
  have hchange (f : E → ℝ) :
      (∫ x in Metric.ball (0 : E) 1, f (S x)) = J * ∫ x in Metric.ball b r, f x := by
    rw [← hpre]
    exact (integral_comp_add_smul volume f b hr.ne' (Metric.ball b r)).trans
      (by simp only [finrank_euclideanSpace_fin, smul_eq_mul, J])
  have hAs (i : ℕ) : (∫ x in Metric.ball (0 : E) 1, ‖us i (S x)‖ ^ 2) ≤ J * A := by
    rw [hchange (fun x => ‖us i x‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)
  have hEs (i : ℕ) : (∫ x in Metric.ball (0 : E) 1, weakEnergyDensity (hs i) x) ≤
      r ^ 2 * J * Λ := by
    have he (x : E) : weakEnergyDensity (hs i) x =
        r ^ 2 * weakEnergyDensity (hus i) (S x) :=
      weakEnergyDensity_compAddSmul (hus i) b hr.ne' x
    simp only [he, integral_const_mul]
    rw [hchange (weakEnergyDensity (hus i)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΛ i) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hKs (i : ℕ) : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) 1), us i (S x) ∈ K := by
    rw [← hpre]
    exact (quasiMeasurePreserving_add_smul_restrict volume b hr.ne' (Metric.ball b r)).ae
      (himage i)
  obtain ⟨s, w, _, hsmono, hwm, hwlim, hwae, hwK, _⟩ :=
    exists_subsequence_weakH1_unitBall hs hAs hEs hK hKs
  let v : E → T := fun x => w (Tinv x)
  have hvm : MemLp v 2 (volume.restrict (Metric.ball b r)) := by
    rw [← hpreT]
    exact hwm.comp_add_smul (-(r⁻¹ • b)) (inv_ne_zero hr.ne')
  have hT : Measure.QuasiMeasurePreserving Tinv (volume.restrict (Metric.ball b r))
      (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [← hpreT]
    exact quasiMeasurePreserving_add_smul_restrict volume (-(r⁻¹ • b))
      (inv_ne_zero hr.ne') (Metric.ball (0 : E) 1)
  refine ⟨s, v, hsmono, hvm, ?_, ?_, hT.ae hwK⟩
  · let C : ℝ≥0∞ := ENNReal.ofReal |((r⁻¹) ^ d)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal
    have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top
    have hh := ENNReal.Tendsto.const_mul hwlim (Or.inr hC)
    have heq (i : ℕ) :
        eLpNorm (fun x => us (s i) x - v x) 2 (volume.restrict (Metric.ball b r)) =
          C * eLpNorm (fun x => us (s i) (S x) - w x) 2
            (volume.restrict (Metric.ball (0 : E) 1)) := by
      have hm : MemLp (fun x => us (s i) (S x)) 2
          (volume.restrict (Metric.ball (0 : E) 1)) :=
        MemLp.of_eval_piLp (fun a => (hs (s i) a).memLp)
      have he := eLpNorm_comp_add_smul volume (p := 2) (hm.sub hwm).aestronglyMeasurable
        (-(r⁻¹ • b)) (inv_ne_zero hr.ne')
      change eLpNorm (fun x => us (s i) (S (Tinv x)) - w (Tinv x)) 2
        (volume.restrict (Tinv ⁻¹' Metric.ball (0 : E) 1)) = _ at he
      simpa only [hpreT, hST, finrank_euclideanSpace_fin, C, v] using! he
    simpa only [← heq, mul_zero] using! hh
  · filter_upwards [hT.ae hwae] with x hx
    simpa only [hST] using hx

/-- Joint compactness on an arbitrary ball, with a genuine Sobolev limit and
the full nonnegative energy defect. -/
theorem exists_subsequence_energy_defect_ball
    (b : E) {r : ℝ} (hr : 0 < r)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (Metric.ball b r))
    {A Λ : ℝ} (hA : ∀ i, (∫ x in Metric.ball b r, ‖us i x‖ ^ 2) ≤ A)
    (hΛ : ∀ i, (∫ x in Metric.ball b r, weakEnergyDensity (hus i) x) ≤ Λ)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.ball b r), us i x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T)
      (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball b r)) (μ ν : FiniteMeasure E),
      StrictMono s ∧ MemLp v 2 (volume.restrict (Metric.ball b r)) ∧
      Tendsto (fun i => eLpNorm (fun x => us (s i) x - v x) 2
        (volume.restrict (Metric.ball b r))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r),
        Tendsto (fun i => us (s i) x) atTop (𝓝 (v x))) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b r), v x ∈ K) ∧
      (∀ a (F : Lp E 2 (volume.restrict (Metric.ball b r)) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (hus (s i) a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) ∧
      μ = weakEnergyMeasure hv + ν ∧ (μ : Measure E).real univ ≤ Λ ∧
      μ (Metric.closedBall b r)ᶜ = 0 := by
  obtain ⟨s, v, hs, hvm, hlim, hae, hvK⟩ :=
    exists_subsequence_tendstoL2_ball b hr hus hA hΛ hK himage
  obtain ⟨t, hv, ht, hw⟩ := exists_subsequence_weakGradients_of_tendstoL2
    (fun i => hus (s i)) hvm (fun i => hΛ (s i)) hlim
  obtain ⟨μ, hμΛ, hμsupp, q, hq, hμ⟩ := exists_subsequence_tendsto_weakEnergyMeasure
    (fun i => hus (s (t i))) Metric.isBounded_ball (fun i => hΛ (s (t i)))
  have hw' (a : Fin n) (F : Lp E 2 (volume.restrict (Metric.ball b r)) →L[ℝ] ℝ) :
      Tendsto (fun i => F (gradLpOfWitness (hus ((s ∘ t ∘ q) i) a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))) := (hw a F).comp hq.tendsto_atTop
  obtain ⟨ν, hν⟩ := exists_energy_defect_measure (fun i => hus ((s ∘ t ∘ q) i)) hv hw' hμ
  refine ⟨s ∘ t ∘ q, v, hv, μ, ν, hs.comp (ht.comp hq), hvm,
    (hlim.comp ht.tendsto_atTop).comp hq.tendsto_atTop, ?_, hvK, hw', hμ, hν, hμΛ, ?_⟩
  · filter_upwards [hae] with x hx
    exact (hx.comp ht.tendsto_atTop).comp hq.tendsto_atTop
  · simpa only [closure_ball b hr.ne'] using hμsupp
end DeGiorgi
