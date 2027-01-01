/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularFamily
import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping
import HarmonicMaps.QuantitativeStratification.WholeWindowSymmetry
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
import HarmonicMaps.Analysis.Sobolev.BlowupRadialEnergy

/-!
# The enlarged actual annular family on its true rescaled source

The original B20 source, B4 plane score and full B10 radial moment yield the
actual doubled construction uniformly in the target and plane rank. The
original energy baseline is retained. Good centers transport to physical B6;
the inverse-image source is used throughout, without inventing a new B20 ball.

Source: Chow--Jiang--Naber, Chapter9, enlarged anchored construction,
working book v56. This is a family producer, not an annular existence theorem.

The bounded-window results correspond to Chow--Jiang--Naber, working book v69,
Chapter9, `p:annular_decomp:interior_window_pinching` and
`l:annular_decomp:interior_window_endpoint`.
-/

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The full actual good-radius predicate is invariant under matching positive
affine space/radius scaling, with the candidate-center set pulled back and
the SAME regularized-energy baseline. Every source-admissible scale and both
the k and k+1 symmetry predicates are transported. -/
theorem annularGoodRadius_compAddSmul_iff
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (D : Set E) (k : ℕ) (δ ε M : ℝ) (b z : E) {r q : ℝ}
    (hr : 0 < r) (hq : 0 < q) :
    annularGoodRadius (fun j => (hu j).compAddSmul b hr.ne')
        ((fun y : E => b + r • y) ⁻¹' D) k δ ε M z q ↔
      annularGoodRadius hu D k δ ε M (b + r • z) (r * q) := by
  have hsurj : Function.Surjective (fun y : E => b + r • y) := by
    intro y
    refine ⟨r⁻¹ • (y - b), ?_⟩
    simp [smul_smul, hr.ne']
  have hball (σ : ℝ) :
      ball z σ ⊆ (fun y : E => b + r • y) ⁻¹' Ω ↔
        ball (b + r • z) (r * σ) ⊆ Ω := by
    rw [← Metric.preimage_add_smul_ball b z hr σ]
    exact hsurj.preimage_subset_preimage_iff
  have henergy := regularizedDirichletEnergy_compAddSmul hu b z hr hq
  constructor
  · rintro ⟨hz, hwindow, he⟩
    refine ⟨hz, ?_, by rwa [henergy] at he⟩
    intro σ hσ hσΩ
    have hcancel : r * (σ / r) = σ := by field_simp [hr.ne']
    have hqσ : q / 2 ≤ σ / r := by
      apply (le_div_iff₀ hr).mpr
      nlinarith only [hσ]
    have hσball : ball z (σ / r) ⊆ (fun y : E => b + r • y) ⁻¹' Ω :=
      (hball (σ / r)).mpr (by simpa only [hcancel] using hσΩ)
    have hh := hwindow (σ / r) hqσ hσball
    have hk := isQuantitativelySymmetric_compAddSmul_iff hu k δ b z hr (σ / r)
    have hk1 := isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε b z hr (σ / r)
    rw [hcancel] at hk hk1
    exact ⟨hk.mp hh.1, fun hs => hh.2 (hk1.mpr hs)⟩
  · rintro ⟨hz, hwindow, he⟩
    refine ⟨hz, ?_, by rwa [henergy]⟩
    intro σ hσ hσΩ
    have hqσ : r * q / 2 ≤ r * σ := by
      have hh := mul_le_mul_of_nonneg_left hσ hr.le
      nlinarith only [hh]
    have hh := hwindow (r * σ) hqσ ((hball σ).mp hσΩ)
    have hk := isQuantitativelySymmetric_compAddSmul_iff hu k δ b z hr σ
    have hk1 := isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε b z hr σ
    exact ⟨hk.mpr hh.1, fun hs => hh.2 (hk1.mp hs)⟩

private theorem enlarged_source_eq_ball (o a : E) :
    (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball o 20 =
      ball ((1 / 2 : ℝ) • (o - a)) 10 := by
  have hcenter : a + (2 : ℝ) • ((1 / 2 : ℝ) • (o - a)) = o := by
    simp only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  have hh := Metric.preimage_add_smul_ball a ((1 / 2 : ℝ) • (o - a))
    (by norm_num : (0 : ℝ) < 2) 10
  simpa only [hcenter, show (2 : ℝ) * 10 = 20 by norm_num] using hh

private theorem enlarged_translation_energy
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E) (s : ℝ) :
    (∫ y in ball (0 : E) s, weakEnergyDensity
      (fun j => (hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)) y) =
      ∫ y in ball a s, weakEnergyDensity hu y := by
  have hpre : (fun y : E => a + (1 : ℝ) • y) ⁻¹' ball a s = ball 0 s := by
    simpa only [smul_zero, add_zero, one_mul] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 1) s
  simp_rw [weakEnergyDensity_compAddSmul]
  simp only [one_pow, one_mul]
  rw [← hpre, integral_comp_add_smul volume (weakEnergyDensity hu) a
    (by norm_num : (1 : ℝ) ≠ 0)]
  simp only [one_pow, inv_one, abs_one, one_smul]

private theorem enlarged_preimage_ten (a : E) :
    (fun y : E => a + (1 : ℝ) • y) ⁻¹' ball a 10 = ball 0 10 := by
  simpa only [smul_zero, add_zero, one_mul] using
    Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 1) 10

private theorem enlarged_translated_ball (a : E) (hball : ball a 10 ⊆ Ω) :
    ball (0 : E) 10 ⊆ (fun y : E => a + (1 : ℝ) • y) ⁻¹' Ω := by
  rw [← enlarged_preimage_ten a]
  exact preimage_mono hball

private def enlargedTranslatedWitness
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) (j : Fin n) :
    MemW1pWitness 2 (fun y => u (a + (1 : ℝ) • y) j) (ball (0 : E) 10) :=
  MemW1pWitness.restrict isOpen_ball (enlarged_translated_ball a hball)
    ((hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0))

private theorem enlarged_translated_stationary
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (hΩ : MeasurableSet Ω)
    (a : E) (hball : ball a 10 ⊆ Ω) (h : IsDomainStationary hu) :
    IsDomainStationary (enlargedTranslatedWitness hu a hball) := by
  exact (h.compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)).restrict
    (hΩ.preimage (by fun_prop)) isOpen_ball (enlarged_translated_ball a hball)

private theorem enlarged_translated_score
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) (P : Submodule ℝ E) (s : ℝ) :
    weakSymmetryEnergy (enlargedTranslatedWitness hu a hball) P 0 s =
      weakSymmetryEnergy hu P a s := by
  change weakSymmetryEnergy (fun j => (hu j).compAddSmul a
    (by norm_num : (1 : ℝ) ≠ 0)) P 0 s = _
  simpa only [smul_zero, add_zero, one_mul] using
    weakSymmetryEnergy_compAddSmul hu P a 0 (by norm_num : (0 : ℝ) < 1) s

private theorem enlarged_translated_radial
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω) (a : E)
    (hball : ball a 10 ⊆ Ω) :
    (∫ y in ball (0 : E) 10,
      ‖weakDifferential (enlargedTranslatedWitness hu a hball) y y‖ ^ 2) =
      ∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2 := by
  change (∫ y in ball (0 : E) 10, ‖weakDifferential (fun j =>
    (hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)) y y‖ ^ 2) = _
  simpa only [Real.one_rpow, one_mul] using
    integral_radial_weakEnergy_blowup hu a (by norm_num : (0 : ℝ) < 1) 10

/-- A same-plane score on the original radius-four ball and a small radius-ten
radial moment propagate to radius eight, uniformly in target and plane rank. -/
theorem exists_pos_weakSymmetryEnergy_enlarged_threshold (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (o : E)
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : E) (P₀ : Submodule ℝ E),
      IsDomainStationary hu → a ∈ ball o 1 →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < δ := by
  let C : ℝ := (10 / 8 : ℝ) ^ d
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨η, hη, hpropagate⟩ :=
    exists_pos_weakSymmetryEnergy_whole_ball_smallness_threshold (d := d) Λ
      (ε := δ / C) (div_pos hδ hC)
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ hstationary ha henergy hsmall hrad
  have h10 : ball a 10 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hh : dist a o < 1 := ha
    linarith only [hh]
  let hv := enlargedTranslatedWitness hu a h10
  have hvstationary := enlarged_translated_stationary hu measurableSet_ball a h10 hstationary
  have hscore := enlarged_translated_score hu a h10 P₀
  have hEeq : (∫ y in ball (0 : E) 10, weakEnergyDensity hv y) =
      ∫ y in ball a 10, weakEnergyDensity hu y :=
    enlarged_translation_energy hu a 10
  have hE : (∫ y in ball (0 : E) 10, weakEnergyDensity hv y) ≤ Λ := by
    rw [hEeq]
    exact (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall fun _ hy => h10 hy)).trans henergy
  have hIeq := enlarged_translated_radial hu a h10
  have hsmall₁ : weakSymmetryEnergy hv P₀ 0 4 < η := by rwa [hscore]
  have hrad₁ : (∫ y in ball (0 : E) 10, ‖weakDifferential hv y y‖ ^ 2) < η := by
    rwa [hIeq]
  have houter := hpropagate n (fun y => u (a + (1 : ℝ) • y)) hv P₀
    hvstationary hE hsmall₁ hrad₁
  rw [hscore] at houter
  change weakSymmetryEnergy hu P₀ a 8 < δ
  have hrestrict := weakSymmetryEnergy_le_scale_ratio hu P₀ a
    (r := 8) (R := 10) (by norm_num) (by norm_num) h10
  apply hrestrict.trans_lt
  change C * weakSymmetryEnergy hu P₀ a 10 < δ
  calc
    _ < C * (δ / C) := mul_lt_mul_of_pos_left houter hC
    _ = δ := by field_simp [hC.ne']

/-- A threshold chosen before the target, actual map, anchor and rank yields
the enlarged actual annular family. The inputs remain the original B20(o)
source, P-score on B4(a), and radial moment on B10(a). The proved SAME-plane
B8(a) score is retained in the output. The constructor uses
w(y)=u(a+2y) on its TRUE inverse-image source. Its Good-energy baseline M is
the original scalar passed by the caller, without translation or rescaling. -/
theorem exists_pos_enlarged_annular_reifenberg_threshold
    (Λ : ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * δ ≤ ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (o : E)
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : E) (P₀ : Submodule ℝ E) (k : ℕ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < δ ∧ ∀ M : ℝ,
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (annularGoodRadius hw (ball (0 : E) 3) k δ ε M) (P₀ : Set E)
      let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * δ / ε))
      let q := fun x r => if c x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : E → ℝ → AffineSubspace ℝ E,
        IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
          (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
            (AffineMap.homothety (0 : E) (1 / 2))) ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
          ∃ (z : E) (P : Submodule ℝ E),
            annularGoodRadius hu (ball a 6) k δ ε M
              (a + (2 : ℝ) • z) (2 * q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hu P (a + (2 : ℝ) • z)
              (2 * ((10 : ℝ) ^ 16 * r)) < δ ∧
            L x r = AffineSubspace.mk' z P := by
  obtain ⟨η, hη, hpropagate⟩ := exists_pos_weakSymmetryEnergy_enlarged_threshold (d := d) Λ hδ
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ k hstationary ha hP₀ henergy hsmall hrad
  have h8 := hpropagate n u o hu a P₀ hstationary ha henergy hsmall hrad
  refine ⟨h8, ?_⟩
  intro M
  have h10 : ball a 10 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hh : dist a o < 1 := ha
    linarith only [hh]
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Ωw := (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball o 20
  have hΩw : MeasurableSet Ωw := measurableSet_ball.preimage (by fun_prop)
  have hΩwb : Bornology.IsBounded Ωw := by
    rw [show Ωw = ball ((1 / 2 : ℝ) • (o - a)) 10 from enlarged_source_eq_ball o a]
    exact isBounded_ball
  have hballw : ball (0 : E) 4 ⊆ Ωw := by
    have hpre : (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball a 8 = ball 0 4 := by
      simpa only [smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using
        Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 4
    rw [← hpre]
    exact preimage_mono ((ball_subset_ball (by norm_num : (8 : ℝ) ≤ 10)).trans h10)
  have hglobalw : weakSymmetryEnergy hw P₀ 0 4 < δ := by
    have hh := weakSymmetryEnergy_compAddSmul hu P₀ a 0 (by norm_num : (0 : ℝ) < 2) 4
    simpa only [hw, hh, smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using h8
  obtain ⟨L, hF, hback, hfine⟩ := exists_annular_reifenberg_subspace_family
    (hstationary.compAddSmul a (by norm_num : (2 : ℝ) ≠ 0))
    hΩw hΩwb P₀ hP₀ hballw hglobalw hlocalize hcompare (Λ := M)
  refine ⟨L, hF, hback, ?_⟩
  intro x r hr hrR hcr
  obtain ⟨z, P, hg, hz, hq, hP, hs, he⟩ := hfine x r hr hrR hcr
  let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (annularGoodRadius hw (ball (0 : E) 3) k δ ε M) (P₀ : Set E)
  let q := if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
  have hq0 : 0 < q := by
    change dist z x < q / 2 at hz
    linarith only [hz, dist_nonneg (x := z) (y := x)]
  have hD : (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball a 6 = ball 0 3 := by
    simpa only [smul_zero, add_zero, show (2 : ℝ) * 3 = 6 by norm_num] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 3
  have hgphysical : annularGoodRadius hu (ball a 6) k δ ε M
      (a + (2 : ℝ) • z) (2 * q) := by
    apply (annularGoodRadius_compAddSmul_iff hu (ball a 6) k δ ε M a z
      (by norm_num : (0 : ℝ) < 2) hq0).mp
    simpa only [hw, hD] using hg
  have hscorephysical : weakSymmetryEnergy hu P (a + (2 : ℝ) • z)
      (2 * ((10 : ℝ) ^ 16 * r)) < δ := by
    have hh := weakSymmetryEnergy_compAddSmul hu P a z
      (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) ^ 16 * r)
    change weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < δ at hs
    rwa [hh] at hs
  exact ⟨z, P, hgphysical, hz, hq, hP, hscorephysical, he⟩


/-- The enlarged bounded-window construction. It uses the original source and
baseline and the same-P propagation threshold; the physical upper Good radius
is2, corresponding exactly to unit radius on the true pullback source. -/
theorem exists_pos_enlarged_windowed_annular_reifenberg_threshold
    (Λ : ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * δ ≤ ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (o : E)
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : E) (P₀ : Submodule ℝ E) (k : ℕ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < δ ∧ ∀ M : ℝ,
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)
      let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * δ / ε))
      let q := fun x r => if c x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : E → ℝ → AffineSubspace ℝ E,
        IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
          (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
            (AffineMap.homothety (0 : E) (1 / 2))) ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
          ∃ (z : E) (P : Submodule ℝ E),
            windowedAnnularGoodRadius hu (ball a 6) 2 k δ ε M
              (a + (2 : ℝ) • z) (2 * q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hu P (a + (2 : ℝ) • z)
              (2 * ((10 : ℝ) ^ 16 * r)) < δ ∧
            L x r = AffineSubspace.mk' z P := by
  obtain ⟨η, hη, hpropagate⟩ := exists_pos_weakSymmetryEnergy_enlarged_threshold (d := d) Λ hδ
  refine ⟨η, hη, ?_⟩
  intro n u o hu a P₀ k hstationary ha hP₀ henergy hsmall hrad
  have h8 := hpropagate n u o hu a P₀ hstationary ha henergy hsmall hrad
  refine ⟨h8, ?_⟩
  intro M
  have h10 : ball a 10 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hh : dist a o < 1 := ha
    linarith only [hh]
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Ωw := (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball o 20
  have hΩw : MeasurableSet Ωw := measurableSet_ball.preimage (by fun_prop)
  have hΩwb : Bornology.IsBounded Ωw := by
    rw [show Ωw = ball ((1 / 2 : ℝ) • (o - a)) 10 from enlarged_source_eq_ball o a]
    exact isBounded_ball
  have hballw : ball (0 : E) 4 ⊆ Ωw := by
    have hpre : (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball a 8 = ball 0 4 := by
      simpa only [smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using
        Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 4
    rw [← hpre]
    exact preimage_mono ((ball_subset_ball (by norm_num : (8 : ℝ) ≤ 10)).trans h10)
  have hglobalw : weakSymmetryEnergy hw P₀ 0 4 < δ := by
    have hh := weakSymmetryEnergy_compAddSmul hu P₀ a 0 (by norm_num : (0 : ℝ) < 2) 4
    simpa only [hw, hh, smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using h8
  obtain ⟨L, hF, hback, hfine⟩ := exists_windowed_annular_reifenberg_subspace_family
    (hstationary.compAddSmul a (by norm_num : (2 : ℝ) ≠ 0))
    hΩw hΩwb P₀ hP₀ hballw hglobalw hlocalize hcompare (Λ := M)
  refine ⟨L, hF, hback, ?_⟩
  intro x r hr hrR hcr
  obtain ⟨z, P, hg, hz, hq, hP, hs, he⟩ := hfine x r hr hrR hcr
  let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hw (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)
  let q := if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
  have hq0 : 0 < q := by
    change dist z x < q / 2 at hz
    linarith only [hz, dist_nonneg (x := z) (y := x)]
  have hD : (fun y : E => a + (2 : ℝ) • y) ⁻¹' ball a 6 = ball 0 3 := by
    simpa only [smul_zero, add_zero, show (2 : ℝ) * 3 = 6 by norm_num] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 3
  have hgphysical : windowedAnnularGoodRadius hu (ball a 6) 2 k δ ε M
      (a + (2 : ℝ) • z) (2 * q) := by
    have hh := (windowedAnnularGoodRadius_compAddSmul_iff hu (ball a 6) 1 k δ ε M a z
      (by norm_num : (0 : ℝ) < 2) hq0).mp (by simpa only [hw, hD] using hg)
    simpa only [mul_one] using hh
  have hscorephysical : weakSymmetryEnergy hu P (a + (2 : ℝ) • z)
      (2 * ((10 : ℝ) ^ 16 * r)) < δ := by
    have hh := weakSymmetryEnergy_compAddSmul hu P a z
      (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) ^ 16 * r)
    change weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < δ at hs
    rwa [hh] at hs
  exact ⟨z, P, hgphysical, hz, hq, hP, hscorephysical, he⟩

end DeGiorgi
end
