/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.FirstOrderSourceJets

/-! # Differentiated normalized PDE with separate directional source jets -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Differentiate the same normalized PDE using only the supplied directional source jet. -/
def normalizedSpatialSourceJetContract {n : ℕ} (m : ℕ) (l : Fin n)
    (a b : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
  let Ω := Ioo a b ×ˢ O
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J HJ DHJ : List (JetDirection n) → Lp ℝ 2 μ)
      (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ),
      HasProductWeakJet (m + 1) μ Ω (J []) J →
      HasProductWeakJet m μ Ω (HJ []) HJ →
      HasProductWeakJet m μ Ω (DHJ []) DHJ →
      HasProductWeakDerivative μ Ω (DHJ []) (HJ []) (some l) →
      (∀ z, z.length ≤ m → ∀ i j,
        HasProductWeakDerivative μ Ω (Hess z i j) (J (some i :: z)) (some j)) →
      (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * J [] p * fderiv ℝ φ p (jetDirection none) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * J [some i] p *
            fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
          ∫ p, (ρ p * HJ [] p + coefficientJet ρ [none] p * J [] p) * φ p ∂μ) →
      ∃ NJ : List (JetDirection n) → Lp ℝ 2 μ,
        HasProductWeakJet m μ Ω (NJ []) NJ ∧
        productJetNormSq m NJ ≤ C *
          (productJetNormSq (m + 1) J + productJetNormSq m HJ +
            productJetNormSq m DHJ + ∑ i, ∑ j, productJetNormSq m (fun z => Hess z i j)) ∧
        (NJ [] =ᵐ[μ] fun p => DHJ [] p +
          ((ρ p)⁻¹ * coefficientJet ρ [some l] p) * HJ [] p +
          (∑ i, ∑ j,
            (((ρ p)⁻¹ * coefficientJet (A i j) [some l] p) * Hess [] i j p +
              ((ρ p)⁻¹ * coefficientJet (A i j) [some j, some l] p) * J [some i] p)) -
          ((ρ p)⁻¹ * coefficientJet ρ [some l] p) * J [none] p) ∧
        (∀ i, HasProductWeakDerivative μ Ω (Hess [] i l) (J [some l]) (some i)) ∧
        ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, ρ p * J [some l] p * fderiv ℝ φ p (jetDirection none) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * Hess [] i l p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
            ∫ p, (ρ p * NJ [] p + coefficientJet ρ [none] p * J [some l] p) * φ p ∂μ

open private finite_weighted_jet from RicciFlow.Analysis.Sobolev.FirstOrderSourceJets
open private coefficientJet_neg coefficient_jet_smooth coefficient_jet_bounded_on_cylinder
  finite_coefficient_source product_weak_jet_shift product_weak_jet_of_self
  productJetNormSq_shift_bound productJetNormSq_nonneg wordCount wordCount_nonneg
  hessian_jet_weak product_measure_ae_interior normalized_derivative_equation
  product_weak_derivative_comm from RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private abbrev SourceIndex (n : ℕ) := Option (Bool ⊕ ((Fin n × Fin n) × Bool))

private lemma constant_jet {n : ℕ} (r : ℝ) (z : List (JetDirection n)) :
    ∃ s : ℝ, coefficientJet (fun _ : ℝ × EuclideanSpace ℝ (Fin n) => r) z = fun _ => s := by
  induction z with
  | nil => exact ⟨r, rfl⟩
  | cons d z ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨0, ?_⟩
    simp [coefficientJet, hs]

private lemma commutator_jet {n : ℕ} (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    (q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (a ax : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hq : ContDiffOn ℝ ∞ q Ω) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hax : ∀ i j, ContDiffOn ℝ ∞ (ax i j) Ω)
    (hqB : ∀ z, MemLp (coefficientJet q z) ∞ μ)
    (haB : ∀ i j z, MemLp (coefficientJet (a i j) z) ∞ μ)
    (haxB : ∀ i j z, MemLp (coefficientJet (ax i j) z) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J HJ DHJ : List (JetDirection n) → Lp ℝ 2 μ)
      (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ),
      HasProductWeakJet (m + 1) μ Ω (J []) J →
      HasProductWeakJet m μ Ω (HJ []) HJ →
      HasProductWeakJet m μ Ω (DHJ []) DHJ →
      (∀ i j, HasProductWeakJet m μ Ω (Hess [] i j) (fun z => Hess z i j)) →
      ∃ K : List (JetDirection n) → Lp ℝ 2 μ,
        HasProductWeakJet m μ Ω (K []) K ∧
        productJetNormSq m K ≤ C *
          (productJetNormSq (m + 1) J + productJetNormSq m HJ +
            productJetNormSq m DHJ + ∑ i, ∑ j, productJetNormSq m (fun z => Hess z i j)) ∧
        (K [] =ᵐ[μ] fun p => DHJ [] p + q p * HJ [] p +
          (∑ i, ∑ j, (a i j p * Hess [] i j p + ax i j p * J [some i] p)) -
            q p * J [none] p) := by
  classical
  let B : SourceIndex n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ
    | none => fun _ => 1
    | some (.inl false) => q
    | some (.inl true) => fun p => -q p
    | some (.inr ((i, j), false)) => a i j
    | some (.inr ((i, j), true)) => ax i j
  have hBs (k) : ContDiffOn ℝ ∞ (B k) Ω := by
    rcases k with _ | (b | ⟨⟨i, j⟩, b⟩)
    · exact contDiffOn_const
    · cases b
      · exact hq
      · exact hq.neg
    · cases b
      · exact ha i j
      · exact hax i j
  have hBB (k z) : MemLp (coefficientJet (B k) z) ∞ μ := by
    rcases k with _ | (b | ⟨⟨i, j⟩, b⟩)
    · obtain ⟨r, hr⟩ := constant_jet (n := n) 1 z
      change MemLp (coefficientJet (fun _ => (1 : ℝ)) z) ∞ μ
      rw [hr]
      exact memLp_top_const r
    · cases b
      · exact hqB z
      · change MemLp (coefficientJet (fun p => -q p) z) ∞ μ
        rw [coefficientJet_neg]
        exact (hqB z).neg
    · cases b
      · exact haB i j z
      · exact haxB i j z
  obtain ⟨C, hC, hjet⟩ := finite_weighted_jet m μ Ω hΩ B hBs hBB
  obtain ⟨_Cf, _hCf, hf⟩ := finite_coefficient_source B (fun k => hBB k [])
  let W := wordCount n m
  have hW : 0 ≤ W := wordCount_nonneg n m
  refine ⟨C * (Fintype.card (SourceIndex n) : ℝ) * (1 + W), by positivity, ?_⟩
  intro J HJ DHJ Hess hJ hHJ hDHJ hH
  let Y : SourceIndex n → List (JetDirection n) → Lp ℝ 2 μ
    | none => DHJ
    | some (.inl false) => HJ
    | some (.inl true) => fun z => J (none :: z)
    | some (.inr ((i, j), false)) => fun z => Hess z i j
    | some (.inr ((i, _j), true)) => fun z => J (some i :: z)
  have hY (k) : HasProductWeakJet m μ Ω (Y k []) (Y k) := by
    rcases k with _ | (b | ⟨⟨i, j⟩, b⟩)
    · exact hDHJ
    · cases b
      · exact hHJ
      · exact product_weak_jet_shift hΩ hμΩ J hJ none
    · cases b
      · exact hH i j
      · exact product_weak_jet_shift hΩ hμΩ J hJ (some i)
  obtain ⟨F, hF, _hFn⟩ := hf (fun k => Y k [])
  obtain ⟨K, hK, hKn⟩ := hjet (fun k => Y k []) Y F hY hF
  refine ⟨K, product_weak_jet_of_self hK, ?_, ?_⟩
  · let Z := productJetNormSq (m + 1) J + productJetNormSq m HJ +
      productJetNormSq m DHJ + ∑ i, ∑ j, productJetNormSq m (fun z => Hess z i j)
    have hHs : 0 ≤ ∑ i, ∑ j, productJetNormSq m (fun z => Hess z i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => productJetNormSq_nonneg _ _
    have hj := productJetNormSq_nonneg (m + 1) J
    have hh := productJetNormSq_nonneg m HJ
    have hd := productJetNormSq_nonneg m DHJ
    have hZ : 0 ≤ Z := by dsimp only [Z]; linarith only [hj, hh, hd, hHs]
    have hJZ : productJetNormSq (m + 1) J ≤ Z := by
      dsimp only [Z]; linarith only [hh, hd, hHs]
    have hHZ : productJetNormSq m HJ ≤ Z := by
      dsimp only [Z]; linarith only [hj, hd, hHs]
    have hDZ : productJetNormSq m DHJ ≤ Z := by
      dsimp only [Z]; linarith only [hj, hh, hHs]
    have hHessZ (i j) : productJetNormSq m (fun z => Hess z i j) ≤ Z := by
      have h₁ := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => productJetNormSq m (fun z => Hess z i j))
        (fun _ _ => productJetNormSq_nonneg _ _) (Finset.mem_univ j)
      have h₂ := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => ∑ j, productJetNormSq m (fun z => Hess z i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _)
        (Finset.mem_univ i)
      have h₃ := h₁.trans h₂
      dsimp only [Z]
      linarith only [h₃, hj, hh, hd]
    have hZup : Z ≤ (1 + W) * Z := by nlinarith only [hW, hZ]
    have hshift (d) : productJetNormSq m (fun z => J (d :: z)) ≤ (1 + W) * Z := by
      have hb := (productJetNormSq_shift_bound J m d).trans
        (mul_le_mul_of_nonneg_left hJZ hW)
      change productJetNormSq m (fun z => J (d :: z)) ≤ W * Z at hb
      nlinarith only [hb, hZ]
    have hrow (k) : productJetNormSq m (Y k) ≤ (1 + W) * Z := by
      rcases k with _ | (b | ⟨⟨i, j⟩, b⟩)
      · exact hDZ.trans hZup
      · cases b
        · exact hHZ.trans hZup
        · exact hshift none
      · cases b
        · exact (hHessZ i j).trans hZup
        · exact hshift (some i)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hrow k)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    exact (hKn.trans (mul_le_mul_of_nonneg_left hs hC)).trans_eq (by
      dsimp only [Z]; ring)
  · filter_upwards [hK.1, hF] with p hp hq
    rw [hp, hq]
    simp only [B, Y, Fintype.sum_option, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_bool, one_mul, Finset.sum_add_distrib]
    ring

/-- Construct the normalized equation and source jet of the actual spatial derivative. -/
theorem normalized_spatial_source_jets {n : ℕ} (m : ℕ) (l : Fin n) (a b : ℝ)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (Γ : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΓ : IsOpen Γ)
    (hsub : Icc a b ×ˢ closure O ⊆ Γ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Γ) (hne : ∀ p ∈ Γ, ρ p ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Γ) :
    normalizedSpatialSourceJetContract m l a b O ρ A := by
  unfold normalizedSpatialSourceJetContract
  let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
  let Ω := Ioo a b ×ˢ O
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hO
  have hopen : Ω ⊆ Γ := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have hμΩ : ∀ᵐ p ∂μ, p ∈ Ω := product_measure_ae_interior hO.measurableSet
  let q := fun p => (ρ p)⁻¹ * coefficientJet ρ [some l] p
  let da := fun i j p => (ρ p)⁻¹ * coefficientJet (A i j) [some l] p
  let dax := fun i j p => (ρ p)⁻¹ * coefficientJet (A i j) [some j, some l] p
  have hq : ContDiffOn ℝ ∞ q Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ hρ [some l])
  have hda (i j) : ContDiffOn ℝ ∞ (da i j) Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ (hA i j) [some l])
  have hdax (i j) : ContDiffOn ℝ ∞ (dax i j) Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ (hA i j) [some j, some l])
  have hqB (z) : MemLp (coefficientJet q z) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub hq z
  have hdaB (i j z) : MemLp (coefficientJet (da i j) z) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub (hda i j) z
  have hdaxB (i j z) : MemLp (coefficientJet (dax i j) z) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub (hdax i j) z
  have hρB (z) : MemLp (coefficientJet ρ z) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub hρ z
  obtain ⟨C, hC, hsource⟩ := commutator_jet m μ Ω hΩ hμΩ q da dax (hq.mono hopen)
    (fun i j => (hda i j).mono hopen) (fun i j => (hdax i j).mono hopen) hqB hdaB hdaxB
  refine ⟨C, hC, ?_⟩
  intro J HJ DHJ Hess hJ hHJ hDHJ hDH hH hbase
  obtain ⟨NJ, hNJ, hn, he⟩ := hsource J HJ DHJ Hess hJ hHJ hDHJ
    (fun i j => hessian_jet_weak hΩ hμΩ J Hess hJ hH i j)
  have hfirst (d) := hJ.2 [] (by simp) d
  have hH₀ (i j) := hH [] (by simp) i j
  refine ⟨NJ, hNJ, hn, he, fun i =>
    product_weak_derivative_comm (hfirst (some i)) (hfirst (some l)) (hH₀ i l), ?_⟩
  exact normalized_derivative_equation hΩ hμΩ ρ A (some l) (hρ.mono hopen)
    (fun i j => (hA i j).mono hopen) (fun p hp => hne p (hopen hp))
    (hρB []) (hρB [some l]) (hρB [none]) (hρB [some l, none])
    (J []) (J [some l]) (J [none]) (HJ []) (DHJ []) (NJ [])
    (fun i => J [some i]) (fun i => Hess [] i l) (Hess [])
    (hfirst (some l)) (hfirst none) (fun i => hH₀ i l) hH₀ hDH he hbase

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
