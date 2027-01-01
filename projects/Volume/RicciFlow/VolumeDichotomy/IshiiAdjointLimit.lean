/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IshiiDistributionPairing

/-! # Removing the positive definite perturbation inside the adjoint pairing -/
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private abbrev I (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)

theorem ishiiEuclideanAdjoint_test_support (A : ℝ × E → Matrix (I E) (I E) ℝ)
    (β : ℝ × E → I E → ℝ) (φ : ℝ × E → ℝ) :
    tsupport (positiveSourceIshiiEuclideanAdjoint A β φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  have hz : φ =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hmul (g : ℝ × E → ℝ) : (fun q => g q * φ q) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hz] with q hq
    simp only [hq, mul_zero]
  apply hp
  simp only [positiveSourceIshiiEuclideanAdjoint, ((hmul _).fderiv (𝕜 := ℝ)).fderiv_eq,
    (hmul _).fderiv_eq (𝕜 := ℝ), hz.fderiv_eq (𝕜 := ℝ), fderiv_const_apply,
    fderiv_fun_const, fderiv_zero, Pi.zero_apply,
    zero_apply, Finset.sum_const_zero, neg_zero, sub_zero]

theorem continuous_ishiiEuclideanAdjoint_test {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {A : ℝ × E → Matrix (I E) (I E) ℝ} {β : ℝ × E → I E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A x i j) Ω)
    (hβ : ∀ i, ContDiffOn ℝ 1 (fun x => β x i) Ω)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ Ω) :
    Continuous (positiveSourceIshiiEuclideanAdjoint A β φ) := by
  have ha (i j) : ContDiff ℝ 2 (fun p => A p i j * φ p) :=
    ((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ (tsupport_mul_subset_right.trans hs)
  have hb i : ContDiff ℝ 1 (fun p => β p i * φ p) :=
    ((hβ i).mul (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hs)
  unfold positiveSourceIshiiEuclideanAdjoint
  apply Continuous.sub _ ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  apply Continuous.sub _ (continuous_finsetSum _ fun i _ =>
    ((hb i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  apply Continuous.neg
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((((ha i j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const

private theorem ishii_test_add_identity {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {A : ℝ × E → Matrix (I E) (I E) ℝ} (β : ℝ × E → I E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A x i j) Ω)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ Ω) (ν : ℝ) (p : ℝ × E) :
    positiveSourceIshiiEuclideanAdjoint (fun q => A q + ν • 1) β φ p =
      positiveSourceIshiiEuclideanAdjoint A β φ p -
        ν * ∑ i : I E, fderiv ℝ (fderiv ℝ φ) p (0, chartModelBasis E i)
          (0, chartModelBasis E i) := by
  classical
  let d (i : I E) : ℝ × E := (0, chartModelBasis E i)
  have hentry (i j : I E) :
      fderiv ℝ (fderiv ℝ (fun q => (A q + ν • 1) i j * φ q)) p (d j) (d i) =
      fderiv ℝ (fderiv ℝ (fun q => A q i j * φ q)) p (d j) (d i) +
        (ν * (1 : Matrix (I E) (I E) ℝ) i j) * fderiv ℝ (fderiv ℝ φ) p (d j) (d i) := by
    let ψ := fun q => A q i j * φ q
    let c := ν * (1 : Matrix (I E) (I E) ℝ) i j
    have hψ : ContDiff ℝ 2 ψ := ((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hs)
    have heq : (fun q => (A q + ν • 1) i j * φ q) = ψ + c • φ := by
      funext q
      simp only [ψ, c, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_mul]
    have hd : fderiv ℝ (ψ + c • φ) = fderiv ℝ ψ + c • fderiv ℝ φ := by
      funext z
      rw [fderiv_add (hψ.differentiable (by norm_num) z)
        ((hφ.differentiable (by norm_num) z).const_smul c), fderiv_const_smul_field]
      rfl
    rw [heq, hd, fderiv_add ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) p)
      (((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).const_smul c),
      fderiv_const_smul_field]
    rfl
  change -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => (A q + ν • 1) i j * φ q)) p (d j) (d i)) -
    _ - _ = _
  simp_rw [hentry, Finset.sum_add_distrib]
  simp [Matrix.one_apply, mul_ite, ite_mul, ← Finset.mul_sum, positiveSourceIshiiEuclideanAdjoint,
    d]
  ring

/-- A uniform lower bound on the spatial trace of upper tests permits a
positive identity perturbation and passage back to the semidefinite matrix.
The trace bound is used for a fixed regularization scale. -/
theorem ishii_integral_le_of_upper_tests_with_trace_bound
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {A : ℝ × E → Matrix (I E) (I E) ℝ}
    {β : ℝ × E → I E → ℝ} (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A x i j) Ω)
    (hp : ∀ x ∈ Ω, (A x).PosSemidef) (hβ : ∀ i, ContDiffOn ℝ 1 (fun x => β x i) Ω)
    {u r : ℝ × E → ℝ} (hu : LocallyLipschitzOn Ω u) (hr : LocallyLipschitzOn Ω r)
    (C : ℝ) (hsub : ∀ x ∈ Ω, ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ →
      IsLocalMax (fun z => u z - ψ z) x →
      positiveSourceIshiiEuclideanOperator A β ψ x ≤ r x ∧
        -C ≤ ∑ i : I E, fderiv ℝ (fderiv ℝ ψ) x (0, chartModelBasis E i) (0, chartModelBasis E i))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (h0 : ∀ p, 0 ≤ φ p) :
    (∫ p, u p * positiveSourceIshiiEuclideanAdjoint A β φ p - r p * φ p
      ∂((volume : Measure ℝ).prod (modelHaar (E := E)))) ≤ 0 := by
  classical
  let μ := (volume : Measure ℝ).prod (modelHaar (E := E))
  let adj := positiveSourceIshiiEuclideanAdjoint A β φ
  let tr := fun p : ℝ × E => ∑ i : I E,
    fderiv ℝ (fderiv ℝ φ) p (0, chartModelBasis E i) (0, chartModelBasis E i)
  let original := fun p => u p * adj p - r p * φ p
  let error := fun p => u p * tr p + C * φ p
  have hprod (g w : ℝ × E → ℝ) (hg : ContinuousOn g Ω) (hw : Continuous w)
      (hsw : tsupport w ⊆ tsupport φ) : Integrable (fun p => g p * w p) μ :=
    ((hg.mul hw.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans (hsw.trans hs))).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := g) (f' := w)
          (hc.of_isClosed_subset (isClosed_tsupport _) hsw))
  have horig : Integrable original μ :=
    (hprod u adj hu.continuousOn (continuous_ishiiEuclideanAdjoint_test hΩ hA hβ hφ hs)
      (ishiiEuclideanAdjoint_test_support A β φ)).sub
      (hprod r φ hr.continuousOn hφ.continuous Subset.rfl)
  have herr : Integrable error μ := by
    apply Integrable.add _ ((hφ.continuous.integrable_of_hasCompactSupport hc).const_mul C)
    have hexp (p : ℝ × E) : u p * tr p = ∑ i : I E, u p *
        fderiv ℝ (fderiv ℝ φ) p (0, chartModelBasis E i) (0, chartModelBasis E i) :=
          Finset.mul_sum ..
    simp_rw [hexp]
    apply integrable_finsetSum
    intro i _
    apply hprod _ _ hu.continuousOn
    · exact (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const
    · exact (tsupport_comp_subset (g := fun L : (ℝ × E) →L[ℝ] ℝ =>
        L (0, chartModelBasis E i)) rfl _).trans
        ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_subset ℝ))
  have hb (ν : ℝ) (hν : 0 < ν) : (∫ p, original p ∂μ) - ν * ∫ p, error p ∂μ ≤ 0 := by
    let A' := fun p => A p + ν • (1 : Matrix (I E) (I E) ℝ)
    have hA' (i j) : ContDiffOn ℝ 2 (fun p => A' p i j) Ω :=
      (hA i j).add contDiffOn_const
    have hp' (x) (hx : x ∈ Ω) : (A' x).PosDef :=
      Matrix.PosDef.posSemidef_add (hp x hx) (Matrix.PosDef.one.smul hν)
    have h := ishii_integral_le_of_regularized_upper_tests hΩ hA' hp' hβ hu
      (hr.add (LipschitzWith.const (ν * C)).locallyLipschitz.locallyLipschitzOn)
      (fun x hx ψ hψ hm => by
        obtain ⟨hvis, htrace⟩ := hsub x hx ψ hψ hm
        unfold positiveSourceIshiiEuclideanOperator at hvis ⊢
        simp only [A', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
        linarith only [hvis, mul_le_mul_of_nonneg_left htrace hν.le]) hφ hc hs h0
    have heq : (fun p => u p * positiveSourceIshiiEuclideanAdjoint A' β φ p -
        (r p + ν * C) * φ p) = fun p => original p - ν * error p := by
      funext p
      rw [show positiveSourceIshiiEuclideanAdjoint A' β φ p = adj p - ν * tr p from
        ishii_test_add_identity hΩ β hA hφ hs ν p]
      dsimp only [original, error]
      ring
    change (∫ p, u p * positiveSourceIshiiEuclideanAdjoint A' β φ p -
      (r p + ν * C) * φ p ∂μ) ≤ 0 at h
    rw [heq, integral_sub horig (herr.const_mul ν), integral_const_mul] at h
    exact h
  have hlim : Tendsto (fun ν : ℝ => (∫ p, original p ∂μ) - ν * ∫ p, error p ∂μ)
      (𝓝[>] 0) (𝓝 (∫ p, original p ∂μ)) := by
    have hcont : Continuous (fun ν : ℝ => (∫ p, original p ∂μ) - ν * ∫ p, error p ∂μ) := by
      fun_prop
    simpa only [zero_mul, sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ν hν using hb ν hν

end RicciFlow.VolumeDichotomy
