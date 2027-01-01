/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffAdjointProduct
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffSpacetimePairing
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support

/-! # Removal of all spatial cutoff terms in the actual adjoint heat pairing -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private def VanishingIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (F n) μ) ∧ Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 0)

private theorem VanishingIntegral.add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : ℕ → X → ℝ} (f : VanishingIntegral μ F) (g : VanishingIntegral μ G) :
    VanishingIntegral μ (fun n z => F n z + G n z) := by
  refine ⟨?_,?_⟩
  · filter_upwards [f.1,g.1] with n hf hg using hf.add hg
  · have eq : (fun n => ∫ z, F n z + G n z ∂μ) =ᶠ[atTop]
        fun n => (∫ z, F n z ∂μ) + ∫ z, G n z ∂μ := by
      filter_upwards [f.1,g.1] with n hf hg using integral_add hf hg
    exact (tendsto_congr' eq).mpr (by simpa only [add_zero] using f.2.add g.2)

private theorem VanishingIntegral.neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} (f : VanishingIntegral μ F) : VanishingIntegral μ (fun n z => -F n z) := by
  refine ⟨f.1.mono fun _ hi => hi.neg,?_⟩
  simpa only [integral_neg,neg_zero] using f.2.neg

private theorem VanishingIntegral.sum {X I : Type*} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    {F : I → ℕ → X → ℝ} (h : ∀ i, VanishingIntegral μ (F i)) :
    VanishingIntegral μ (fun n z => ∑ i, F i n z) := by
  classical
  have sumOn (s : Finset I) : VanishingIntegral μ (fun n z => ∑ i ∈ s, F i n z) := by
    induction s using Finset.induction_on with
    | empty => simp [VanishingIntegral]
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (h i).add ih
  exact sumOn Finset.univ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private abbrev I (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)

/-- The adjoint is the exact distributional operator used by the parabolic Weyl theorem.
Its coefficients need only be smooth on the open test domain. The weak field can be any
measurable function bounded on the support of this particular test. -/
theorem spatial_cutoff_adjoint_pairing_tendsto_zero
    {ν : Measure E} [SFinite ν] {Ω : Set (ℝ × E)} (op : IsOpen Ω)
    {A : ℝ × E → Matrix (I E) (I E) ℝ} {β : ℝ × E → I E → ℝ}
    (smoothA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω)
    (smoothB : ∀ i, ContDiffOn ℝ ∞ (fun p => β p i) Ω)
    {φ : ℝ × E → ℝ} (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) {u : ℝ × E → ℝ}
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∃ B, ∀ z ∈ tsupport φ, ‖u z‖ ≤ B)
    {h : ℕ → E → ℝ} (sh : ∀ n, ContDiff ℝ ∞ (h n))
    (jets : ∀ v w : E,
      let cost n x := ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ + ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖
      (∀ᶠ n in atTop, Integrable (cost n) ν) ∧
        Tendsto (fun n => ∫ x, cost n x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u z * positiveSourceIshiiEuclideanAdjoint A β
      (fun p => φ p * h n p.2) z ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).prod ν
  let coeff (a : ℝ × E → ℝ) := fun z => a z * φ z
  have sc (a : ℝ × E → ℝ) (sa : ContDiffOn ℝ ∞ a Ω) : ContDiff ℝ ∞ (coeff a) :=
    (sa.mul smooth.contDiffOn).contDiff_of_tsupport_subset op (tsupport_mul_subset_right.trans sub)
  have sup (a : ℝ × E → ℝ) : tsupport (coeff a) ⊆ tsupport φ := tsupport_mul_subset_right
  have pair (a : ℝ × E → ℝ) (ca : Continuous a) (inside : tsupport a ⊆ tsupport φ) (v w : E)
      (d : ℕ → E → ℝ) (md : ∀ n, Measurable (d n))
      (bd : ∀ n x, ‖d n x‖ ≤ ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ +
        ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖) :
      VanishingIntegral μ (fun n z => u z * a z * d n z.2) := by
    obtain ⟨B,b⟩ := bounded
    exact spatial_cutoff_pairing_tendsto_zero ca
      (compact.of_isClosed_subset (isClosed_tsupport _) inside) meas
      ⟨B,fun z hz => b z (inside hz)⟩ md bd (jets v w).1 (jets v w).2
  have p0 (a) (ca : Continuous a) (inside : tsupport a ⊆ tsupport φ) :=
    pair a ca inside 0 0 h (fun n => (sh n).continuous.measurable)
      (fun _ _ => (le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_add_of_nonneg_right (norm_nonneg _)))
  have p1 (a) (ca : Continuous a) (inside : tsupport a ⊆ tsupport φ) (v : E) :=
    pair a ca inside v 0 (fun n x => fderiv ℝ (h n) x v)
      (fun n => (((sh n).continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
      (fun _ _ => (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_add_of_nonneg_right (norm_nonneg _)))
  have p2 (a) (ca : Continuous a) (inside : tsupport a ⊆ tsupport φ) (v w : E) :=
    pair a ca inside v w (fun n x => fderiv ℝ (fderiv ℝ (h n)) x v w)
      (fun n => (((((sh n).fderiv_right (m := 1) (by simp)).continuous_fderiv
        (by norm_num)).clm_apply continuous_const).clm_apply continuous_const).measurable)
      (fun _ _ => le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  let e := chartModelBasis E
  have term2 (i j : I E) : VanishingIntegral μ (fun n z => u z * fderiv ℝ
      (fderiv ℝ (fun p => A p i j * (φ p * h n p.2))) z (0,e j) (0,e i)) := by
    let a := coeff (fun p => A p i j)
    have sa := sc _ (smoothA i j)
    have su := sup (fun p => A p i j)
    let v : ℝ × E := (0,e j)
    let w : ℝ × E := (0,e i)
    have dd := p0 (fun z => fderiv ℝ (fderiv ℝ a) z v w)
      ((((sa.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const)
      ((tsupport_comp_subset (g := fun L : (ℝ × E) →L[ℝ] ℝ => L w) rfl _).trans
        ((tsupport_fderiv_apply_subset ℝ v).trans ((tsupport_fderiv_subset ℝ).trans su)))
    have val := p2 a sa.continuous su (e j) (e i)
    have one (v' : ℝ × E) (w' : E) := p1 (fun z => fderiv ℝ a z v')
      ((sa.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset ℝ v').trans su) w'
    convert (((dd.add val).add (one w (e j))).add (one v (e i))) using 1
    ext n z
    rw [show (fun p => A p i j * (φ p * h n p.2)) = fun p => a p * h n p.2 from
      funext fun p => (mul_assoc ..).symm,spatial_cutoff_second_derivative _ _ sa (sh n)]
    dsimp [v,w]
    ring
  have term1 (a : ℝ × E → ℝ) (sa : ContDiff ℝ ∞ a) (su : tsupport a ⊆ tsupport φ)
      (v : ℝ × E) : VanishingIntegral μ
        (fun n z => u z * fderiv ℝ (fun p => a p * h n p.2) z v) := by
    have first := p1 a sa.continuous su v.2
    have value := p0 (fun z => fderiv ℝ a z v)
      ((sa.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset ℝ v).trans su)
    convert first.add value using 1
    ext n z
    rw [spatial_cutoff_first_derivative _ _ sa (sh n)]
    ring
  have drift (k : I E) : VanishingIntegral μ (fun n z => u z *
      fderiv ℝ (fun p => β p k * (φ p * h n p.2)) z (0,e k)) := by
    simpa only [coeff,mul_assoc] using term1 (coeff (fun p => β p k)) (sc _ (smoothB k))
      (sup _) (0,e k)
  have total := (((VanishingIntegral.sum fun i => VanishingIntegral.sum (term2 i)).neg.add
    (VanishingIntegral.sum drift).neg).add (term1 φ smooth Subset.rfl (1,0)).neg).2
  simpa only [positiveSourceIshiiEuclideanAdjoint,mul_add,mul_sub,mul_neg,Finset.mul_sum,
    sub_eq_add_neg,e]
    using total

end RicciFlow.VolumeDichotomy
