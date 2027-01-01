/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.CountableLipschitzCover
import HarmonicMaps.Geometry.Reifenberg.ParametrizationDistortion
import HarmonicMaps.Geometry.Reifenberg.CoherenceContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# Rectifiability from the actual coherence Dini integral

The same constructed parametrization is Lipschitz on each finite integral level.
Global extensions cover that locus literally. Genuine local integrated coherence
then makes its image complement null for an arbitrary image measure. The book's
Hausdorff measure is a specialization; no volume or Sobolev conclusion is asserted.
Source: Chapter6 `p:reifenberg:finite_dini_cover` and
`c:reifenberg:local_dini_rectifiable`, complete working revision2026-10-26-v97.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- A level bound for the actual full weighted lower integral bounds every
ordinary positive-radius tail above the stopping scale. The full integral
may start at zero. No measurability in the base point is needed. -/
private theorem integral_sq_coherenceError_div_le_of_full_lintegral_le
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A r R : ℝ} {B : ℝ≥0}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hr : 0 < r) (hcr : c x ≤ r)
    (hB : (∫⁻ s in Icc (c x) R,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B) :
    (∫ s in Icc r R,
      (Reifenberg.coherenceError (ball 0 1) c L x s A).toReal ^ 2 / s) ≤ (B : ℝ) := by
  have hsub : Icc r R ⊆ Icc (c x) R := fun _ hs => ⟨hcr.trans hs.1, hs.2⟩
  have htail := (lintegral_mono_set hsub (f := fun s =>
    Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2)
      (μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))).trans hB
  rw [hF.lintegral_sq_coherenceError_eq_ofReal_integral hδ hx hA hAmax hr hcr] at htail
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp htail

/-- Positive cutoff makes the full weighted square-coherence integral finite.
This statement does not extend to zero cutoff without an analytic hypothesis. -/
private theorem lintegral_sq_coherenceError_lt_top_of_cutoff_pos
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hc : 0 < c x) :
    (∫⁻ s in Icc (c x) R, Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
  rw [hF.lintegral_sq_coherenceError_eq_ofReal_integral hδ hx hA hAmax hc le_rfl]
  exact ENNReal.ofReal_lt_top

end IsReifenbergSubspaceFamily

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- On each full-Dini sublevel, the actual same-coordinate parametrization is
Lipschitz with the explicit distortion constant. The set need not be measurable. -/
theorem lipschitzOnWith_euclidean_parametrization_of_dini_level
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) → ∀ B : ℝ≥0,
      let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
        128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
      LipschitzOnWith (Real.toNNReal (Real.exp (C * ((δ : ℝ) + B))))
        (fun u => (e u : E))
        {u | (e u : E) ∈ ball (0 : E) 1 ∧
          (∫⁻ s in Icc (c (e u : E)) 2,
            coherenceError (ball 0 1) c L (e u : E) s ((10 : ℝ) ^ 13) ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤ B} := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he B
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
    have hs : δ ≤ 1 / 100000 := hd.trans hsmall
    have hsR : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hs
    exact hsR.trans (by norm_num)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  by_cases huv : u = v
  · subst v
    simp only [dist_self, mul_zero, le_refl]
  have hell : 0 < dist (e u : E) (e v : E) := by
    apply dist_pos.mpr
    intro hh
    exact huv (e.injective (Subtype.ext hh))
  let r := max (dist (e u : E) (e v : E)) (max (c (e u : E)) (c (e v : E)))
  have hr : 0 < r := hell.trans_le (le_max_left _ _)
  have hcr : c (e u : E) ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hD := hF.integral_sq_coherenceError_div_le_of_full_lintegral_le hδ hu.1
    (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl hr hcr hu.2
  have hb := (d.dist_euclidean_parametrization_exp_bounds hF hsmall hquad
    a e he u v hu.1 hv.1 huv).2
  change dist (e u : E) (e v : E) ≤
    (Real.toNNReal (Real.exp (C * ((δ : ℝ) + B))) : ℝ) * dist u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hD) hC)) dist_nonneg)

/-- There are countably many global Lipschitz maps of the SAME Euclidean
parameter space covering every actual image-B1 point with finite full Dini
integral. Each extension agrees with the original parametrization on its
specified sublevel. No claim is made on the infinite-integral locus. -/
theorem exists_lipschitz_sequence_cover_finite_dini
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) →
      let I := fun x => ∫⁻ s in Icc (c x) 2,
        coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
      ∃ F : ℕ → EuclideanSpace ℝ (Fin k) → E,
        (∀ n, ∃ K : ℝ≥0, LipschitzWith K (F n)) ∧
        (∀ n, EqOn (fun u => (e u : E)) (F n)
          {u | (e u : E) ∈ ball (0 : E) 1 ∧ I (e u : E) ≤ (n : ℝ≥0∞)}) ∧
        {x | x ∈ range (d.limitMap hF) ∧ x ∈ ball (0 : E) 1 ∧ I x < ∞} ⊆
          ⋃ n, range (F n) := by
  classical
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he
  let I := fun x => ∫⁻ s in Icc (c x) 2,
    coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let U := fun n : ℕ =>
    {u | (e u : E) ∈ ball (0 : E) 1 ∧ I (e u : E) ≤ (n : ℝ≥0∞)}
  have hlevel (n : ℕ) : ∃ F : EuclideanSpace ℝ (Fin k) → E,
      (∃ K : ℝ≥0, LipschitzWith K F) ∧ EqOn (fun u => (e u : E)) F (U n) := by
    have hh := d.lipschitzOnWith_euclidean_parametrization_of_dini_level
      hF hsmall hquad a e he (n : ℝ≥0)
    have hh' : LipschitzOnWith
        (Real.toNNReal (Real.exp
          ((400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
            128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))) *
              ((δ : ℝ) + n)))) (fun u => (e u : E)) (U n) := by
      simpa only [U, I, NNReal.coe_natCast, ENNReal.coe_natCast] using hh
    exact hh'.exists_lipschitz_extension
  choose F hLip hEq using hlevel
  refine ⟨F, hLip, hEq, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.2.2.ne
  let u := e.symm ⟨x, hx.1⟩
  have heu : (e u : E) = x := by simp only [u, e.apply_symm_apply]
  have hu : u ∈ U n := by
    change (e u : E) ∈ ball (0 : E) 1 ∧ I (e u : E) ≤ (n : ℝ≥0∞)
    rw [heu]
    exact ⟨hx.2.1, hn.le⟩
  exact mem_iUnion.mpr ⟨n, ⟨u, (hEq n hu).symm.trans heu⟩⟩

end Reifenberg.CutoffData

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Finite actual local Dini integral plus the already proved positive tail
implies finite full Dini integral. Positive cutoff is handled independently;
the zero-cutoff branch uses only a union bound on the two closed intervals. -/
private theorem lintegral_sq_coherenceError_lt_top_of_local
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hR : 0 < R)
    (hlocal : (∫⁻ s in Icc (c x) R,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞) :
    (∫⁻ s in Icc (c x) 2,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
  by_cases hc : 0 < c x
  · exact hF.lintegral_sq_coherenceError_lt_top_of_cutoff_pos hδ hx hA hAmax hc
  have hc0 : c x = 0 := le_antisymm (le_of_not_gt hc) (hF.cutoff_bounds x hx).1
  have htail : (∫⁻ s in Icc R 2,
      Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
    rw [hF.lintegral_sq_coherenceError_eq_ofReal_integral hδ hx hA hAmax hR
      (by rw [hc0]; exact hR.le)]
    exact ENNReal.ofReal_lt_top
  have hsub : Icc (c x) 2 ⊆ Icc (c x) R ∪ Icc R 2 := by
    intro s hs
    by_cases hsR : s ≤ R
    · exact Or.inl ⟨hs.1, hsR⟩
    · exact Or.inr ⟨(lt_of_not_ge hsR).le, hs.2⟩
  exact ((lintegral_mono_set hsub).trans
    (lintegral_union_le _ _ _)).trans_lt (ENNReal.add_lt_top.mpr ⟨hlocal, htail⟩)

section ImageMeasure
variable [MeasurableSpace E] [BorelSpace E]

/-- Finite outer local Dini integral makes the full actual Dini integral
finite almost everywhere in that image neighborhood. The measure is arbitrary
and need not be locally finite or sigma-finite. -/
private theorem ae_lintegral_sq_coherenceError_lt_top_on_ball
    (hδ : (δ : ℝ) ≤ 1 / 4) {A : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (ν : Measure E) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball z ρ ⊆ ball (0 : E) 1)
    (hlocal : (∫⁻ x in ball z ρ,
      ∫⁻ s in Icc (c x) (2 * ρ),
        Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂ν) < ∞) :
    ∀ᵐ x ∂ν.restrict (ball z ρ),
      (∫⁻ s in Icc (c x) 2,
        Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
  have hm : AEMeasurable (fun x : E =>
      ∫⁻ s in Icc (c x) (2 * ρ),
        Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)))
      (ν.restrict (ball (0 : E) 1)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_ball
      (hF.measurable_lintegral_sq_coherenceError hδ hA hAmax)
  have hf := ae_lt_top' (hm.mono_measure (Measure.restrict_mono_set ν hball)) hlocal.ne
  filter_upwards [hf, ae_restrict_mem measurableSet_ball] with x hx hxball
  exact hF.lintegral_sq_coherenceError_lt_top_of_local hδ (hball hxball)
    hA hAmax (by positivity : 0 < 2 * ρ) hx

variable [SecondCountableTopology E]

/-- Local integrated square-coherence on an arbitrary subset of the actual
base ball makes the infinite-integral locus null for its restricted image
measure. Existing countable-cover and ae-union APIs supply the globalization. -/
private theorem ae_lintegral_sq_coherenceError_lt_top_of_locally_finite
    (hδ : (δ : ℝ) ≤ 1 / 4) {A : ℝ} (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (ν : Measure E) (S : Set E)
    (hlocal : ∀ x ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ ball (0 : E) 1 ∧
      (∫⁻ y in ball x ρ,
        ∫⁻ s in Icc (c y) (2 * ρ),
          Reifenberg.coherenceError (ball 0 1) c L y s A ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
              ∂ν.restrict S) < ∞) :
    ∀ᵐ x ∂ν.restrict S,
      (∫⁻ s in Icc (c x) 2,
        Reifenberg.coherenceError (ball 0 1) c L x s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
  classical
  choose ρ hρ hball hfinite using (fun x : S => hlocal x x.property)
  have hnhds (x : S) : (Subtype.val : S → E) ⁻¹' ball x (ρ x) ∈ nhds x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds (x : E) (hρ x))
  obtain ⟨C, hC, hcover⟩ := countable_cover_nhds hnhds
  have hScov : S ⊆ ⋃ x ∈ C, ball (x : E) (ρ x) ∩ S := by
    intro y hy
    have hymem : (⟨y, hy⟩ : S) ∈ ⋃ x ∈ C,
        (Subtype.val : S → E) ⁻¹' ball x (ρ x) := by
      rw [hcover]
      exact mem_univ _
    obtain ⟨x, hx, hyball⟩ := mem_iUnion₂.mp hymem
    exact mem_iUnion₂.mpr ⟨x, hx, ⟨hyball, hy⟩⟩
  have hEach (x : S) : ∀ᵐ y ∂ν.restrict (ball (x : E) (ρ x) ∩ S),
      (∫⁻ s in Icc (c y) 2,
        Reifenberg.coherenceError (ball 0 1) c L y s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ := by
    have hh := hF.ae_lintegral_sq_coherenceError_lt_top_on_ball hδ hA hAmax
      (ν.restrict S) (hρ x) (hball x) (hfinite x)
    rwa [Measure.restrict_restrict measurableSet_ball] at hh
  have hUnion : ∀ᵐ y ∂ν.restrict (⋃ x ∈ C, ball (x : E) (ρ x) ∩ S),
      (∫⁻ s in Icc (c y) 2,
        Reifenberg.coherenceError (ball 0 1) c L y s A ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) < ∞ :=
    (ae_restrict_biUnion_iff (fun x : S => ball (x : E) (ρ x) ∩ S) hC _).mpr
      (fun x _ => hEach x)
  exact ae_restrict_of_ae_restrict_of_subset hScov hUnion

end ImageMeasure
end IsReifenbergSubspaceFamily

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Genuine local integrated coherence on an arbitrary subset of the actual image
implies coverage there almost everywhere by globally Lipschitz maps. These are
extensions of the same actual parametrization on its full-Dini sublevels. The
subset need not be measurable, and no finiteness assumption on its measure is used. -/
theorem exists_lipschitz_sequence_cover_image_subset_ae_of_locally_finite_dini
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let P := L 0 ((c 0 + 2) / 2)
    letI : Nonempty P := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] P)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) →
      ∀ (ν : Measure E) (S : Set E), S ⊆ range (d.limitMap hF) ∩ ball (0 : E) 1 →
      let I := fun x => ∫⁻ s in Icc (c x) 2,
        coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
      (∀ x ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ ball (0 : E) 1 ∧
        (∫⁻ y in ball x ρ,
          ∫⁻ s in Icc (c y) (2 * ρ),
            coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
                ∂ν.restrict S) < ∞) →
      ∃ F : ℕ → EuclideanSpace ℝ (Fin k) → E,
        (∀ n, ∃ K : ℝ≥0, LipschitzWith K (F n)) ∧
        (∀ n, EqOn (fun u => (e u : E)) (F n)
          {u | (e u : E) ∈ ball (0 : E) 1 ∧ I (e u : E) ≤ (n : ℝ≥0∞)}) ∧
        ν (S \ ⋃ n, range (F n)) = 0 := by
  classical
  let P := L 0 ((c 0 + 2) / 2)
  let : Nonempty P := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he ν S hS
  let I := fun x => ∫⁻ s in Icc (c x) 2,
    coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  intro hlocal
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hs : (δ : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
    exact hs.trans (by norm_num)
  have hfinite : ∀ᵐ x ∂ν.restrict S, I x < ∞ :=
    hF.ae_lintegral_sq_coherenceError_lt_top_of_locally_finite hδ
      (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl ν S hlocal
  obtain ⟨F, hLip, hEq, hcover⟩ :=
    d.exists_lipschitz_sequence_cover_finite_dini hF hsmall hquad a e he
  refine ⟨F, hLip, hEq, ?_⟩
  apply ae_le_set.mp
  filter_upwards [ae_imp_of_ae_restrict hfinite] with x hx
  intro hxS
  exact hcover ⟨(hS hxS).1, (hS hxS).2, hx hxS⟩

/-- Genuine local integrated coherence implies image-almost-everywhere
coverage by globally Lipschitz maps retaining the actual parametrization on
its Dini levels. Specialize ν to the book's weighted spherical Hausdorff
measure for its set-rectifiability conclusion. No mass or Sobolev claim follows. -/
theorem exists_lipschitz_sequence_cover_image_ae_of_locally_finite_dini
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let P := L 0 ((c 0 + 2) / 2)
    letI : Nonempty P := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] P)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) → ∀ ν : Measure E,
      let S := range (d.limitMap hF) ∩ ball (0 : E) 1
      let I := fun x => ∫⁻ s in Icc (c x) 2,
        coherenceError (ball 0 1) c L x s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
      (∀ x ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ ball (0 : E) 1 ∧
        (∫⁻ y in ball x ρ,
          ∫⁻ s in Icc (c y) (2 * ρ),
            coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
                ∂ν.restrict S) < ∞) →
      ∃ F : ℕ → EuclideanSpace ℝ (Fin k) → E,
        (∀ n, ∃ K : ℝ≥0, LipschitzWith K (F n)) ∧
        (∀ n, EqOn (fun u => (e u : E)) (F n)
          {u | (e u : E) ∈ ball (0 : E) 1 ∧ I (e u : E) ≤ (n : ℝ≥0∞)}) ∧
        ν (S \ ⋃ n, range (F n)) = 0 := by
  classical
  let P := L 0 ((c 0 + 2) / 2)
  let : Nonempty P := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he ν
  exact d.exists_lipschitz_sequence_cover_image_subset_ae_of_locally_finite_dini
    hF hsmall hquad a e he ν (range (d.limitMap hF) ∩ ball (0 : E) 1) Subset.rfl

end Reifenberg.CutoffData
