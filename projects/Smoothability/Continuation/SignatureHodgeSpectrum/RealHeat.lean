import Continuation.DiracHeat.Analysis.SpectralHeatSemigroup
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The original real-time semigroup and spectral series. On nonnegative times the series
agrees with the bounded Hilbert diagonal heat operator. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators NNReal
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

structure BoundedC0Semigroup (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  toFun : ℝ → (X →L[ℝ] X)
  apply_zero : toFun 0 = ContinuousLinearMap.id ℝ X
  apply_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
    toFun (t + s) = (toFun t).comp (toFun s)
  opNorm_le_one : ∀ t : ℝ, 0 ≤ t → ‖toFun t‖ ≤ 1
  continuousOn_apply : ∀ v : X,
    ContinuousOn (fun t : ℝ => toFun t v) (Set.Ici 0)

namespace BoundedC0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : CoeFun (BoundedC0Semigroup X) (fun _ => ℝ → (X →L[ℝ] X)) :=
  ⟨BoundedC0Semigroup.toFun⟩

theorem norm_apply_le (S : BoundedC0Semigroup X) {t : ℝ} (ht : 0 ≤ t)
    (v : X) : ‖S t v‖ ≤ ‖v‖ := by
  have h_op : ‖S t‖ ≤ 1 := S.opNorm_le_one t ht
  have h_le : ‖S t v‖ ≤ ‖S t‖ * ‖v‖ := (S t).le_opNorm v
  have h_nn : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
  calc ‖S t v‖ ≤ ‖S t‖ * ‖v‖ := h_le
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h_op h_nn
    _ = ‖v‖ := one_mul _

theorem continuousOn_uncurry (S : BoundedC0Semigroup X) :
    ContinuousOn (fun p : ℝ × X => S p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  refine fun p₀ hp₀ => ?_
  obtain ⟨hσ₀_nn, -⟩ := hp₀
  rw [Set.mem_Ici] at hσ₀_nn
  set σ₀ : ℝ := p₀.1 with hσ₀_def
  set v₀ : X := p₀.2 with hv₀_def
  have h_bound : ∀ p : ℝ × X, p ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ →
      ‖(fun q : ℝ × X => S q.1 q.2) p -
          (fun q : ℝ × X => S q.1 q.2) p₀‖ ≤
        ‖p.2 - v₀‖ + ‖S p.1 v₀ - S σ₀ v₀‖ := by
    rintro ⟨σ, v⟩ hp
    obtain ⟨hσ_nn, -⟩ := hp
    rw [Set.mem_Ici] at hσ_nn
    have h_decomp : S σ v - S σ₀ v₀ =
        S σ (v - v₀) + (S σ v₀ - S σ₀ v₀) := by
      rw [(S σ).map_sub]
      abel
    have h_first : ‖S σ (v - v₀)‖ ≤ ‖v - v₀‖ :=
      S.norm_apply_le hσ_nn (v - v₀)
    calc ‖(fun q : ℝ × X => S q.1 q.2) (σ, v) -
            (fun q : ℝ × X => S q.1 q.2) p₀‖
        = ‖S σ (v - v₀) + (S σ v₀ - S σ₀ v₀)‖ := by
          simp only []; rw [h_decomp]
      _ ≤ ‖S σ (v - v₀)‖ + ‖S σ v₀ - S σ₀ v₀‖ :=
          norm_add_le _ _
      _ ≤ ‖v - v₀‖ + ‖S σ v₀ - S σ₀ v₀‖ := by
          gcongr
  have h_rhs_to_zero :
      Tendsto (fun p : ℝ × X => ‖p.2 - v₀‖ + ‖S p.1 v₀ - S σ₀ v₀‖)
        (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
    have h_term1 :
        Tendsto (fun p : ℝ × X => ‖p.2 - v₀‖)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
      have h_snd : Tendsto (fun p : ℝ × X => p.2)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 v₀) :=
        (continuous_snd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have h_diff : Tendsto (fun p : ℝ × X => p.2 - v₀)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
        have := h_snd.sub (tendsto_const_nhds (x := v₀))
        simpa using this
      have := h_diff.norm
      simpa using this
    have h_strong : ContinuousWithinAt (fun t : ℝ => S t v₀)
        (Set.Ici 0) σ₀ :=
      S.continuousOn_apply v₀ σ₀ (Set.mem_Ici.mpr hσ₀_nn)
    have h_fst_within :
        Tendsto (fun p : ℝ × X => p.1)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀)
          (𝓝[Set.Ici (0 : ℝ)] σ₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_fst.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact hp.1
    have h_compose :
        Tendsto (fun p : ℝ × X => S p.1 v₀)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 (S σ₀ v₀)) :=
      h_strong.tendsto.comp h_fst_within
    have h_term2 :
        Tendsto (fun p : ℝ × X => ‖S p.1 v₀ - S σ₀ v₀‖)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
      have h_diff : Tendsto (fun p : ℝ × X => S p.1 v₀ - S σ₀ v₀)
          (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
        have := h_compose.sub
          (tendsto_const_nhds (x := S σ₀ v₀))
        simpa using this
      have := h_diff.norm
      simpa using this
    have := h_term1.add h_term2
    simpa using this
  have h_diff_to_zero :
      Tendsto (fun p : ℝ × X =>
          (fun q : ℝ × X => S q.1 q.2) p -
            (fun q : ℝ × X => S q.1 q.2) p₀)
        (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_rhs_to_zero
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact h_bound p hp
  have h_target :
      Tendsto (fun p : ℝ × X => S p.1 p.2)
        (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p₀)
        (𝓝 ((fun q : ℝ × X => S q.1 q.2) p₀)) := by
    have h_added := h_diff_to_zero.add
      (tendsto_const_nhds (x := (fun q : ℝ × X => S q.1 q.2) p₀))
    simpa using h_added
  exact h_target

end BoundedC0Semigroup
end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace DifferentialGeometry.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def heatCoeff (lam : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.exp (-(lam i) * t)

lemma heatCoeff_def (lam : ι → ℝ) (t : ℝ) (i : ι) :
    heatCoeff lam t i = Real.exp (-(lam i) * t) := rfl

private def abstractSpectralSemigroupFun (b : HilbertBasis ι ℝ X)
    (lam : ι → ℝ) (t : ℝ) (v : X) : X :=
  ∑' i : ι, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i

private theorem series_eq_heat (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (t : ℝ≥0) (v : X) :
    abstractSpectralSemigroupFun b lam t v = b.spectralHeat lam hlam t v := by
  unfold abstractSpectralSemigroupFun
  calc
    _ = ∑' i, (Real.exp (-(lam i) * (t : ℝ)) * b.repr v i) • b i := by
      apply tsum_congr
      intro i
      rw [heatCoeff, smul_smul, b.repr_apply_apply]
    _ = _ := (b.spectralHeat_hasSum lam hlam t v).tsum_eq

private theorem series_at_real (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (v : X) :
    abstractSpectralSemigroupFun b lam t v = b.spectralHeat lam hlam ⟨t, ht⟩ v :=
  series_eq_heat b hlam ⟨t, ht⟩ v

private lemma abstractSpectralSemigroupFun_add (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (v w : X) :
    abstractSpectralSemigroupFun b lam t (v + w) =
      abstractSpectralSemigroupFun b lam t v + abstractSpectralSemigroupFun b lam t w := by
  simpa only [← series_at_real b hlam ht] using
    (b.spectralHeat lam hlam ⟨t, ht⟩).map_add v w

private lemma abstractSpectralSemigroupFun_smul (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (v : X) :
    abstractSpectralSemigroupFun b lam t (c • v) =
      c • abstractSpectralSemigroupFun b lam t v := by
  simpa only [← series_at_real b hlam ht] using
    (b.spectralHeat lam hlam ⟨t, ht⟩).map_smul c v

private lemma norm_heatTerm_sum_le (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (v : X) :
    ‖∑' i : ι, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i‖ ≤ ‖v‖ := by
  change ‖abstractSpectralSemigroupFun b lam t v‖ ≤ ‖v‖
  rw [series_at_real b hlam ht]
  simpa only [one_mul] using (b.spectralHeat lam hlam ⟨t, ht⟩).le_of_opNorm_le
    (b.spectralHeat_norm_le lam hlam ⟨t, ht⟩) v

def abstractSpectralSemigroup (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) : X →L[ℝ] X := by
  by_cases ht : 0 ≤ t
  · refine LinearMap.mkContinuous
      { toFun := abstractSpectralSemigroupFun b lam t
        map_add' := abstractSpectralSemigroupFun_add b hlam ht
        map_smul' := fun c v => abstractSpectralSemigroupFun_smul b hlam ht c v }
      1 ?_
    intro v
    change ‖abstractSpectralSemigroupFun b lam t v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact norm_heatTerm_sum_le b hlam ht v
  · exact 0

theorem abstractSpectralSemigroup_apply_of_nonneg (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (v : X) :
    abstractSpectralSemigroup b hlam t v =
      ∑' i : ι, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i := by
  unfold abstractSpectralSemigroup
  rw [dite_eq_left ht]; rfl

/-- Equality of the original real-time spectral series and the nonnegative-time
bounded diagonal heat action on the same Hilbert space. -/
theorem abstractSpectralSemigroup_eq_spectralHeat (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) :
    abstractSpectralSemigroup b hlam t = b.spectralHeat lam hlam ⟨t, ht⟩ := by
  ext v
  rw [abstractSpectralSemigroup_apply_of_nonneg b hlam ht]
  exact series_eq_heat b hlam ⟨t, ht⟩ v

theorem abstractSpectralSemigroup_of_neg (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t < 0) :
    abstractSpectralSemigroup b hlam t = 0 := by
  unfold abstractSpectralSemigroup
  rw [dite_eq_right (not_le.mpr ht)]

theorem abstractSpectralSemigroup_opNorm_le_one (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) :
    ‖abstractSpectralSemigroup b hlam t‖ ≤ 1 := by
  unfold abstractSpectralSemigroup
  by_cases ht : 0 ≤ t
  · rw [dite_eq_left ht]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · rw [dite_eq_right ht, norm_zero]; exact zero_le_one

theorem abstractSpectralSemigroup_repr_apply (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (v : X) (i : ι) :
    b.repr (abstractSpectralSemigroup b hlam t v) i = heatCoeff lam t i * b.repr v i := by
  rw [abstractSpectralSemigroup_eq_spectralHeat b hlam ht]
  exact b.spectralHeat_repr lam hlam ⟨t, ht⟩ v i

theorem abstractSpectralSemigroup_apply_basis (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    abstractSpectralSemigroup b hlam t (b i) = heatCoeff lam t i • b i := by
  rw [abstractSpectralSemigroup_eq_spectralHeat b hlam ht]
  exact b.spectralHeat_apply_basis lam hlam ⟨t, ht⟩ i

theorem abstractSpectralSemigroup_apply_zero (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    abstractSpectralSemigroup b hlam 0 = ContinuousLinearMap.id ℝ X := by
  rw [abstractSpectralSemigroup_eq_spectralHeat b hlam le_rfl]
  exact b.spectralHeat_zero lam hlam

theorem abstractSpectralSemigroup_apply_add (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    abstractSpectralSemigroup b hlam (t + s) =
      (abstractSpectralSemigroup b hlam t).comp (abstractSpectralSemigroup b hlam s) := by
  rw [abstractSpectralSemigroup_eq_spectralHeat b hlam (add_nonneg ht hs),
    abstractSpectralSemigroup_eq_spectralHeat b hlam ht,
    abstractSpectralSemigroup_eq_spectralHeat b hlam hs]
  exact b.spectralHeat_add lam hlam ⟨t, ht⟩ ⟨s, hs⟩

theorem abstractSpectralSemigroup_continuousOn (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (v : X) :
    ContinuousOn (fun t : ℝ => abstractSpectralSemigroup b hlam t v) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : ℝ≥0 => abstractSpectralSemigroup b hlam (t : ℝ) v)
  exact (b.spectralHeat_continuous lam hlam v).congr fun t =>
    (congrArg (fun T : X →L[ℝ] X => T v)
      (abstractSpectralSemigroup_eq_spectralHeat b hlam t.2)).symm

end DifferentialGeometry.Analysis.Parabolic
