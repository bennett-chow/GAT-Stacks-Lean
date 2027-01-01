import IndexTheory.Index.CoulombInverseOfBound
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linter

/-!
# A lower bound from a Gårding inequality with compact error and injectivity

This is the abstract form of Peetre's lemma used for the Coulomb estimate (S02). Let `X` be a
Banach space and `L : X → Y` a bounded operator. Suppose `‖x‖ ≤ K (‖L x‖ + ‖J x‖)` for a compact
operator `J` (Gårding inequality with compact error) and `L` is injective. Then `L` is bounded
below: `‖x‖ ≤ c ‖L x‖`.

The proof is by contradiction. A sequence of unit vectors with `L x_n → 0` has a subsequence on
which `J x_n` converges. The Gårding inequality makes that subsequence Cauchy, and its limit is a
unit vector in the kernel of `L`.
-/
noncomputable section
namespace IndexTheory.Index.CoulombGardingBound

open Filter Topology

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [Module ℝ V]

/-- **Peetre's lemma, lower-bound form.** A Gårding inequality with compact error and
injectivity give a lower bound. -/
theorem boundedBelow_of_compact_error [CompleteSpace X] (L : X →L[ℝ] Y) (J : X →L[ℝ] V)
    (hJ : IsCompactOperator J) (K : ℝ) (hG : ∀ x, ‖x‖ ≤ K * (‖L x‖ + ‖J x‖))
    (hinj : Function.Injective L) : CoulombInverseOfBound.BoundedBelow L := by
  by_contra hno
  have hseq : ∀ n : ℕ, ∃ y : X, ‖y‖ = 1 ∧ ‖L y‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra hn
    simp only [not_exists, not_and, not_lt] at hn
    apply hno
    refine ⟨(n : ℝ) + 1, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 := hn (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'])
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos] at h1
    calc ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
      _ ≤ ‖x‖ * (‖x‖⁻¹ * ‖L x‖ * ((n : ℝ) + 1)) := by gcongr
      _ = ((n : ℝ) + 1) * ‖L x‖ := by field_simp
  choose y hy1 hyL using hseq
  -- Rescale into a neighbourhood of `0` that `J` maps into a compact set.
  obtain ⟨Kc, hKc, hnhds⟩ := hJ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set z : ℕ → X := fun n => (ε / 2) • y n with hzdef
  have hz1 : ∀ n, ‖z n‖ = ε / 2 := fun n => by
    rw [hzdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hy1, mul_one]
  have hmem : ∀ n, J (z n) ∈ Kc := fun n =>
    hball (by rw [Metric.mem_ball, dist_zero_right, hz1]; linarith)
  obtain ⟨zl, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hL0 : Tendsto (fun n => L (z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (ε / 2) * (1 / ((n : ℝ) + 1)))
      (fun n => norm_nonneg _) (fun n => ?_) ?_
    · rw [hzdef, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hyL n).le (by positivity)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2))
  have hLφ : Tendsto (fun k => L (z (φ k))) atTop (𝓝 0) := hL0.comp hφ.tendsto_atTop
  have hcauchy : CauchySeq (fun k => z (φ k)) := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    have hK : 0 < |K| + 1 := by positivity
    have hJc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hJc
    obtain ⟨N1, hN1⟩ := hJc (δ / (3 * (|K| + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hLφ (δ / (3 * (|K| + 1))) (by positivity)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_of_max_le_left hn
    have hn2 : N2 ≤ n := le_of_max_le_right hn
    have hm1 : N1 ≤ max N1 N2 := le_max_left _ _
    have hm2 : N2 ≤ max N1 N2 := le_max_right _ _
    rw [dist_eq_norm]
    have hg := hG (z (φ n) - z (φ (max N1 N2)))
    rw [map_sub, map_sub] at hg
    have ha : ‖L (z (φ n))‖ < δ / (3 * (|K| + 1)) := by
      simpa [dist_zero_right] using hN2 n hn2
    have hb : ‖L (z (φ (max N1 N2)))‖ < δ / (3 * (|K| + 1)) := by
      simpa [dist_zero_right] using hN2 _ hm2
    have hc : ‖J (z (φ n)) - J (z (φ (max N1 N2)))‖ < δ / (3 * (|K| + 1)) := by
      simpa [dist_eq_norm] using hN1 n hn1 _ hm1
    have hsub : ‖L (z (φ n)) - L (z (φ (max N1 N2)))‖ ≤
        ‖L (z (φ n))‖ + ‖L (z (φ (max N1 N2)))‖ := norm_sub_le _ _
    have hsum : ‖L (z (φ n)) - L (z (φ (max N1 N2)))‖ +
        ‖J (z (φ n)) - J (z (φ (max N1 N2)))‖ < δ / (|K| + 1) := by
      have : δ / (3 * (|K| + 1)) * 3 = δ / (|K| + 1) := by field_simp
      linarith
    have hKle : K ≤ |K| + 1 := (le_abs_self K).trans (by linarith)
    calc ‖z (φ n) - z (φ (max N1 N2))‖
        ≤ K * (‖L (z (φ n)) - L (z (φ (max N1 N2)))‖ +
            ‖J (z (φ n)) - J (z (φ (max N1 N2)))‖) := hg
      _ ≤ (|K| + 1) * (‖L (z (φ n)) - L (z (φ (max N1 N2)))‖ +
            ‖J (z (φ n)) - J (z (φ (max N1 N2)))‖) := by
          gcongr
      _ < (|K| + 1) * (δ / (|K| + 1)) := by gcongr
      _ = δ := by field_simp
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLw : L w = 0 := tendsto_nhds_unique ((L.continuous.tendsto w).comp hw) hLφ
  have hw1 : ‖w‖ = ε / 2 := by
    have := (continuous_norm.tendsto w).comp hw
    simp only [Function.comp_def, hz1] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hw0 : w = 0 := hinj (by rw [hLw, map_zero])
  rw [hw0, norm_zero] at hw1
  linarith

/-- The Gårding inequality with compact error `J`: `‖x‖ ≤ K (‖L x‖ + ‖J x‖)`. -/
def Garding (L : X →L[ℝ] Y) (J : X →L[ℝ] V) : Prop :=
  ∃ K : ℝ, ∀ x, ‖x‖ ≤ K * (‖L x‖ + ‖J x‖)

/-- Injectivity of a bounded operator, with the normed instances explicit. -/
def InjectiveCLM (L : X →L[ℝ] Y) : Prop := Function.Injective L

/-- Peetre's lemma in packaged form: Gårding with compact error and injectivity give a lower
bound. -/
theorem boundedBelow_of_garding [CompleteSpace X] (L : X →L[ℝ] Y) (J : X →L[ℝ] V)
    (hJ : IsCompactOperator J) (h : And (Garding L J) (InjectiveCLM L)) :
    CoulombInverseOfBound.BoundedBelow L := by
  obtain ⟨⟨K, hK⟩, hinj⟩ := h
  exact boundedBelow_of_compact_error L J hJ K hK hinj

/-- **Converse.** A lower bound gives the Gårding inequality (for any `J`) and injectivity. -/
theorem garding_and_injective_of_boundedBelow (L : X →L[ℝ] Y) (J : X →L[ℝ] V)
    (h : CoulombInverseOfBound.BoundedBelow L) : And (Garding L J) (InjectiveCLM L) := by
  refine ⟨?_, CoulombInverseOfBound.injective_of_boundedBelow L h⟩
  obtain ⟨c, hc⟩ := h
  refine ⟨max c 0, fun x => ?_⟩
  calc ‖x‖ ≤ c * ‖L x‖ := hc x
    _ ≤ max c 0 * ‖L x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * (‖L x‖ + ‖J x‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (le_max_right _ _)

/-- The composite of a bounded operator `B : X → W` and `A : W → V`, with the instances on `X`
and `V` in the form used by `Garding`. -/
def compCLM {W : Type*} [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]
    (A : W →L[ℝ] V) (B : X →L[ℝ] W) : X →L[ℝ] V :=
  A.comp B

/-- A compact operator composed with a bounded operator is compact. -/
theorem isCompactOperator_compCLM {W : Type*} [TopologicalSpace W] [AddCommMonoid W]
    [Module ℝ W] (A : W →L[ℝ] V) (hA : IsCompactOperator A) (B : X →L[ℝ] W) :
    IsCompactOperator (compCLM A B) :=
  hA.comp_clm B

end IndexTheory.Index.CoulombGardingBound
#lint- only unusedArguments simpNF checkType synTaut
