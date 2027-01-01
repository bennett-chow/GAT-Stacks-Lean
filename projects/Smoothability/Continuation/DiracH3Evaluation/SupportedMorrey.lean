import TauCeti.Analysis.Sobolev.Morrey
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A fixed-support vector Morrey estimate from the pinned ball inequality.
The constant depends on the support and exponent, before the smooth function. -/
noncomputable section
namespace IndexTheory.Index.UniformSupportedMorrey
open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

/-- A single support-dependent constant controls all smooth supported vector functions
by the genuine gradient Lp norm at any exponent above the positive dimension. -/
theorem exists_uniform_vector_sup_le_gradient_Lp
    {d : ℕ} [NeZero d] {p : ℝ≥0} (hp : (d : ℝ≥0) < p)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → F),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hu : MemLp (fderiv ℝ u) (p : ℝ≥0∞) volume,
        ∀ x, ‖u x‖ ≤ C * ‖hu.toLp (fderiv ℝ u)‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ E (max r 0)
  have hyr : r < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hy
  let R := ‖y‖ + 1
  have hyR : y ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hyK : y ∉ K := by
    intro hk
    have hh := hr hk
    simp only [Metric.mem_ball, dist_zero_right] at hh
    linarith
  let A : ℝ := 2 ^ (Module.finrank ℝ E + 1) /
    (Module.finrank ℝ E * (volume : Measure E).real (Metric.ball 0 1)) *
    (Module.finrank ℝ E * (volume : Measure E).real (Metric.ball 0 1) * (p - 1) /
      (p - Module.finrank ℝ E)) ^ (1 - 1 / (p : ℝ)) *
    (2 * R) ^ (1 - Module.finrank ℝ E / (p : ℝ))
  refine ⟨(ENNReal.ofReal A).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro u hu huK
  have hc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) huK
  have hg : MemLp (fderiv ℝ u) (p : ℝ≥0∞) volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  refine ⟨hg, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have hxR : x ∈ Metric.ball (0 : E) R := by
      have hh := hr hx
      simp only [Metric.mem_ball, dist_zero_right] at hh ⊢
      dsimp [R]
      linarith
    have huy : u y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyK (huK h))
    have hdim : (Module.finrank ℝ E : ℝ≥0) < p := by simpa [E] using hp
    have hm := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := (volume : Measure E))
      ((hu.of_le (by simp) : ContDiff ℝ 1 u).contDiffOn) hxR hyR hdim
    have hmajor : ‖u x - u y‖ₑ ≤ ENNReal.ofReal A * eLpNorm (fderiv ℝ u) p volume :=
      hm.trans (mul_le_mul_right (eLpNorm_mono_measure
        (fderiv ℝ u) Measure.restrict_le_self) _)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne) hmajor
    simpa only [huy, sub_zero, ENNReal.toReal_mul, toReal_enorm, Lp.norm_toLp] using hreal
  · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (huK h))
    rw [hux, norm_zero]
    rw [Lp.norm_toLp]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end IndexTheory.Index.UniformSupportedMorrey
