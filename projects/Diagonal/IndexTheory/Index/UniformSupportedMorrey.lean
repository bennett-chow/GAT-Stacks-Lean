import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound
import IndexTheory.Index.SpinorH2ChartL8Four
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 600000
namespace IndexTheory.Index.UniformSupportedMorrey
open MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey
open scoped ContDiff Topology ENNReal

/-- The fixed support determines one constant before all smooth scalar inputs.
The right side is the norm of the genuine derivative, not an assumed bounded
representative. No critical W1,d-to-Linfinity assertion is used. -/
theorem exists_uniform_sup_le_gradient_Lp
    {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hu : MemLp (fderiv ℝ u) (ENNReal.ofReal p) volume,
        ∀ x, ‖u x‖ ≤ C * ‖hu.toLp (fderiv ℝ u)‖ := by
  classical
  have hp1 : (1 : ℝ) ≤ p := le_trans
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))) hp.le
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ E (max r 0)
  have hyr : r < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hy
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hy
  let R := ‖y‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hyR : y ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  have hyK : y ∉ K := by
    intro hk
    have hh := hr hk
    simp only [Metric.mem_ball, dist_zero_right] at hh
    linarith
  let A := smoothHolderConst d p * R ^ (1 - (d : ℝ) / p)
  have hA : 0 ≤ A := mul_nonneg (smoothHolderConst_nonneg hp)
    (Real.rpow_nonneg hR.le _)
  refine ⟨2 * A, mul_nonneg (by norm_num) hA, ?_⟩
  intro u hu huK
  have hc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) huK
  have hg : MemLp (fderiv ℝ u) (ENNReal.ofReal p) volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  refine ⟨hg, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have hxR : x ∈ Metric.ball (0 : E) R := by
      have hh := hr hx
      simp only [Metric.mem_ball, dist_zero_right] at hh ⊢
      dsimp [R]; linarith
    have huy : u y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hyK (huK h))
    have hpx := smooth_pointwise_holder_bound_explicit hp hR
      (hu.of_le (by simp)) hxR
    have hpy := smooth_pointwise_holder_bound_explicit hp hR
      (hu.of_le (by simp)) hyR
    let avg := ⨍ z in Metric.ball (0 : E) R, u z ∂volume
    have htri := norm_sub_le (u x - avg) (u y - avg)
    have heq : (u x - avg) - (u y - avg) = u x := by rw [huy]; ring
    rw [heq] at htri
    have hlocal : ‖u x‖ ≤ 2 * A *
        (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : E) R))).toReal := by
      dsimp [A] at *
      dsimp [avg] at htri
      linarith
    have hnorm : (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) R))).toReal ≤
        ‖hg.toLp (fderiv ℝ u)‖ := by
      have hh := ENNReal.toReal_mono hg.norm.ne
        (eLpNorm_mono_measure (ν := volume.restrict (Metric.ball (0 : E) R))
          (fun z => ‖fderiv ℝ u z‖) Measure.restrict_le_self)
      simpa only [eLpNorm_norm _ hg.aestronglyMeasurable, Lp.norm_toLp] using hh
    exact hlocal.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) hA))
  · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (huK h))
    rw [hux, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hA) (norm_nonneg _)

/-- The same scalar constant controls every real normed fiber, by norming
functionals and the genuine chain rule. No dimension-dependent fiber norm
replacement or selected component maximum is used. -/
theorem exists_uniform_vector_sup_le_gradient_Lp
    {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → F),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hu : MemLp (fderiv ℝ u) (ENNReal.ofReal p) volume,
        ∀ x, ‖u x‖ ≤ C * ‖hu.toLp (fderiv ℝ u)‖ := by
  classical
  obtain ⟨C,hC,hScalar⟩ := exists_uniform_sup_le_gradient_Lp hp K hK
  refine ⟨C,hC,?_⟩
  intro u hu huK
  have hc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) huK
  have hg : MemLp (fderiv ℝ u) (ENNReal.ofReal p) volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  refine ⟨hg, fun x => ?_⟩
  obtain ⟨L,hL,hLx⟩ := exists_dual_vector'' ℝ (u x)
  have hLu : ContDiff ℝ ∞ (fun z => L (u z)) := L.contDiff.comp hu
  have hLK : tsupport (fun z => L (u z)) ⊆ K :=
    (tsupport_comp_subset L.map_zero u).trans huK
  obtain ⟨hLg,hbound⟩ := hScalar (fun z => L (u z)) hLu hLK
  have hderiv (z) : fderiv ℝ (fun y => L (u y)) z = L.comp (fderiv ℝ u z) :=
    (L.hasFDerivAt.comp z (hu.differentiable (by simp) z).hasFDerivAt).fderiv
  have hnorm : ‖hLg.toLp (fderiv ℝ (fun z => L (u z)))‖ ≤
      ‖hg.toLp (fderiv ℝ u)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono hg.ne
    apply eLpNorm_mono hLg.aestronglyMeasurable
    intro z
    rw [hderiv]
    exact (L.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hL
      (norm_nonneg _)).trans_eq (one_mul _))
  have hpoint := hbound x
  simp only [hLx, norm_algebraMap', norm_norm] at hpoint
  exact hpoint.trans (mul_le_mul_of_nonneg_left hnorm hC)

/-- In dimension four, the actual gradient has an L8 bound from its ordered
second L2 derivatives. Combining that bound with supercritical Morrey gives a
uniform pointwise estimate from genuine third-order data. These are operator-
valued derivatives of the genuine first derivative; identification with an
original bundle's defining coordinates is a separate producer. -/
theorem exists_uniform_sup_le_third_operator_L2
    {d : ℕ} (hd : d = 4)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → F),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hthird : ∀ i j : Fin d, MemLp
        (fun x => fderiv ℝ
          (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ)))
          x (EuclideanSpace.single j (1 : ℝ))) 2 volume,
        ∀ x, ‖u x‖ ≤ C * ∑ i : Fin d, ∑ j : Fin d, ‖(hthird i j).toLp _‖ := by
  subst d
  obtain ⟨C,hC,hMorrey⟩ := exists_uniform_vector_sup_le_gradient_Lp
    (p := 8) (by norm_num) K hK F
  obtain ⟨B,hB,hEight⟩ := EuclideanSobolevEight.exists_uniform_L8_le_ordered_second_L2
    (F := EuclideanSpace ℝ (Fin 4) →L[ℝ] F) rfl K hK
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro u hu huK
  obtain ⟨hg,hbound⟩ := hMorrey u hu huK
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hdK : tsupport (fderiv ℝ u) ⊆ K := (tsupport_fderiv_subset ℝ).trans huK
  obtain ⟨hg8,hthird,hEightBound⟩ := hEight (fderiv ℝ u) hdu hdK
  refine ⟨hthird, fun x => ?_⟩
  have hpoint := hbound x
  have hpoint' : ‖u x‖ ≤ C * ‖hg8.toLp (fderiv ℝ u)‖ := by
    simpa only [Lp.norm_toLp, ENNReal.ofReal_ofNat] using hpoint
  exact hpoint'.trans ((mul_le_mul_of_nonneg_left hEightBound hC).trans_eq
    (mul_assoc _ _ _).symm)

end IndexTheory.Index.UniformSupportedMorrey
#lint- only unusedArguments simpNF synTaut
