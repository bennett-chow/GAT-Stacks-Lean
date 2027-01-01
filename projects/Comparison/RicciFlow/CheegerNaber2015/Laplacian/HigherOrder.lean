/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallGramHigherOrder
import RicciFlow.CheegerNaber2015.Laplacian.HigherOrderEstimate
import RicciFlow.CheegerNaber2015.Laplacian.SplittingRank
import RicciFlow.CheegerNaber2015.Laplacian.CriticalHessian
import RicciFlow.CheegerNaber2015.Laplacian.LowDimension
import RicciFlow.CheegerNaber2015.Laplacian.WeightedIntegral

/-! Cheeger--Naber, Annals 182 (2015), Theorem 1.26, equations (1.27)–(1.28). -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- In dimension at least two a single exponent depending on the dimension and
a tolerance depending only on the dimension and accuracy give both estimates
of Theorem 1.26. The model, metric, manifold, center, rank, and map are
explicit, and the splitting inequality itself gives the target rank bound. -/
theorem exists_higherOrderSplittingEstimates_of_two_le_dimension (n : ℕ) (hn : 2 ≤ n) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M] [T2Space M]
      [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (o : M) (k : ℕ) (u : Fin k → M → ℝ),
      ricciBoundedBelowOn g (riemannianBallOf g o 2) (((n - 1 : ℕ) : ℝ) * (-δ)) →
      IsComponentSplittingOnBall g u o 2 δ → HasHigherOrderSplittingEstimates g u o α ε := by
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by rwa [hdim]
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  obtain ⟨α, hα, hα1, hall⟩ :=
    exists_pos_original_ball_higher_order_of_gradient_gram_error (I := Eucl n) hn'
  refine ⟨α, hα, hα1, ?_⟩
  intro ε hε
  obtain ⟨d, hd, hd1, hbase⟩ := hall (L := 2) (by norm_num) hε
  let b := ((n : ℝ) + 1) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := min d (1 / (2 * b))
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hδd : δ ≤ d := min_le_left _ _
  have hδ1 := hδd.trans hd1
  have hsmall : ((Module.finrank ℝ (Euc n) : ℝ) + 1) ^ 2 * δ < 1 := by
    rw [hdim]
    change b * δ < 1
    have h : δ ≤ 1 / (2 * b) := min_le_right _ _
    nlinarith only [(le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hb)).mp h]
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o k u hRic h
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let A := riemannianBallOf g o (3 / 2)
  let K := riemannianClosedBallOf g o (3 / 2)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (Eucl n) M g
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o (3 / 2)
  have hKU : K ⊆ U := fun x hx =>
    (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hAK : A ⊆ K := fun x hx =>
    (show riemannianEDistOf g o x < ENNReal.ofReal (3 / 2) from hx).le
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 3 / 2)
  have hκ : 0 ≤ ((n - 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hRicδ : ricciBoundedBelowOn g U (-(((n - 1 : ℕ) : ℝ) * δ)) := by
    simpa only [mul_neg] using! hRic
  have hRicd : ricciBoundedBelowOn g U (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-d)) := by
    rw [hdim]
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_neg hδd)
      (Nat.cast_nonneg _)) (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  obtain ⟨hscalar, hwedge⟩ := hbase k (h.rank_le_finrank hsmall) M g hg o u h.smooth h.harmonic
    (fun x hx a => (h.gradient a x hx).trans (by linarith)) hRicd
    (fun a b => ((h.mono hδd).integral_gram_error_sq_lt a b).2.le)
  constructor
  · intro a
    let F := fun x => normSq0S g x 2 (hessTensorAt g (u a) x)
    let w := fun x => Real.sqrt (normGradSqFun g (u a) x) ^ (1 + α)
    have hw (x) : 0 ≤ w x := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hf (x) : 0 ≤ F x := normSq0S_nonneg g x _ _
    have hcrit := hessian_eq_zero_ae_on_critical_of_harmonic_compact g U.isOpen hK hKU
      (h.smooth a) (h.harmonic a) hκ hRicδ
    have hz : ∀ᵐ x ∂μ.restrict A, w x = 0 → F x = 0 := by
      filter_upwards [ae_restrict_mem hA.measurableSet, ae_restrict_of_ae hcrit] with x hx hc
      intro hw0
      apply hc (hAK hx)
      by_contra hne
      have hp := lt_of_le_of_ne (normGradSqFun_nonneg g (u a) x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hp) _).ne' hw0
    have hi : IntegrableOn (fun x => F x / w x) A μ := (hscalar a).1
    have heq := lintegral_ofReal_div_ofReal_eq (Eventually.of_forall hf)
      (Eventually.of_forall hw) hz hi
    change (∫⁻ x in A, ENNReal.ofReal (F x) / ENNReal.ofReal (w x) ∂μ) < _
    rw [heq]
    have hpos : 0 < μ.real A := ENNReal.toReal_pos hm.1 hm.2
    have hlt := (div_lt_iff₀ hpos).mp (hscalar a).2
    have he := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hpos)).mpr hlt
    have hmf : μ A ≠ ⊤ := hm.2
    simpa only [ENNReal.ofReal_mul hε.le, measureReal_def, ENNReal.ofReal_toReal hmf] using! he
  · intro ℓ
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (Eucl n) U.isOpen)
    let : MeasurableSpace U := borel U
    let : BorelSpace U := ⟨rfl⟩
    obtain ⟨P, N, hP, hN, hPf, hNf, hmut, hac, hns, hps, hvar, h1, htest⟩ :=
      hwedge ℓ.val (Nat.le_of_lt_succ ℓ.isLt)
    refine ⟨P, N, hP, hN, hPf, hNf, hmut, hac, hns, hps, ?_, h1, htest⟩
    let : IsFiniteMeasureOnCompacts P := hPf
    let : IsFiniteMeasureOnCompacts N := hNf
    have hK' : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKU)
    let : IsFiniteMeasureOnCompacts (P + N) := ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
    have hv := (measure_mono (preimage_mono (f := (Subtype.val : U → M)) hAK)).trans_lt
      (hK'.measure_lt_top (μ := P + N))
    exact mass_lt_of_toReal_div_lt hv.ne hm.2 hm.1 hε hvar

/-- The higher-order splitting estimates of Cheeger--Naber, Theorem 1.26, on
a complete connected Riemannian manifold in every dimension. The tolerance
and exponent are chosen before the manifold, metric, center and target rank. -/
theorem exists_higherOrderSplittingEstimates (n : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M] [T2Space M]
      [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (o : M) (k : ℕ) (u : Fin k → M → ℝ),
      ricciBoundedBelowOn g (riemannianBallOf g o 2) (((n - 1 : ℕ) : ℝ) * (-δ)) →
      IsComponentSplittingOnBall g u o 2 δ → HasHigherOrderSplittingEstimates g u o α ε := by
  by_cases hn : 2 ≤ n
  · exact exists_higherOrderSplittingEstimates_of_two_le_dimension n hn
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro ε hε
  refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ _ g _ o k u _ h
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn1 : Module.finrank ℝ (Euc n) ≤ 1 := by omega
  apply higherOrderSplittingEstimates_of_dimension_le_one hn1 g h _ _ hε
  apply h.rank_le_finrank
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with h0 | h1 <;> norm_num [hdim, *]

end DifferentialGeometry
