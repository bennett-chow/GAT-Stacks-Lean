/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.DensityEvolution

/-!
# Finite-jet bounds for actual density evolution

A canonical nonnegative majorant propagates bounds on the original time jets of
`R` and `f` through the actual operator `f ↦ f' - R • f`. The scale is frozen at
the time of the estimate; no uniform-in-time bound is asserted. The integral
estimate uses the actual evolving measure and its actual finite mass.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace DifferentialGeometry.Integral.Measure

/-- The numerical Leibniz majorant for `k` derivatives after `n` applications of
`f ↦ f' - R • f`, given original nonnegative jet bounds `M` and `C`. -/
def densityJetMajorant (M C : ℕ → ℝ≥0) : ℕ → ℕ → ℝ≥0
  | 0, k => C k
  | n + 1, k => densityJetMajorant M C n (k + 1) +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ≥0) * M i * densityJetMajorant M C n (k - i)

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem densityTimeIterate_contDiffAt {R : ℝ → X → ℝ} {f : ℝ → X → V}
    {t : ℝ} {x : X} (n k : ℕ)
    (hR : ContDiffAt ℝ (n + k : ℕ) (fun s => R s x) t)
    (hf : ContDiffAt ℝ (n + k : ℕ) (fun s => f s x) t) :
    ContDiffAt ℝ k (fun s => ((densityTimeDerivative R)^[n] f) s x) t := by
  induction n generalizing k with
  | zero => simpa only [zero_add, Function.iterate_zero, id_eq] using hf
  | succ n ih =>
    have hs : n + 1 + k = n + (k + 1) := by omega
    have hg : ContDiffAt ℝ (k + 1 : ℕ)
        (fun s => ((densityTimeDerivative R)^[n] f) s x) t :=
      ih (k + 1) (by simpa only [hs] using hR) (by simpa only [hs] using hf)
    rw [Function.iterate_succ_apply']
    exact (hg.derivWithin (by simp)).sub
      ((hR.of_le (by exact_mod_cast (show k ≤ n + 1 + k by omega))).smul
        (hg.of_le (by exact_mod_cast (show k ≤ k + 1 by omega))))

private theorem iteratedDeriv_densityTimeDerivative {R : ℝ → X → ℝ} {g : ℝ → X → V}
    {t : ℝ} {x : X} (k : ℕ)
    (hR : ContDiffAt ℝ k (fun s => R s x) t)
    (hg : ContDiffAt ℝ (k + 1 : ℕ) (fun s => g s x) t) :
    iteratedDeriv k (fun s => densityTimeDerivative R g s x) t =
      iteratedDeriv (k + 1) (fun s => g s x) t -
      ∑ i ∈ Finset.range (k + 1), k.choose i • iteratedDeriv i (fun s => R s x) t •
        iteratedDeriv (k - i) (fun s => g s x) t := by
  have hp := iteratedDerivWithin_smul (mem_univ t) uniqueDiffOn_univ
    hR.contDiffWithinAt (hg.of_le (by exact_mod_cast Nat.le_succ k)).contDiffWithinAt
  have hp' : iteratedDeriv k (fun s => R s x • g s x) t =
      ∑ i ∈ Finset.range (k + 1), k.choose i • iteratedDeriv i (fun s => R s x) t •
        iteratedDeriv (k - i) (fun s => g s x) t := by
    simpa only [iteratedDerivWithin_univ, Pi.smul_def, Pi.smul_def'] using hp
  change iteratedDeriv k ((deriv (fun s => g s x)) - (fun s => R s x • g s x)) t = _
  have hs := iteratedDeriv_sub (hg.derivWithin (by simp))
    (hR.smul (hg.of_le (by exact_mod_cast Nat.le_succ k)))
  simpa only [Pi.smul_def', ← iteratedDeriv_succ', hp'] using hs

/-- Finite original time jets control actual mixed jets of the iterated density
operator at one time. Both inputs need only `C^(n+k)` germs. The positive time
scale `τ` is frozen, and the bounds on `R` stop strictly below order `n+k`. -/
theorem norm_iteratedDeriv_densityTimeIterate_le
    {R : ℝ → X → ℝ} {f : ℝ → X → V} {t : ℝ} {x : X}
    (n k : ℕ) (M C : ℕ → ℝ≥0) {τ : ℝ} (hτ : 0 < τ)
    (hR : ContDiffAt ℝ (n + k : ℕ) (fun s => R s x) t)
    (hf : ContDiffAt ℝ (n + k : ℕ) (fun s => f s x) t)
    (hRb : ∀ j < n + k, τ ^ (j + 1) * ‖iteratedDeriv j (fun s => R s x) t‖ ≤ M j)
    (hfb : ∀ j ≤ n + k, τ ^ j * ‖iteratedDeriv j (fun s => f s x) t‖ ≤ C j) :
    τ ^ (n + k) *
        ‖iteratedDeriv k (fun s => ((densityTimeDerivative R)^[n] f) s x) t‖ ≤
      densityJetMajorant M C n k := by
  induction n generalizing k with
  | zero =>
    simpa only [zero_add, Function.iterate_zero, id_eq, densityJetMajorant] using hfb k (by omega)
  | succ n ih =>
    let g := (densityTimeDerivative R)^[n] f
    have hs : n + 1 + k = n + (k + 1) := by omega
    have hg : ContDiffAt ℝ (k + 1 : ℕ) (fun s => g s x) t :=
      densityTimeIterate_contDiffAt n (k + 1)
        (by simpa only [hs] using hR) (by simpa only [hs] using hf)
    have hd : τ ^ (n + 1 + k) * ‖iteratedDeriv (k + 1) (fun s => g s x) t‖ ≤
        densityJetMajorant M C n (k + 1) := by
      simpa only [hs] using ih (k + 1)
        (by simpa only [hs] using hR) (by simpa only [hs] using hf)
        (fun j hj => hRb j (by omega)) (fun j hj => hfb j (by omega))
    have hp (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        τ ^ (n + 1 + k) *
          ‖k.choose i • iteratedDeriv i (fun s => R s x) t •
            iteratedDeriv (k - i) (fun s => g s x) t‖ ≤
        (k.choose i : ℝ) * M i * densityJetMajorant M C n (k - i) := by
      have hik : i ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      have hb := ih (k - i)
        (hR.of_le (by exact_mod_cast (show n + (k - i) ≤ n + 1 + k by omega)))
        (hf.of_le (by exact_mod_cast (show n + (k - i) ≤ n + 1 + k by omega)))
        (fun j hj => hRb j (by omega)) (fun j hj => hfb j (by omega))
      have hbR := hRb i (by omega)
      have hpow : τ ^ (n + 1 + k) = τ ^ (i + 1) * τ ^ (n + (k - i)) := by
        rw [← pow_add]
        congr 1
        omega
      have hprod : τ ^ (n + 1 + k) *
          (‖iteratedDeriv i (fun s => R s x) t‖ *
            ‖iteratedDeriv (k - i) (fun s => g s x) t‖) ≤
          (M i : ℝ) * densityJetMajorant M C n (k - i) := by
        calc
          _ = (τ ^ (i + 1) * ‖iteratedDeriv i (fun s => R s x) t‖) *
              (τ ^ (n + (k - i)) * ‖iteratedDeriv (k - i) (fun s => g s x) t‖) := by
                rw [hpow]
                ring
          _ ≤ _ := mul_le_mul hbR hb (by positivity) (by positivity)
      rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul, norm_smul]
      calc
        _ = (k.choose i : ℝ) * (τ ^ (n + 1 + k) *
            (‖iteratedDeriv i (fun s => R s x) t‖ *
              ‖iteratedDeriv (k - i) (fun s => g s x) t‖)) := by ring
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    rw [Function.iterate_succ_apply']
    change τ ^ (n + 1 + k) * ‖iteratedDeriv k (fun s => densityTimeDerivative R g s x) t‖ ≤ _
    rw [iteratedDeriv_densityTimeDerivative k
      (hR.of_le (by exact_mod_cast (show k ≤ n + 1 + k by omega))) hg]
    calc
      _ ≤ τ ^ (n + 1 + k) *
          (‖iteratedDeriv (k + 1) (fun s => g s x) t‖ +
            ∑ i ∈ Finset.range (k + 1),
              ‖k.choose i • iteratedDeriv i (fun s => R s x) t •
                iteratedDeriv (k - i) (fun s => g s x) t‖) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hτ.le _)
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = τ ^ (n + 1 + k) * ‖iteratedDeriv (k + 1) (fun s => g s x) t‖ +
          ∑ i ∈ Finset.range (k + 1), τ ^ (n + 1 + k) *
            ‖k.choose i • iteratedDeriv i (fun s => R s x) t •
              iteratedDeriv (k - i) (fun s => g s x) t‖ := by
        rw [mul_add, Finset.mul_sum]
      _ ≤ (densityJetMajorant M C n (k + 1) : ℝ) +
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * M i * densityJetMajorant M C n (k - i) :=
        add_le_add hd (Finset.sum_le_sum hp)
      _ = _ := by simp only [densityJetMajorant, NNReal.coe_add, NNReal.coe_sum,
        NNReal.coe_mul, NNReal.coe_natCast]

variable [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [CompleteSpace V]

/-- Finite original jet bounds, uniform only in the compact integration variable
at the current time, bound the actual moving-measure integral derivative by the
canonical majorant times the actual mass. No bounds on iterated outputs occur
among the hypotheses. -/
theorem norm_iteratedDeriv_integral_withDensity_evolution_le
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w R : ℝ → X → ℝ} {f : ℝ → X → V}
    (hw : ∀ z, ContDiffOn ℝ 1 (fun t => w t z) U)
    (hR : ∀ z, ContDiffOn ℝ ∞ (fun t => R t z) U)
    (hf : ∀ z, ContDiffOn ℝ ∞ (fun t => f t z) U)
    (hw₀ : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (U ×ˢ univ))
    (hw₁ : ContinuousOn (fun q : ℝ × X =>
      deriv (fun s => w s q.2) q.1) (U ×ˢ univ))
    (hRj : ∀ j, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv j (fun t => R t q.2) q.1) (U ×ˢ univ))
    (hfj : ∀ j, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv j (fun t => f t q.2) q.1) (U ×ˢ univ))
    (hn : ∀ t ∈ U, ∀ z, 0 ≤ w t z)
    (hevol : ∀ t ∈ U, ∀ z, deriv (fun s => w s z) t = -R t z * w t z)
    (n : ℕ) (M C : ℕ → ℝ≥0) {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : t ∈ U)
    (hRb : ∀ z j, j < n → τ ^ (j + 1) * ‖iteratedDeriv j (fun s => R s z) t‖ ≤ M j)
    (hfb : ∀ z j, j ≤ n → τ ^ j * ‖iteratedDeriv j (fun s => f s z) t‖ ≤ C j) :
    τ ^ n * ‖iteratedDeriv n
        (fun s => ∫ z, f s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))) t‖ ≤
      densityJetMajorant M C n 0 * (∫ z, w t z ∂μ) := by
  rw [iteratedDeriv_integral_withDensity_evolution μ hU hw hR hf hw₀ hw₁ hRj hfj hn hevol n ht]
  let g := ((densityTimeDerivative R)^[n] f) t
  have hwt : Continuous (w t) := hw₀.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have hiw : Integrable (w t) μ :=
    integrableOn_univ.mp (hwt.continuousOn.integrableOn_compact isCompact_univ)
  have heq := integral_withDensity_eq_integral_toReal_smul (μ := μ)
    (ENNReal.continuous_ofReal.comp hwt).measurable (by simp) g
  have hweighted : (∫ z, g z ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))) =
      ∫ z, w t z • g z ∂μ := by
    simpa [Function.comp_def, hn t ht] using heq
  change τ ^ n * ‖∫ z, g z ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))‖ ≤ _
  rw [hweighted]
  have hb (z : X) : τ ^ n * ‖g z‖ ≤ densityJetMajorant M C n 0 := by
    simpa only [Nat.add_zero, iteratedDeriv_zero] using
      norm_iteratedDeriv_densityTimeIterate_le n 0 M C hτ
        (((hR z).contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        (((hf z).contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        (by simpa only [Nat.add_zero] using hRb z)
        (by simpa only [Nat.add_zero] using hfb z)
  calc
    _ = ‖∫ z, τ ^ n • (w t z • g z) ∂μ‖ := by
      rw [integral_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hτ.le n)]
    _ ≤ ∫ z, (densityJetMajorant M C n 0 : ℝ) * w t z ∂μ := by
      apply norm_integral_le_of_norm_le (hiw.const_mul _)
      filter_upwards [] with z
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hτ.le n),
        Real.norm_of_nonneg (hn t ht z)]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left (hb z) (hn t ht z)
    _ = _ := integral_const_mul _ _

end DifferentialGeometry.Integral.Measure
