/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.MovingDensity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth moving-density integrals and their actual derivative recurrence

The time operator uses actual derivatives. Smoothness and every joint time jet
of its iterates are derived from the original input functions. The evolution
law for the density is an explicit ordinary differential equation; this file
does not derive that law from an evolving Riemannian metric.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual differentiation of an integrand corrected by the scalar density rate. -/
def densityTimeDerivative (R : ℝ → X → ℝ) (f : ℝ → X → V) : ℝ → X → V :=
  fun t x => deriv (fun s => f s x) t - R t x • f t x

private theorem iteratedDeriv_smul_eq {a : ℝ → ℝ} {b : ℝ → V} {t : ℝ} (n : ℕ)
    (ha : ContDiffAt ℝ n a t) (hb : ContDiffAt ℝ n b t) :
    iteratedDeriv n (fun s => a s • b s) t =
      ∑ i ∈ Finset.range (n + 1), n.choose i • iteratedDeriv i a t • iteratedDeriv (n - i) b t := by
  simpa only [iteratedDerivWithin_univ, Pi.smul_def, Pi.smul_def'] using
    iteratedDerivWithin_smul (mem_univ t) uniqueDiffOn_univ
      ha.contDiffWithinAt hb.contDiffWithinAt

private theorem continuousOn_iteratedDeriv_smul {U : Set ℝ} (hU : IsOpen U)
    {a : ℝ → X → ℝ} {b : ℝ → X → V}
    (ha : ∀ z, ContDiffOn ℝ ∞ (fun t => a t z) U)
    (hb : ∀ z, ContDiffOn ℝ ∞ (fun t => b t z) U)
    (haj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => a t q.2) q.1) (U ×ˢ univ))
    (hbj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => b t q.2) q.1) (U ×ˢ univ)) (n : ℕ) :
    ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => a t q.2 • b t q.2) q.1) (U ×ˢ univ) := by
  have hc := continuousOn_finsetSum (Finset.range (n + 1))
    (fun i _ => ((haj i).smul (hbj (n - i))).const_smul (n.choose i))
  apply hc.congr
  intro q hq
  simpa only [Pi.smul_def, Pi.smul_def'] using iteratedDeriv_smul_eq n
    (((ha q.2).contDiffAt (hU.mem_nhds hq.1)).of_le (by simp))
    (((hb q.2).contDiffAt (hU.mem_nhds hq.1)).of_le (by simp))

private theorem densityTimeDerivative_regular {U : Set ℝ} (hU : IsOpen U)
    {R : ℝ → X → ℝ} {f : ℝ → X → V}
    (hR : ∀ z, ContDiffOn ℝ ∞ (fun t => R t z) U)
    (hf : ∀ z, ContDiffOn ℝ ∞ (fun t => f t z) U)
    (hRj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => R t q.2) q.1) (U ×ˢ univ))
    (hfj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => f t q.2) q.1) (U ×ˢ univ)) :
    (∀ z, ContDiffOn ℝ ∞ (fun t => densityTimeDerivative R f t z) U) ∧
    (∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => densityTimeDerivative R f t q.2) q.1) (U ×ˢ univ)) := by
  have hd (z : X) : ContDiffOn ℝ ∞ (deriv (fun t => f t z)) U :=
    (hf z).deriv_of_isOpen hU (by simp)
  refine ⟨fun z => (hd z).sub ((hR z).smul (hf z)), ?_⟩
  intro n
  have hc := (hfj (n + 1)).sub (continuousOn_iteratedDeriv_smul hU hR hf hRj hfj n)
  apply hc.congr
  intro q hq
  change iteratedDeriv n ((deriv (fun t => f t q.2)) - (fun t => R t q.2 • f t q.2)) q.1 = _
  have hs := iteratedDeriv_sub (n := n)
    (((hd q.2).contDiffAt (hU.mem_nhds hq.1)).of_le (by simp))
    ((((hR q.2).smul (hf q.2)).contDiffAt (hU.mem_nhds hq.1)).of_le (by simp))
  simpa only [Pi.sub_def, Pi.smul_def, Pi.smul_def', ← iteratedDeriv_succ'] using hs

/-- The canonical time operator preserves smooth time slices and joint continuity
of all actual time jets. The passive space `X` is merely topological and need
not be compact. Regularity of every iterate is derived from the original rate
and integrand, without hypotheses on recursively generated functions. -/
theorem densityTimeIterate_regular {U : Set ℝ} (hU : IsOpen U)
    {R : ℝ → X → ℝ} {f : ℝ → X → V}
    (hR : ∀ z, ContDiffOn ℝ ∞ (fun t => R t z) U)
    (hf : ∀ z, ContDiffOn ℝ ∞ (fun t => f t z) U)
    (hRj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => R t q.2) q.1) (U ×ˢ univ))
    (hfj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => f t q.2) q.1) (U ×ˢ univ)) (n : ℕ) :
    (∀ z, ContDiffOn ℝ ∞ (fun t => ((densityTimeDerivative R)^[n] f) t z) U) ∧
    (∀ j, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv j (fun t => ((densityTimeDerivative R)^[n] f) t q.2) q.1) (U ×ˢ univ)) := by
  induction n with
  | zero => exact ⟨hf, hfj⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact densityTimeDerivative_regular hU hR ih.1 hRj ih.2

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [CompleteSpace V]

/-- Smooth time slices and jointly continuous time jets give a smooth integral
against the actual nonnegative moving density, on the original open time domain. -/
theorem contDiffOn_integral_withDensity_ofReal_compactOn
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w : ℝ → X → ℝ} {f : ℝ → X → V}
    (hw : ∀ z, ContDiffOn ℝ ∞ (fun t => w t z) U)
    (hf : ∀ z, ContDiffOn ℝ ∞ (fun t => f t z) U)
    (hwj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => w t q.2) q.1) (U ×ˢ univ))
    (hfj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => f t q.2) q.1) (U ×ˢ univ))
    (hn : ∀ t ∈ U, ∀ z, 0 ≤ w t z) :
    ContDiffOn ℝ ∞
      (fun t => ∫ z, f t z ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))) U := by
  have hj (n : ℕ) : ContinuousOn (fun q : ℝ × X =>
      iteratedFDeriv ℝ n (fun t => w t q.2 • f t q.2) q.1) (U ×ˢ univ) := by
    have hc := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) V).continuous.comp_continuousOn
      (continuousOn_iteratedDeriv_smul hU hw hf hwj hfj n)
    simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_def] using hc
  have hc := contDiffOn_integral_compactOn μ hU (fun z => (hw z).smul (hf z)) hj
  apply hc.congr
  intro t ht
  have hw₀ : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (U ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using hwj 0
  have hwt : Continuous (w t) := hw₀.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
  have he := integral_withDensity_eq_integral_toReal_smul (μ := μ)
    (ENNReal.continuous_ofReal.comp hwt).measurable (by simp) (f t)
  simpa [Function.comp_def, hn t ht] using he

/-- If the actual density satisfies `w' = -R w`, every time derivative of its
integral is the integral of the canonically iterated operator `f ↦ f' - R • f`.
Only `C¹` regularity of `w` is required, alongside smooth `R` and `f`.
All regularity assumptions concern those original inputs; regularity of the
iterated integrands is proved internally. -/
theorem iteratedDeriv_integral_withDensity_evolution
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w R : ℝ → X → ℝ} {f : ℝ → X → V}
    (hw : ∀ z, ContDiffOn ℝ 1 (fun t => w t z) U)
    (hR : ∀ z, ContDiffOn ℝ ∞ (fun t => R t z) U)
    (hf : ∀ z, ContDiffOn ℝ ∞ (fun t => f t z) U)
    (hw₀ : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (U ×ˢ univ))
    (hw₁ : ContinuousOn (fun q : ℝ × X =>
      deriv (fun s => w s q.2) q.1) (U ×ˢ univ))
    (hRj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => R t q.2) q.1) (U ×ˢ univ))
    (hfj : ∀ n, ContinuousOn (fun q : ℝ × X =>
      iteratedDeriv n (fun t => f t q.2) q.1) (U ×ˢ univ))
    (hn : ∀ t ∈ U, ∀ z, 0 ≤ w t z)
    (hevol : ∀ t ∈ U, ∀ z, deriv (fun s => w s z) t = -R t z * w t z)
    (n : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv n
      (fun s => ∫ z, f s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))) t =
      ∫ z, ((densityTimeDerivative R)^[n] f) t z
        ∂μ.withDensity (fun z => ENNReal.ofReal (w t z)) := by
  induction n generalizing t with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ n ih =>
      let g := (densityTimeDerivative R)^[n] f
      have hg := densityTimeIterate_regular hU hR hf hRj hfj n
      have hg₀ : ContinuousOn (fun q : ℝ × X => g q.1 q.2) (U ×ˢ univ) := by
        simpa only [iteratedDeriv_zero] using hg.2 0
      have hg₁ : ContinuousOn (fun q : ℝ × X =>
          deriv (fun s => g s q.2) q.1) (U ×ˢ univ) := by
        simpa only [iteratedDeriv_one] using hg.2 1
      have hd := hasDerivAt_integral_withDensity_ofReal_compactOn μ hU
        hw (fun z => (hg.1 z).of_le (by simp))
        hw₀ hg₀ hw₁ hg₁ hn ht
      have he : iteratedDeriv n
          (fun s => ∫ z, f s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))) =ᶠ[𝓝 t]
          (fun s => ∫ z, g s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))) := by
        filter_upwards [hU.mem_nhds ht] with s hs
        exact ih hs
      rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, Function.iterate_succ_apply']
      have hwt : Continuous (w t) := hw₀.comp_continuous
        (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ z⟩)
      have heq := integral_withDensity_eq_integral_toReal_smul (μ := μ)
        (ENNReal.continuous_ofReal.comp hwt).measurable (by simp) (densityTimeDerivative R g t)
      have hweighted :
          (∫ z, densityTimeDerivative R g t z
            ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))) =
          ∫ z, w t z • densityTimeDerivative R g t z ∂μ := by
        simpa [Function.comp_def, hn t ht] using heq
      rw [show (densityTimeDerivative R) ((densityTimeDerivative R)^[n] f) =
        densityTimeDerivative R g from rfl, hweighted]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hevol t ht z]
      change w t z • deriv (fun s => g s z) t + (-R t z * w t z) • g t z =
        w t z • (deriv (fun s => g s z) t - R t z • g t z)
      simp only [smul_sub, smul_smul, neg_mul, neg_smul]
      rw [sub_eq_add_neg, mul_comm]

end DifferentialGeometry.Integral.Measure
