/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.DensityEvolution

/-!
# Joint time jets of compact moving-density integrals

The parameter is merely topological. The actual density and original time
jets produce joint continuity of all time derivatives of the literal moving
measure integral on a common open time interval. No parameter derivatives
or geometric family construction are part of this analytic theorem.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Integral.Measure

private theorem densityTimeIterate_parameter {P X V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : P → ℝ → X → ℝ) (f : P → ℝ → X → V) (n : ℕ) (p : P) (t : ℝ) (x : X) :
    ((densityTimeDerivative (fun s (z : P × X) => R z.1 s z.2))^[n]
      (fun s z => f z.1 s z.2)) t (p, x) =
    ((densityTimeDerivative (R p))^[n] (f p)) t x := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', densityTimeDerivative]
      simp_rw [ih]

variable {P X V : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Every actual time jet of a compact evolving-density integral is jointly
continuous in time and an arbitrary topological parameter. Only `C¹` time
slices and joint continuity of the original density are assumed: continuity
of its first time derivative follows from its evolution law. Smooth time
slices and joint continuity of the actual time jets of the original rate and
integrand imply the required regularity of all canonical operator iterates.
The common open time domain is an input; no derivatives in `P` or `X`, and no
geometric construction of such a common domain, are asserted. -/
theorem continuousOn_iteratedDeriv_integral_withDensity_evolution
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w R : P → ℝ → X → ℝ} {f : P → ℝ → X → V}
    (hw : ∀ p z, ContDiffOn ℝ 1 (fun t => w p t z) U)
    (hR : ∀ p z, ContDiffOn ℝ ∞ (fun t => R p t z) U)
    (hf : ∀ p z, ContDiffOn ℝ ∞ (fun t => f p t z) U)
    (hw₀ : ContinuousOn (fun q : (P × ℝ) × X => w q.1.1 q.1.2 q.2)
      ((univ ×ˢ U) ×ˢ univ))
    (hRj : ∀ n, ContinuousOn (fun q : (P × ℝ) × X =>
      iteratedDeriv n (fun t => R q.1.1 t q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ))
    (hfj : ∀ n, ContinuousOn (fun q : (P × ℝ) × X =>
      iteratedDeriv n (fun t => f q.1.1 t q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ))
    (hn : ∀ p t, t ∈ U → ∀ z, 0 ≤ w p t z)
    (hevol : ∀ p t, t ∈ U → ∀ z,
      deriv (fun s => w p s z) t = -R p t z * w p t z) (n : ℕ) :
    ContinuousOn (fun q : P × ℝ => iteratedDeriv n
      (fun t => ∫ z, f q.1 t z ∂μ.withDensity (fun z => ENNReal.ofReal (w q.1 t z)))
      q.2) (univ ×ˢ U) := by
  have hR₀ : ContinuousOn (fun q : (P × ℝ) × X => R q.1.1 q.1.2 q.2)
      ((univ ×ˢ U) ×ˢ univ) := by
    simpa only [iteratedDeriv_zero] using hRj 0
  have hw₁ : ContinuousOn (fun q : (P × ℝ) × X =>
      deriv (fun s => w q.1.1 s q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ) := by
    apply (hR₀.neg.mul hw₀).congr
    intro q hq
    exact hevol q.1.1 q.1.2 hq.1.2 q.2
  have hRj' (j : ℕ) : ContinuousOn (fun q : ℝ × (P × X) =>
      iteratedDeriv j (fun t => R q.2.1 t q.2.2) q.1) (U ×ˢ univ) :=
    (hRj j).comp
      (show ContinuousOn (fun q : ℝ × (P × X) => ((q.2.1, q.1), q.2.2))
        (U ×ˢ univ) by fun_prop)
      (fun q hq => ⟨⟨mem_univ q.2.1, hq.1⟩, mem_univ q.2.2⟩)
  have hfj' (j : ℕ) : ContinuousOn (fun q : ℝ × (P × X) =>
      iteratedDeriv j (fun t => f q.2.1 t q.2.2) q.1) (U ×ˢ univ) :=
    (hfj j).comp
      (show ContinuousOn (fun q : ℝ × (P × X) => ((q.2.1, q.1), q.2.2))
        (U ×ˢ univ) by fun_prop)
      (fun q hq => ⟨⟨mem_univ q.2.1, hq.1⟩, mem_univ q.2.2⟩)
  have hreg := densityTimeIterate_regular hU (fun z : P × X => hR z.1 z.2)
    (fun z : P × X => hf z.1 z.2) hRj' hfj' n
  have hg₀ : ContinuousOn (fun q : (P × ℝ) × X =>
      ((densityTimeDerivative (R q.1.1))^[n] (f q.1.1)) q.1.2 q.2)
      ((univ ×ˢ U) ×ˢ univ) := by
    have hc := (hreg.2 0).comp
      (show ContinuousOn (fun q : (P × ℝ) × X => (q.1.2, (q.1.1, q.2)))
        ((univ ×ˢ U) ×ˢ univ) by fun_prop)
      (fun q hq => ⟨hq.1.2, mem_univ (q.1.1, q.2)⟩)
    simpa only [Function.comp_def, iteratedDeriv_zero, densityTimeIterate_parameter] using hc
  have hc : ContinuousOn (fun q : P × ℝ =>
      ∫ z, w q.1 q.2 z • ((densityTimeDerivative (R q.1))^[n] (f q.1)) q.2 z ∂μ)
      (univ ×ˢ U) :=
    continuousOn_integral_of_compact_support (μ := μ) isCompact_univ (hw₀.smul hg₀)
      (fun _ z _ hz => (hz (mem_univ z)).elim)
  apply hc.congr
  intro q hq
  have hw₀p : ContinuousOn (fun z : ℝ × X => w q.1 z.1 z.2) (U ×ˢ univ) :=
    hw₀.comp
      (show ContinuousOn (fun z : ℝ × X => ((q.1, z.1), z.2)) (U ×ˢ univ) by fun_prop)
      (fun z hz => ⟨⟨mem_univ q.1, hz.1⟩, hz.2⟩)
  have hRjp (j : ℕ) : ContinuousOn (fun z : ℝ × X =>
      iteratedDeriv j (fun t => R q.1 t z.2) z.1) (U ×ˢ univ) :=
    (hRj j).comp
      (show ContinuousOn (fun z : ℝ × X => ((q.1, z.1), z.2)) (U ×ˢ univ) by fun_prop)
      (fun z hz => ⟨⟨mem_univ q.1, hz.1⟩, hz.2⟩)
  have hfjp (j : ℕ) : ContinuousOn (fun z : ℝ × X =>
      iteratedDeriv j (fun t => f q.1 t z.2) z.1) (U ×ˢ univ) :=
    (hfj j).comp
      (show ContinuousOn (fun z : ℝ × X => ((q.1, z.1), z.2)) (U ×ˢ univ) by fun_prop)
      (fun z hz => ⟨⟨mem_univ q.1, hz.1⟩, hz.2⟩)
  have hw₁p : ContinuousOn (fun z : ℝ × X =>
      deriv (fun s => w q.1 s z.2) z.1) (U ×ˢ univ) :=
    hw₁.comp
      (show ContinuousOn (fun z : ℝ × X => ((q.1, z.1), z.2)) (U ×ˢ univ) by fun_prop)
      (fun z hz => ⟨⟨mem_univ q.1, hz.1⟩, hz.2⟩)
  dsimp only
  rw [iteratedDeriv_integral_withDensity_evolution μ hU (hw q.1) (hR q.1) (hf q.1)
    hw₀p hw₁p hRjp hfjp (hn q.1) (hevol q.1) n hq.2]
  have hwt : Continuous (w q.1 q.2) := hw₀p.comp_continuous
    (continuous_const.prodMk continuous_id) (fun z => ⟨hq.2, mem_univ z⟩)
  have he := integral_withDensity_eq_integral_toReal_smul (μ := μ)
    (ENNReal.continuous_ofReal.comp hwt).measurable (by simp)
    (((densityTimeDerivative (R q.1))^[n] (f q.1)) q.2)
  simpa [Function.comp_def, hn q.1 q.2 hq.2] using he

end DifferentialGeometry.Integral.Measure
