/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact integration of differentiable families and their actual derivatives

Derivatives are taken only in the normed variable `E`. The compact integration
space `X` need not have a smooth structure. The external parameter space `P`
is arbitrary topological: no differentiability, countability, local compactness
or separation hypothesis on it is used. All integrated derivatives are genuine
Bochner integrals of the actual `iteratedFDeriv` of the input functions.
The finite-order theorems use only input derivatives up to the stated order;
the smooth versions specialize the same proof to `N = ∞`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {X E V : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem integral_jet_hasFDerivAt (N : ℕ∞) (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → X → V}
    (hs : ∀ z, ContDiffOn ℝ N (fun x => F x z) U)
    (hj : ∀ j : ℕ, (j : ℕ∞) ≤ N → ContinuousOn (fun q : E × X =>
      iteratedFDeriv ℝ j (fun x => F x q.2) q.1) (U ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) < N) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ z, iteratedFDeriv ℝ n (fun w => F w z) y ∂μ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) V)
        (∫ z, iteratedFDeriv ℝ (n + 1) (fun w => F w z) x ∂μ)) x := by
  let : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E [×n]→L[ℝ] V) := inferInstance
  have hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ N := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.natCast_add_one_le_iff.mpr hn)
  let L := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => E) V).toContinuousLinearEquiv
  have hc : ContinuousOn (fun q : E × X =>
      fderiv ℝ (iteratedFDeriv ℝ n (fun w => F w q.2)) q.1) (U ×ˢ univ) := by
    simpa only [fderiv_iteratedFDeriv, Function.comp_def, L,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      L.continuous.comp_continuousOn (hj (n + 1) hn1)
  have hd := hasFDerivAt_integral_compactOn μ hU
    (fun y z => iteratedFDeriv ℝ n (fun w => F w z) y)
    (fun y z => fderiv ℝ (iteratedFDeriv ℝ n (fun w => F w z)) y)
    (hj n hn.le) hc
    (fun y hy z => ((hs z).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast hn)
      |>.hasFDerivAt) x hx
  apply hd.congr_fderiv
  have hcx := (hj (n + 1) hn1).comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨hx, mem_univ z⟩)
  have hi := integrableOn_univ.mp
    (hcx.continuousOn.integrableOn_compact (μ := μ) isCompact_univ)
  exact L.toContinuousLinearMap.integral_comp_comm hi

/-- Every actual derivative of order at most `N` in `E` commutes with integration over
the compact space `X`. Only `C^N` spatial slices and jointly continuous input derivatives
through order `N` are required, including when `N = 0` or `N = ∞`. -/
theorem iteratedFDeriv_integral_compactOn_of_le (N : ℕ∞) (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → X → V}
    (hs : ∀ z, ContDiffOn ℝ N (fun x => F x z) U)
    (hj : ∀ j : ℕ, (j : ℕ∞) ≤ N → ContinuousOn (fun q : E × X =>
      iteratedFDeriv ℝ j (fun x => F x q.2) q.1) (U ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ n (fun y => ∫ z, F y z ∂μ) x =
      ∫ z, iteratedFDeriv ℝ n (fun y => F y z) x ∂μ := by
  have hi (j : ℕ) (hjN : (j : ℕ∞) ≤ N) {y : E} (hy : y ∈ U) :
      Integrable (fun z => iteratedFDeriv ℝ j (fun w => F w z) y) μ := by
    have hc := (hj j hjN).comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hy, mem_univ z⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  induction n generalizing x with
  | zero =>
      ext v
      simpa only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) V v).integral_comp_comm
          (hi 0 (by simp) hx)
  | succ n ih =>
      have hnlt : (n : ℕ∞) < N := by
        exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
      have hd := integral_jet_hasFDerivAt N μ hU hs hj n hnlt hx
      have he : iteratedFDeriv ℝ n (fun y => ∫ z, F y z ∂μ) =ᶠ[𝓝 x]
          (fun y => ∫ z, iteratedFDeriv ℝ n (fun w => F w z) y ∂μ) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hnlt.le hy
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq, hd.fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => E) V).symm_apply_apply _

/-- Integrating `C^N` spatial slices with jointly continuous input derivatives through
order `N` produces a `C^N` function on the original open domain. Continuity of the
top derivative is obtained directly by integration; no derivative of order `N + 1`
is required. -/
theorem contDiffOn_integral_compactOn_of_jet_continuity (N : ℕ∞) (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → X → V}
    (hs : ∀ z, ContDiffOn ℝ N (fun x => F x z) U)
    (hj : ∀ j : ℕ, (j : ℕ∞) ≤ N → ContinuousOn (fun q : E × X =>
      iteratedFDeriv ℝ j (fun x => F x q.2) q.1) (U ×ˢ univ)) :
    ContDiffOn ℝ N (fun y => ∫ z, F y z ∂μ) U := by
  apply contDiffOn_of_continuousOn_differentiableOn
  · intro n hn
    have hc : ContinuousOn (fun y => ∫ z, iteratedFDeriv ℝ n (fun w => F w z) y ∂μ) U :=
      continuousOn_integral_of_compact_support (μ := μ) isCompact_univ (hj n hn)
        (fun _ z _ hz => (hz (mem_univ z)).elim)
    apply hc.congr
    intro x hx
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen n hU hx]
    exact iteratedFDeriv_integral_compactOn_of_le N μ hU hs hj n hn hx
  · intro n hn x hx
    have hd := integral_jet_hasFDerivAt N μ hU hs hj n hn hx
    have he : iteratedFDerivWithin ℝ n (fun y => ∫ z, F y z ∂μ) U =ᶠ[𝓝 x]
        (fun y => ∫ z, iteratedFDeriv ℝ n (fun w => F w z) y ∂μ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen n hU hy]
      exact iteratedFDeriv_integral_compactOn_of_le N μ hU hs hj n hn.le hy
    exact (hd.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

/-- An arbitrary topological parameter preserves joint continuity of the integrated
`E`-derivatives through order `N`. Neither differentiability nor countability is
required of the parameter space `P`, and `X` needs no smooth structure. -/
theorem continuousOn_iteratedFDeriv_integral_compactOn_of_le (N : ℕ∞)
    {P : Type*} [TopologicalSpace P]
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    {F : P → E → X → V}
    (hs : ∀ p z, ContDiffOn ℝ N (fun x => F p x z) U)
    (hj : ∀ j : ℕ, (j : ℕ∞) ≤ N → ContinuousOn (fun q : (P × E) × X =>
      iteratedFDeriv ℝ j (fun x => F q.1.1 x q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun x => ∫ z, F q.1 x z ∂μ) q.2) (univ ×ˢ U) := by
  have hc : ContinuousOn (fun q : P × E =>
      ∫ z, iteratedFDeriv ℝ n (fun x => F q.1 x z) q.2 ∂μ) (univ ×ˢ U) :=
    continuousOn_integral_of_compact_support (μ := μ) isCompact_univ (hj n hn)
      (fun _ z _ hz => (hz (mem_univ z)).elim)
  apply hc.congr
  intro q hq
  apply iteratedFDeriv_integral_compactOn_of_le N μ hU (hs q.1) _ n hn hq.2
  intro j hjN
  exact (hj j hjN).comp (by fun_prop : ContinuousOn
    (fun w : E × X => ((q.1, w.1), w.2)) (U ×ˢ univ))
    (fun _ hw => ⟨⟨mem_univ _, hw.1⟩, hw.2⟩)

/-- Every actual derivative in `E` commutes with integration over the compact space `X`.
Smoothness in `E` and joint continuity of the input derivatives are sufficient;
no derivatives in `X` are required. -/
theorem iteratedFDeriv_integral_compactOn (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → X → V}
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun x => F x z) U)
    (hj : ∀ j, ContinuousOn (fun q : E × X =>
      iteratedFDeriv ℝ j (fun x => F x q.2) q.1) (U ×ˢ univ))
    (n : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ n (fun y => ∫ z, F y z ∂μ) x =
      ∫ z, iteratedFDeriv ℝ n (fun y => F y z) x ∂μ := by
  exact iteratedFDeriv_integral_compactOn_of_le ⊤ μ hU hs (fun j _ => hj j) n le_top hx

/-- Integrating a family with smooth `E`-slices and jointly continuous input derivatives
produces a smooth function on the original open `E`-domain. -/
theorem contDiffOn_integral_compactOn (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → X → V}
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun x => F x z) U)
    (hj : ∀ j, ContinuousOn (fun q : E × X =>
      iteratedFDeriv ℝ j (fun x => F x q.2) q.1) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun y => ∫ z, F y z ∂μ) U := by
  exact contDiffOn_integral_compactOn_of_jet_continuity ⊤ μ hU hs (fun j _ => hj j)

/-- An arbitrary topological parameter preserves joint continuity of every integrated
`E`-derivative. Only the input derivatives are assumed continuous; there are no derivatives
or countability hypotheses in the parameter space `P`, or smoothness hypotheses on `X`. -/
theorem continuousOn_iteratedFDeriv_integral_compactOn {P : Type*} [TopologicalSpace P]
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    {F : P → E → X → V}
    (hs : ∀ p z, ContDiffOn ℝ ∞ (fun x => F p x z) U)
    (hj : ∀ j, ContinuousOn (fun q : (P × E) × X =>
      iteratedFDeriv ℝ j (fun x => F q.1.1 x q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ))
    (n : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun x => ∫ z, F q.1 x z ∂μ) q.2) (univ ×ˢ U) := by
  exact continuousOn_iteratedFDeriv_integral_compactOn_of_le ⊤ μ hU hs
    (fun j _ => hj j) n le_top

end DifferentialGeometry.Integral.Measure
