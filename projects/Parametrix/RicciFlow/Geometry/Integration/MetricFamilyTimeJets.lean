/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.VolumeDensityTimeJets
import RicciFlow.Analysis.Integration.CompactIntegralJets

/-!
# Finite time regularity of actual compact Riemannian integrals

Original chart Gram entries and the original integrand supply time jets only
through the requested order. The actual positive volume density is derived
from those entries and integrated against a fixed reference Riemannian measure.
There is no scalar-curvature detour, extra time derivative, or differentiability
assumption on the external topological parameter. The manifold may have corners.
-/

noncomputable section
open Set Filter Topology Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold

namespace DifferentialGeometry.Integral.Measure

private theorem finite_smul_timeJets {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ∞) {U : Set ℝ} (hU : IsOpen U)
    {a : X → ℝ → ℝ} {b : X → ℝ → V}
    (ha : ∀ x, ContDiffOn ℝ N (a x) U) (hb : ∀ x, ContDiffOn ℝ N (b x) U)
    (haj : ∀ j : ℕ, (j : ℕ∞) ≤ N →
      ContinuousOn (fun z : X × ℝ => iteratedDeriv j (a z.1) z.2) (univ ×ˢ U))
    (hbj : ∀ j : ℕ, (j : ℕ∞) ≤ N →
      ContinuousOn (fun z : X × ℝ => iteratedDeriv j (b z.1) z.2) (univ ×ˢ U))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : X × ℝ => iteratedDeriv n
      (fun t => a z.1 t • b z.1 t) z.2) (univ ×ˢ U) := by
  have hc := continuousOn_finsetSum (Finset.range (n + 1)) (fun i hi =>
    ((haj i (le_trans (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn)).smul
      (hbj (n - i) (le_trans (by exact_mod_cast Nat.sub_le n i) hn))).const_smul
        (n.choose i))
  apply hc.congr
  intro z hz
  have ha' : ContDiffAt ℝ n (a z.1) z.2 :=
    ((ha z.1).contDiffAt (hU.mem_nhds hz.2)).of_le (by exact_mod_cast hn)
  have hb' : ContDiffAt ℝ n (b z.1) z.2 :=
    ((hb z.1).contDiffAt (hU.mem_nhds hz.2)).of_le (by exact_mod_cast hn)
  simpa only [iteratedDerivWithin_univ, Pi.smul_def, Pi.smul_def'] using
    iteratedDerivWithin_smul (mem_univ z.2) uniqueDiffOn_univ
      ha'.contDiffWithinAt hb'.contDiffWithinAt

variable {P E H M : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private local instance instMeasurableSpaceMetricFamily : MeasurableSpace M := borel M
private local instance instBorelSpaceMetricFamily : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace V] in
private theorem weighted_metric_timeJets (N : ℕ∞) (q : SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U) {g : P → ℝ → SmoothRiemannianMetric I M}
    (hg : ∀ p α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g p t) α x i j) U)
    (hgj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g z.1.1 t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : P → ℝ → M → V} (hf : ∀ p x, ContDiffOn ℝ N (fun t => f p t x) U)
    (hfj : ∀ n : ℕ, (n : ℕ∞) ≤ N → ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => f z.1.1 t z.2) z.1.2) ((univ ×ˢ U) ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : (P × ℝ) × M => iteratedFDeriv ℝ n
      (fun t => riemannianVolumeDensity q (g z.1.1 t) z.2 • f z.1.1 t z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ) := by
  have hwj := continuousOn_iteratedDeriv_riemannianVolumeDensity_of_chartGramTimeJets_of_le
    N q hU hg hgj
  have hc := finite_smul_timeJets N hU
    (fun z : P × M =>
      contDiffOn_riemannianVolumeDensity_of_chartGramTimeRegularity N q (hg z.1) z.2)
    (fun z : P × M => hf z.1 z.2)
    (fun j hj => (hwj j hj).comp (by fun_prop : ContinuousOn
      (fun z : (P × M) × ℝ => ((z.1.1, z.2), z.1.2)) (univ ×ˢ U))
        (fun z hz => ⟨⟨mem_univ _, hz.2⟩, mem_univ _⟩))
    (fun j hj => (hfj j hj).comp (by fun_prop : ContinuousOn
      (fun z : (P × M) × ℝ => ((z.1.1, z.2), z.1.2)) (univ ×ˢ U))
        (fun z hz => ⟨⟨mem_univ _, hz.2⟩, mem_univ _⟩)) n hn
  have hc' := hc.comp (by fun_prop : ContinuousOn
    (fun z : (P × ℝ) × M => ((z.1.1, z.2), z.1.2)) ((univ ×ˢ U) ×ˢ univ))
      (fun z hz => ⟨mem_univ _, hz.1.2⟩)
  simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_def] using
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) V).continuous.comp_continuousOn hc'

/-- Original metric and integrand time jets through order `N` produce joint
continuity of each actual integral time derivative through that same order.
The parameter is arbitrary topological; neither density jets nor higher metric
jets are hypotheses. This includes `N = 0` and `N = ∞`. -/
theorem continuousOn_iteratedDeriv_riemannianIntegral_of_chartGramTimeJets_of_le
    (N : ℕ∞) {U : Set ℝ} (hU : IsOpen U)
    {g : P → ℝ → SmoothRiemannianMetric I M}
    (hg : ∀ p α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g p t) α x i j) U)
    (hgj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g z.1.1 t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : P → ℝ → M → V} (hf : ∀ p x, ContDiffOn ℝ N (fun t => f p t x) U)
    (hfj : ∀ n : ℕ, (n : ℕ∞) ≤ N → ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => f z.1.1 t z.2) z.1.2) ((univ ×ˢ U) ×ˢ univ))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : P × ℝ => iteratedDeriv n
      (fun t => ∫ x, f z.1 t x ∂riemannianVolumeMeasure I M (g z.1 t)) z.2)
      (univ ×ˢ U) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  intro z hz
  let q := g z.1 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hs (p : P) (x : M) :=
    (contDiffOn_riemannianVolumeDensity_of_chartGramTimeRegularity N q (hg p) x).smul (hf p x)
  have hc := continuousOn_iteratedFDeriv_integral_compactOn_of_le N μ hU
    (F := fun p t x => riemannianVolumeDensity q (g p t) x • f p t x) hs
    (weighted_metric_timeJets N q hU hg hgj hf hfj) n hn
  have hd := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) V).symm.continuous
    |>.comp_continuousOn hc
  have heq (p : P) : (fun t => ∫ x, f p t x ∂riemannianVolumeMeasure I M (g p t)) =
      (fun t => ∫ x, riemannianVolumeDensity q (g p t) x • f p t x ∂μ) := by
    funext t
    exact integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g p t) (f p t)
  simpa only [heq, iteratedDeriv_eq_equiv_comp, Function.comp_def,
    Pi.smul_def, Pi.smul_def'] using hd z hz

/-- A compact Riemannian integral is `C^N` in time from only the original
metric and integrand time regularity and joint jets through order `N`.
No derivative of order `N + 1` or metric evolution equation is required. -/
theorem contDiffOn_riemannianIntegral_of_chartGramTimeJets (N : ℕ∞)
    {U : Set ℝ} (hU : IsOpen U) {g : ℝ → SmoothRiemannianMetric I M}
    (hg : ∀ α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g t) α x i j) U)
    (hgj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : ℝ × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g t) α z.2 i j) z.1)
        (U ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : ℝ → M → V} (hf : ∀ x, ContDiffOn ℝ N (fun t => f t x) U)
    (hfj : ∀ n : ℕ, (n : ℕ∞) ≤ N → ContinuousOn (fun z : ℝ × M =>
      iteratedDeriv n (fun t => f t z.2) z.1) (U ×ˢ univ)) :
    ContDiffOn ℝ N (fun t => ∫ x, f t x ∂riemannianVolumeMeasure I M (g t)) U := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let q := g 0
  let μ := riemannianVolumeMeasure I M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hgj' (α : M) (i j : Fin (Module.finrank ℝ E)) (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
      ContinuousOn (fun z : (Unit × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (hgj α i j n hn).comp (f := fun z : (Unit × ℝ) × M => (z.1.2, z.2))
      (by fun_prop : ContinuousOn (fun z : (Unit × ℝ) × M => (z.1.2, z.2))
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
      (fun z hz => ⟨hz.1.2, hz.2⟩)
  have hfj' (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
      ContinuousOn (fun z : (Unit × ℝ) × M =>
        iteratedDeriv n (fun t => f t z.2) z.1.2) ((univ ×ˢ U) ×ˢ univ) :=
    (hfj n hn).comp (f := fun z : (Unit × ℝ) × M => (z.1.2, z.2))
      (by fun_prop : ContinuousOn (fun z : (Unit × ℝ) × M => (z.1.2, z.2))
        ((univ ×ˢ U) ×ˢ univ)) (fun z hz => ⟨hz.1.2, hz.2⟩)
  have hj (n : ℕ) (hn : (n : ℕ∞) ≤ N) : ContinuousOn (fun z : ℝ × M =>
      iteratedFDeriv ℝ n (fun t => riemannianVolumeDensity q (g t) z.2 • f t z.2) z.1)
      (U ×ˢ univ) := by
    have hj' := weighted_metric_timeJets (I := I) (P := Unit) (V := V) N q hU
      (g := fun _ => g) (f := fun _ => f) (fun _ => hg) hgj' (fun _ => hf) hfj' n hn
    exact hj'.comp (by fun_prop : ContinuousOn
      (fun z : ℝ × M => (((), z.1), z.2)) (U ×ˢ univ))
      (fun z hz => ⟨⟨mem_univ _, hz.1⟩, hz.2⟩)
  have hs (x : M) : ContDiffOn ℝ N
      (fun t => riemannianVolumeDensity q (g t) x • f t x) U :=
    (contDiffOn_riemannianVolumeDensity_of_chartGramTimeRegularity N q hg x).smul (hf x)
  have hc := contDiffOn_integral_compactOn_of_jet_continuity N μ hU hs hj
  apply hc.congr
  intro t _
  exact integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t) (f t)

end DifferentialGeometry.Integral.Measure
