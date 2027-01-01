/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.MetricComparison
import RicciFlow.MeasureTheory.WassersteinOne.Product
import RicciFlow.MeasureTheory.Integral.UniformProbability
import RicciFlow.Topology.ContinuousMap.Bounded.LipschitzCompact
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact dual Wasserstein calculus (ER-BASE-W1).

Weak convergence implies dual-distance convergence along arbitrary filters by
the anchored Lipschitz finite-net argument. The explicit finite metric retains
the canonical weak topology and is not installed as a global instance. Joint
continuity includes explicit changing metrics with factors tending to one.
Ordinary integral laws derive their genuine finiteness from compactness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

variable [CompactSpace X]

omit [OpensMeasurableSpace X] in
/-- On a compact space the dual supremum can test all 1-Lipschitz functions. -/
theorem wassersteinOne_le_iff_lipschitz (μ ν : ProbabilityMeasure X) (r : ℝ≥0∞) :
    wassersteinOne μ ν ≤ r ↔ ∀ f : X → ℝ, LipschitzWith 1 f →
      ENNReal.ofReal ((∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)) ≤ r := by
  constructor
  · intro h f hf
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩
    exact (ofReal_integral_sub_le_wassersteinOne μ ν g hf).trans h
  · intro h
    exact (wassersteinOne_le_iff μ ν r).2 fun f hf => h f hf

/-- Compactness removes the bounded-test packaging from the Lipschitz integral bound. -/
theorem abs_integral_sub_le_lipschitz_mul_wassersteinOne_toReal
    (μ ν : ProbabilityMeasure X) {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)| ≤
      L * (wassersteinOne μ ν).toReal := by
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩
  have h := edist_integral_le_lipschitz_mul_wassersteinOne μ ν g hf
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (wassersteinOne_ne_top μ ν)) h
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.coe_toReal, g,
    BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using h'

/-- The Dirac first moment is a finite ordinary integral on a compact space. -/
theorem wassersteinOne_dirac_eq_ofReal_integral (x : X) (μ : ProbabilityMeasure X) :
    wassersteinOne (Measure.dirac x).toProbabilityMeasure μ =
      ENNReal.ofReal (∫ y, dist x y ∂(μ : Measure X)) := by
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => dist x y, continuous_const.dist continuous_id⟩
  have hg : Integrable (fun y => dist x y) (μ : Measure X) := by
    have hcoe : (g : X → ℝ) = fun y => dist x y := rfl
    rw [← hcoe]
    exact g.integrable (μ : Measure X)
  rw [wassersteinOne_dirac, ofReal_integral_eq_lintegral_ofReal hg
    (ae_of_all _ fun _ => dist_nonneg)]
  simp only [edist_dist]

/-- Compactness makes the independent-product cost an ordinary finite double integral. -/
theorem wassersteinOne_toReal_le_integral_integral_dist (μ ν : ProbabilityMeasure X) :
    (wassersteinOne μ ν).toReal ≤
      ∫ y, ∫ x, dist x y ∂(μ : Measure X) ∂(ν : Measure X) := by
  let F : (X × X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩
  have hF : Integrable (fun p : X × X => dist p.1 p.2)
      ((μ : Measure X).prod (ν : Measure X)) := by
    have hcoe : (F : X × X → ℝ) = fun p => dist p.1 p.2 := rfl
    rw [← hcoe]
    exact F.integrable _
  have hcost : (∫⁻ y, ∫⁻ x, edist x y ∂(μ : Measure X) ∂(ν : Measure X)) =
      ENNReal.ofReal (∫ y, ∫ x, dist x y ∂(μ : Measure X) ∂(ν : Measure X)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF.integral_prod_right
      (ae_of_all _ fun _ => integral_nonneg fun _ => dist_nonneg)]
    apply lintegral_congr
    intro y
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => dist x y, continuous_id.dist continuous_const⟩
    have hg : Integrable (fun x => dist x y) (μ : Measure X) := by
      have hcoe : (g : X → ℝ) = fun x => dist x y := rfl
      rw [← hcoe]
      exact g.integrable _
    rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => dist_nonneg)]
    simp only [edist_dist]
  have h := wassersteinOne_le_lintegral_lintegral_edist μ ν
  rw [hcost] at h
  simpa only [ENNReal.toReal_ofReal
    (integral_nonneg fun _ => integral_nonneg fun _ => dist_nonneg)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Weak convergence on a compact space implies dual-distance convergence for arbitrary filters. -/
theorem tendsto_wassersteinOne_zero_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => wassersteinOne (μs i) μ) l (𝓝 0) := by
  classical
  have : Nonempty X := μ.nonempty
  let x₀ : X := Classical.choice inferInstance
  let A : Set (X →ᵇ ℝ) := {f | LipschitzWith 1 f ∧ f x₀ = 0}
  have hA : IsCompact A :=
    BoundedContinuousFunction.isCompact_setOf_lipschitzWith_apply_eq 1 x₀ 0
  apply (ENNReal.tendsto_toReal_zero_iff fun i => wassersteinOne_ne_top (μs i) μ).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : 0 < ε / 6 := by positivity
  obtain ⟨t, _, ht, hcover⟩ := hA.finite_cover_balls hsmall
  have hevent : ∀ᶠ i in l, ∀ f ∈ t,
      dist (∫ x, f x ∂(μs i : Measure X)) (∫ x, f x ∂(μ : Measure X)) < ε / 6 := by
    apply ht.eventually_all.mpr
    intro f _
    exact (Metric.tendsto_nhds.mp
      ((continuous_integral_boundedContinuousFunction f).tendsto μ |>.comp hμ)) _ hsmall
  filter_upwards [hevent] with i hi
  have hbound : wassersteinOne (μs i) μ ≤ ENNReal.ofReal (ε / 2) := by
    apply (wassersteinOne_le_iff _ _ _).2
    intro f hf
    let g : X →ᵇ ℝ := f - BoundedContinuousFunction.const X (f x₀)
    have hg : g ∈ A := by
      constructor
      · apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa only [g, BoundedContinuousFunction.sub_apply,
          BoundedContinuousFunction.const_apply, dist_sub_right] using hf.dist_le_mul x y
      · simp [g]
    obtain ⟨f₀, hf₀, hnear⟩ := mem_iUnion₂.mp (hcover hg)
    have hdist : dist g f₀ < ε / 6 := hnear
    have hleft := (lipschitzWith_integral_boundedContinuousFunction (μs i)).dist_le_mul g f₀
    have hright := (lipschitzWith_integral_boundedContinuousFunction μ).dist_le_mul g f₀
    simp only [NNReal.coe_one, one_mul] at hleft hright
    have htest : dist (∫ x, g x ∂(μs i : Measure X))
        (∫ x, g x ∂(μ : Measure X)) < ε / 2 := by
      calc
        _ ≤ dist (∫ x, g x ∂(μs i : Measure X)) (∫ x, f₀ x ∂(μs i : Measure X)) +
            dist (∫ x, f₀ x ∂(μs i : Measure X)) (∫ x, f₀ x ∂(μ : Measure X)) +
            dist (∫ x, f₀ x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) :=
          dist_triangle4 _ _ _ _
        _ < _ := by rw [dist_comm (∫ x, f₀ x ∂(μ : Measure X))]; linarith [hi f₀ hf₀]
    have heq : (∫ x, g x ∂(μs i : Measure X)) - ∫ x, g x ∂(μ : Measure X) =
        (∫ x, f x ∂(μs i : Measure X)) - ∫ x, f x ∂(μ : Measure X) := by
      simp only [g, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply]
      rw [integral_sub (f.integrable _) (integrable_const _),
        integral_sub (f.integrable _) (integrable_const _)]
      simp
    rw [Real.dist_eq, heq] at htest
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans htest.le)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
    hreal.trans_lt (by linarith : ε / 2 < ε)

/-- The finite dual distance satisfies the ordinary triangle inequality. -/
theorem wassersteinOne_toReal_triangle (μ ν ξ : ProbabilityMeasure X) :
    (wassersteinOne μ ξ).toReal ≤
      (wassersteinOne μ ν).toReal + (wassersteinOne ν ξ).toReal := by
  simpa only [ENNReal.toReal_add (wassersteinOne_ne_top μ ν) (wassersteinOne_ne_top ν ξ)]
    using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨wassersteinOne_ne_top μ ν, wassersteinOne_ne_top ν ξ⟩)
      (wassersteinOne_triangle μ ν ξ)

/-- Changing both probability arguments costs at most their separate dual distances. -/
theorem abs_wassersteinOne_toReal_sub_le (μ₁ ν₁ μ₂ ν₂ : ProbabilityMeasure X) :
    |(wassersteinOne μ₁ ν₁).toReal - (wassersteinOne μ₂ ν₂).toReal| ≤
      (wassersteinOne μ₁ μ₂).toReal + (wassersteinOne ν₁ ν₂).toReal := by
  have h1 := wassersteinOne_toReal_triangle μ₁ μ₂ ν₁
  have h2 := wassersteinOne_toReal_triangle μ₂ ν₂ ν₁
  have h3 := wassersteinOne_toReal_triangle μ₂ μ₁ ν₂
  have h4 := wassersteinOne_toReal_triangle μ₁ ν₁ ν₂
  rw [wassersteinOne_comm ν₂ ν₁] at h2
  rw [wassersteinOne_comm μ₂ μ₁] at h3
  rw [abs_le]
  constructor <;> linarith

/-- Joint continuity of the finite dual distance in the canonical weak topology. -/
theorem continuous_wassersteinOne_toReal :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
      (wassersteinOne p.1 p.2).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hleft := (ENNReal.tendsto_toReal_zero_iff
    (fun q : ProbabilityMeasure X × ProbabilityMeasure X => wassersteinOne_ne_top q.1 p.1)).mpr
      (tendsto_wassersteinOne_zero_of_tendsto (continuous_fst.tendsto p))
  have hright := (ENNReal.tendsto_toReal_zero_iff
    (fun q : ProbabilityMeasure X × ProbabilityMeasure X => wassersteinOne_ne_top q.2 p.2)).mpr
      (tendsto_wassersteinOne_zero_of_tendsto (continuous_snd.tendsto p))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hleft.add hright)
  · exact fun _ => dist_nonneg
  · intro q
    exact abs_wassersteinOne_toReal_sub_le q.1 q.2 p.1 p.2

/-- Joint continuity of the canonical extended-valued dual distance on a compact space. -/
theorem continuous_wassersteinOne :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
      wassersteinOne p.1 p.2) := by
  have h := ENNReal.continuous_ofReal.comp (continuous_wassersteinOne_toReal (X := X))
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (wassersteinOne_ne_top _ _)] using h

/-- Joint continuity persists for explicit metrics whose two comparison factors tend to 1. -/
theorem tendsto_wassersteinOne_of_metric_comparison
    {ι : Type*} {l : Filter ι} (d : ι → PseudoMetricSpace X)
    {μs νs : ι → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    {c C : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hlower : ∀ i x y, c i * dist x y ≤ (d i).dist x y)
    (hupper : ∀ i x y, (d i).dist x y ≤ C i * dist x y)
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hclim : Tendsto c l (𝓝 1)) (hClim : Tendsto C l (𝓝 1)) :
    Tendsto (fun i => @wassersteinOne X (d i) _ (μs i) (νs i)) l
      (𝓝 (wassersteinOne μ ν)) := by
  have hw := (continuous_wassersteinOne.tendsto (μ, ν)).comp (hμ.prodMk_nhds hν)
  have hcle : Tendsto (fun i => (c i : ℝ≥0∞)) l (𝓝 1) := by
    exact_mod_cast ENNReal.continuous_coe.tendsto (1 : ℝ≥0) |>.comp hclim
  have hCle : Tendsto (fun i => (C i : ℝ≥0∞)) l (𝓝 1) := by
    exact_mod_cast ENNReal.continuous_coe.tendsto (1 : ℝ≥0) |>.comp hClim
  have hlow : Tendsto (fun i => (c i : ℝ≥0∞) * wassersteinOne (μs i) (νs i)) l
      (𝓝 (wassersteinOne μ ν)) := by
    simpa using ENNReal.Tendsto.mul hcle (by simp) hw (by simp)
  have hupp : Tendsto (fun i => (C i : ℝ≥0∞) * wassersteinOne (μs i) (νs i)) l
      (𝓝 (wassersteinOne μ ν)) := by
    simpa using ENNReal.Tendsto.mul hCle (by simp) hw (by simp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
  · intro i
    exact mul_wassersteinOne_le_of_le_dist inferInstance (d i) (μs i) (νs i)
      (hc i) (hlower i)
  · intro i
    exact wassersteinOne_le_of_dist_le inferInstance (d i) (μs i) (νs i) (hupper i)

variable [BorelSpace X]

@[instance_reducible] private def wassersteinOneRawMetric : MetricSpace (ProbabilityMeasure X) where
  dist μ ν := (wassersteinOne μ ν).toReal
  dist_self μ := by simp
  dist_comm μ ν := congrArg ENNReal.toReal (wassersteinOne_comm μ ν)
  dist_triangle := wassersteinOne_toReal_triangle
  eq_of_dist_eq_zero := by
    intro μ ν h
    apply (wassersteinOne_eq_zero_iff μ ν).mp
    exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (wassersteinOne_ne_top μ ν)

private theorem wassersteinOneRawMetric_topology :
    (wassersteinOneRawMetric (X := X)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := by
  apply TopologicalSpace.ext_nhds
  intro μ
  have hforward : Tendsto (fun ν : ProbabilityMeasure X => ν)
      (@nhds _ (wassersteinOneRawMetric (X := X)).toUniformSpace.toTopologicalSpace μ)
      (𝓝 μ) := by
    let : TopologicalSpace (ProbabilityMeasure X) :=
      (wassersteinOneRawMetric (X := X)).toUniformSpace.toTopologicalSpace
    let : MetricSpace (ProbabilityMeasure X) := wassersteinOneRawMetric
    apply tendsto_of_wassersteinOne_tendsto_zero
    apply (ENNReal.tendsto_toReal_zero_iff fun ν => wassersteinOne_ne_top ν μ).mp
    change Tendsto (fun ν => dist ν μ) (𝓝 μ) (𝓝 0)
    exact tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hbackward : Tendsto (fun ν : ProbabilityMeasure X => ν) (𝓝 μ)
      (@nhds _ (wassersteinOneRawMetric (X := X)).toUniformSpace.toTopologicalSpace μ) := by
    have h := tendsto_wassersteinOne_zero_of_tendsto
      (tendsto_id : Tendsto (fun ν : ProbabilityMeasure X => ν) (𝓝 μ) (𝓝 μ))
    have ht := (ENNReal.tendsto_toReal_zero_iff fun ν => wassersteinOne_ne_top ν μ).mpr h
    let : TopologicalSpace (ProbabilityMeasure X) :=
      (wassersteinOneRawMetric (X := X)).toUniformSpace.toTopologicalSpace
    let : MetricSpace (ProbabilityMeasure X) := wassersteinOneRawMetric
    exact tendsto_iff_dist_tendsto_zero.mpr ht
  apply le_antisymm
  · simpa only [Filter.Tendsto, Filter.map_id'] using hforward
  · simpa only [Filter.Tendsto, Filter.map_id'] using hbackward

/-- An explicit dual Wasserstein metric retaining the canonical weak topology.
This is deliberately not a global instance. -/
@[instance_reducible] def wassersteinOneMetricSpace : MetricSpace (ProbabilityMeasure X) :=
  wassersteinOneRawMetric.replaceTopology wassersteinOneRawMetric_topology.symm

/-- The explicit metric uses exactly the finite canonical dual distance. -/
@[simp] theorem wassersteinOneMetricSpace_dist (μ ν : ProbabilityMeasure X) :
    (wassersteinOneMetricSpace (X := X)).dist μ ν = (wassersteinOne μ ν).toReal := rfl

/-- The explicit metric's topology is definitionally the canonical weak topology. -/
theorem wassersteinOneMetricSpace_topology :
    (wassersteinOneMetricSpace (X := X)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := rfl

/-- Compact dual-distance convergence is exactly weak convergence, for arbitrary filters. -/
theorem tendsto_iff_wassersteinOne_tendsto_zero {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i => wassersteinOne (μs i) μ) l (𝓝 0) := by
  constructor
  · exact tendsto_wassersteinOne_zero_of_tendsto
  · intro h
    let : MetricSpace (ProbabilityMeasure X) := wassersteinOneMetricSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact (ENNReal.tendsto_toReal_zero_iff fun i => wassersteinOne_ne_top (μs i) μ).mpr h

end MeasureTheory.ProbabilityMeasure
