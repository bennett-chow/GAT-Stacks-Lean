/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiable
import RicciFlow.Geometry.Operator.Hessian.Linearity
import DifferentialGeometry.Geometry.Metric.CompactDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Coordinates.Fields.LocalScalarRegularity

/-! # Closure properties of weakly twice differentiable functions (Bamler III, Prop. 4.7)

Source: arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.7
(`Prop_what_is_weakly_2_diff`), boundaryless case.

The six clauses of Proposition 4.7 are frozen below as statement-only `Prop`s:
`C2Statement`, `AddStatement`, `SubStatement`, `MulStatement`, `AbsStatement` and
`BundleNormStatement`. The first three are proved here over named infrastructure statements,
which are also statement-only and are not proved here:

* `HessianNormContinuousOnStatement`: the Hessian norm of a function that is `C²` on an open set
  is continuous there (used for measurability and local bounds);
* `HessianAddOnStatement`: `hessTensorAt` is additive for functions that are `C²` on an open set
  (the pinned additivity lemmas need global `C^∞`);
* `MetricIndependenceStatement`: the remark after Definition 4.6, that the metric does not matter;
* `MetricExistsStatement`: the manifold carries a smooth Riemannian metric.

For a fixed metric, sums and differences need only the first two
(`WeaklyTwiceDifferentiableWrt.add`, `WeaklyTwiceDifferentiableWrt.sub`), and `C²` functions
need only the first (`weaklyTwiceDifferentiableWrt_of_contMDiff`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-! ### Proposition 4.7, frozen as statements -/

variable (I M) in
/-- Prop. 4.7, first clause: every `C²` function is weakly twice differentiable. -/
def C2Statement [I.Boundaryless] : Prop :=
  ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → WeaklyTwiceDifferentiable I u

variable (I M) in
/-- Prop. 4.7: sums of weakly twice differentiable functions. -/
def AddStatement [I.Boundaryless] : Prop :=
  ∀ u₁ u₂ : M → ℝ, WeaklyTwiceDifferentiable I u₁ → WeaklyTwiceDifferentiable I u₂ →
    WeaklyTwiceDifferentiable I (fun x => u₁ x + u₂ x)

variable (I M) in
/-- Prop. 4.7: differences of weakly twice differentiable functions. -/
def SubStatement [I.Boundaryless] : Prop :=
  ∀ u₁ u₂ : M → ℝ, WeaklyTwiceDifferentiable I u₁ → WeaklyTwiceDifferentiable I u₂ →
    WeaklyTwiceDifferentiable I (fun x => u₁ x - u₂ x)

variable (I M) in
/-- Prop. 4.7: products of weakly twice differentiable functions. Open. -/
def MulStatement [I.Boundaryless] : Prop :=
  ∀ u₁ u₂ : M → ℝ, WeaklyTwiceDifferentiable I u₁ → WeaklyTwiceDifferentiable I u₂ →
    WeaklyTwiceDifferentiable I (fun x => u₁ x * u₂ x)

variable (I M) in
/-- Prop. 4.7: the absolute value of a weakly twice differentiable function. Open. -/
def AbsStatement [I.Boundaryless] : Prop :=
  ∀ u : M → ℝ, WeaklyTwiceDifferentiable I u → WeaklyTwiceDifferentiable I (fun x => |u x|)

variable (I M) in
/-- Prop. 4.7, last clause: for a `C²` section `X` of a smooth vector bundle with a smooth fiber
metric `gE` (a Euclidean vector bundle), `|X| = √(gE(X, X))` is weakly twice differentiable.
Open. -/
def BundleNormStatement [I.Boundaryless] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousConstSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I] : Prop :=
  ∀ (gE : ContMDiffRiemannianMetric I ∞ F V) (X : (x : M) → V x),
    ContMDiff I (I.prod 𝓘(ℝ, F)) 2 (fun x => TotalSpace.mk' F x (X x)) →
      WeaklyTwiceDifferentiable I (fun x => Real.sqrt (gE.inner x (X x) (X x)))

/-! ### Infrastructure statements (open) -/

variable (I M) in
/-- The Hessian norm of a function that is `C²` on an open set is continuous there. -/
def HessianNormContinuousOnStatement [I.Boundaryless] : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (f : M → ℝ) (U : Set M), IsOpen U →
    ContMDiffOn I 𝓘(ℝ) 2 f U →
      ContinuousOn (fun x => Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))) U

variable (I M) in
/-- `hessTensorAt` is additive at points of an open set on which both functions are `C²`. -/
def HessianAddOnStatement [I.Boundaryless] : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (U : Set M), IsOpen U →
    ContMDiffOn I 𝓘(ℝ) 2 f U → ContMDiffOn I 𝓘(ℝ) 2 h U → ∀ x ∈ U,
      hessTensorAt g (fun y => f y + h y) x = hessTensorAt g f x + hessTensorAt g h x

variable (I M) in
/-- The remark after Definition 4.6: a weakly twice differentiable function satisfies the
definition for every global metric, possibly on smaller neighbourhoods with larger constants. -/
def MetricIndependenceStatement [I.Boundaryless] : Prop :=
  ∀ u : M → ℝ, WeaklyTwiceDifferentiable I u →
    ∀ g : SmoothRiemannianMetric I M, WeaklyTwiceDifferentiableWrt g u

variable (I M) in
/-- The manifold carries a smooth Riemannian metric. -/
def MetricExistsStatement [I.Boundaryless] : Prop :=
  Nonempty (SmoothRiemannianMetric I M)

/-! ### Proofs -/

private theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- A `C¹` function is locally Lipschitz in every chart. -/
theorem chartLocallyLipschitz_of_contMDiff [I.Boundaryless] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    ChartLocallyLipschitz I u := by
  intro α y hy
  obtain ⟨K, t, ht, hK⟩ :=
    (DifferentialGeometry.Tensor.Coordinates.scalarOnE_contDiffAt_of_contMDiffOn (I := I)
      (n := 1) α hu.contMDiffOn isOpen_univ hy (mem_univ _)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- Conditions (1)-(4) for a sum, on a common open set and for a common metric. -/
theorem IsWeakC2Approximation.add [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) {g : SmoothRiemannianMetric I M} {U : Set M}
    (hU : IsOpen U) {u₁ u₂ : M → ℝ} {v₁ v₂ : ℝ → M → ℝ} {C₁ C₂ : ℝ}
    (hA : IsWeakC2Approximation g U u₁ v₁ C₁) (hB : IsWeakC2Approximation g U u₂ v₂ C₂) :
    IsWeakC2Approximation g U (fun x => u₁ x + u₂ x) (fun ε x => v₁ ε x + v₂ ε x)
      (max C₁ 0 + max C₂ 0) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hd₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ) (v₁ ε) x :=
    fun ε hε x hx =>
      ((hA.contMDiffOn ε hε).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hd₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ) (v₂ ε) x :=
    fun ε hε x hx =>
      ((hB.contMDiffOn ε hε).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by norm_num)
  refine ⟨fun ε hε => (hA.contMDiffOn ε hε).add (hB.contMDiffOn ε hε),
    hA.tendstoUniformlyOn.add hB.tendstoUniformlyOn, ?_, ?_, ?_⟩
  · filter_upwards [hA.ae_tendsto_gradient, hB.ae_tendsto_gradient, ae_restrict_mem hUm]
      with x ha hb hx
    refine ⟨ha.1.add hb.1, ?_⟩
    rw [DifferentialGeometry.Geometry.Operator.gradientFun_add g ha.1 hb.1]
    refine (ha.2.add hb.2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (DifferentialGeometry.Geometry.Operator.gradientFun_add g (hd₁ ε hε x hx)
      (hd₂ ε hε x hx)).symm
  · intro ε hε x hx w
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => |L w|)
      (mfderiv_add (hd₁ ε hε x hx) (hd₂ ε hε x hx))
    calc |(show ℝ from mfderiv I 𝓘(ℝ) (fun y => v₁ ε y + v₂ ε y) x w)|
        = |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ ε) x w) +
            (show ℝ from mfderiv I 𝓘(ℝ) (v₂ ε) x w)| := h
      _ ≤ |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ ε) x w)| +
            |(show ℝ from mfderiv I 𝓘(ℝ) (v₂ ε) x w)| := abs_add_le _ _
      _ ≤ max C₁ 0 * Real.sqrt (g.inner x w w) + max C₂ 0 * Real.sqrt (g.inner x w w) :=
          add_le_add
            ((hA.gradient_le ε hε x hx w).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
            ((hB.gradient_le ε hε x hx w).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      _ = (max C₁ 0 + max C₂ 0) * Real.sqrt (g.inner x w w) := by ring
  · intro ε hε
    have hA' : AEMeasurable
        (fun x => ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x))))
        ((riemannianVolumeMeasure I M g).restrict U) :=
      ((hK1 g (v₁ ε) U hU (hA.contMDiffOn ε hε)).aemeasurable hUm).ennreal_ofReal
    calc ∫⁻ x in U, ENNReal.ofReal (Real.sqrt
          (normSq0S g x 2 (hessTensorAt g (fun y => v₁ ε y + v₂ ε y) x)))
          ∂riemannianVolumeMeasure I M g
        ≤ ∫⁻ x in U, (ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x))) +
            ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₂ ε) x))))
            ∂riemannianVolumeMeasure I M g := by
          refine setLIntegral_mono' hUm fun x hx => ?_
          rw [hK3 g (v₁ ε) (v₂ ε) U hU (hA.contMDiffOn ε hε) (hB.contMDiffOn ε hε) x hx,
            ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sqrt_normSq0S_add_le g x 2 _ _)
      _ = (∫⁻ x in U, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x)))
            ∂riemannianVolumeMeasure I M g) +
          ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₂ ε) x)))
            ∂riemannianVolumeMeasure I M g := lintegral_add_left' hA' _
      _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ :=
          add_le_add (hA.hessian_lintegral_le ε hε) (hB.hessian_lintegral_le ε hε)
      _ ≤ ENNReal.ofReal (max C₁ 0) + ENNReal.ofReal (max C₂ 0) :=
          add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (max C₁ 0 + max C₂ 0) :=
          (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm

/-- Conditions (1)-(4) for a difference, on a common open set and for a common metric. -/
theorem IsWeakC2Approximation.sub [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) {g : SmoothRiemannianMetric I M} {U : Set M}
    (hU : IsOpen U) {u₁ u₂ : M → ℝ} {v₁ v₂ : ℝ → M → ℝ} {C₁ C₂ : ℝ}
    (hA : IsWeakC2Approximation g U u₁ v₁ C₁) (hB : IsWeakC2Approximation g U u₂ v₂ C₂) :
    IsWeakC2Approximation g U (fun x => u₁ x - u₂ x) (fun ε x => v₁ ε x - v₂ ε x)
      (max C₁ 0 + max C₂ 0) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hd₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ) (v₁ ε) x :=
    fun ε hε x hx =>
      ((hA.contMDiffOn ε hε).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hd₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ) (v₂ ε) x :=
    fun ε hε x hx =>
      ((hB.contMDiffOn ε hε).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by norm_num)
  refine ⟨fun ε hε => (hA.contMDiffOn ε hε).sub (hB.contMDiffOn ε hε),
    hA.tendstoUniformlyOn.sub hB.tendstoUniformlyOn, ?_, ?_, ?_⟩
  · filter_upwards [hA.ae_tendsto_gradient, hB.ae_tendsto_gradient, ae_restrict_mem hUm]
      with x ha hb hx
    refine ⟨ha.1.sub hb.1, ?_⟩
    rw [DifferentialGeometry.Geometry.Operator.gradientFun_sub g ha.1 hb.1]
    refine (ha.2.sub hb.2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (DifferentialGeometry.Geometry.Operator.gradientFun_sub g (hd₁ ε hε x hx)
      (hd₂ ε hε x hx)).symm
  · intro ε hε x hx w
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => |L w|)
      (mfderiv_sub (hd₁ ε hε x hx) (hd₂ ε hε x hx))
    calc |(show ℝ from mfderiv I 𝓘(ℝ) (fun y => v₁ ε y - v₂ ε y) x w)|
        = |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ ε) x w) -
            (show ℝ from mfderiv I 𝓘(ℝ) (v₂ ε) x w)| := h
      _ ≤ |(show ℝ from mfderiv I 𝓘(ℝ) (v₁ ε) x w)| +
            |(show ℝ from mfderiv I 𝓘(ℝ) (v₂ ε) x w)| := abs_sub_le_abs_add_abs _ _
      _ ≤ max C₁ 0 * Real.sqrt (g.inner x w w) + max C₂ 0 * Real.sqrt (g.inner x w w) :=
          add_le_add
            ((hA.gradient_le ε hε x hx w).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
            ((hB.gradient_le ε hε x hx w).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      _ = (max C₁ 0 + max C₂ 0) * Real.sqrt (g.inner x w w) := by ring
  · intro ε hε
    have hA' : AEMeasurable
        (fun x => ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x))))
        ((riemannianVolumeMeasure I M g).restrict U) :=
      ((hK1 g (v₁ ε) U hU (hA.contMDiffOn ε hε)).aemeasurable hUm).ennreal_ofReal
    have hsub : ∀ x ∈ U, hessTensorAt g (fun y => v₁ ε y - v₂ ε y) x =
        hessTensorAt g (v₁ ε) x - hessTensorAt g (v₂ ε) x := fun x hx => by
      calc hessTensorAt g (fun y => v₁ ε y - v₂ ε y) x
          = hessTensorAt g (fun y => v₁ ε y + -v₂ ε y) x := by simp only [sub_eq_add_neg]
        _ = hessTensorAt g (v₁ ε) x + hessTensorAt g (fun y => -v₂ ε y) x :=
            hK3 g (v₁ ε) (fun y => -v₂ ε y) U hU (hA.contMDiffOn ε hε)
              (hB.contMDiffOn ε hε).neg x hx
        _ = hessTensorAt g (v₁ ε) x + -hessTensorAt g (v₂ ε) x := by
            rw [hessTensorAt_neg g (v₂ ε) x]
        _ = hessTensorAt g (v₁ ε) x - hessTensorAt g (v₂ ε) x := (sub_eq_add_neg _ _).symm
    calc ∫⁻ x in U, ENNReal.ofReal (Real.sqrt
          (normSq0S g x 2 (hessTensorAt g (fun y => v₁ ε y - v₂ ε y) x)))
          ∂riemannianVolumeMeasure I M g
        ≤ ∫⁻ x in U, (ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x))) +
            ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₂ ε) x))))
            ∂riemannianVolumeMeasure I M g := by
          refine setLIntegral_mono' hUm fun x hx => ?_
          rw [hsub x hx, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sqrt_normSq0S_sub_le g x 2 _ _)
      _ = (∫⁻ x in U, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₁ ε) x)))
            ∂riemannianVolumeMeasure I M g) +
          ∫⁻ x in U, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g (v₂ ε) x)))
            ∂riemannianVolumeMeasure I M g := lintegral_add_left' hA' _
      _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ :=
          add_le_add (hA.hessian_lintegral_le ε hε) (hB.hessian_lintegral_le ε hε)
      _ ≤ ENNReal.ofReal (max C₁ 0) + ENNReal.ofReal (max C₂ 0) :=
          add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (max C₁ 0 + max C₂ 0) :=
          (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm

/-- Sums, for one fixed metric. -/
theorem WeaklyTwiceDifferentiableWrt.add [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) {g : SmoothRiemannianMetric I M} {u₁ u₂ : M → ℝ}
    (h₁ : WeaklyTwiceDifferentiableWrt g u₁) (h₂ : WeaklyTwiceDifferentiableWrt g u₂) :
    WeaklyTwiceDifferentiableWrt g (fun x => u₁ x + u₂ x) := by
  refine ⟨h₁.continuous.add h₂.continuous, ?_, fun x => ?_⟩
  · intro α
    exact (h₁.locallyLipschitz α).add (h₂.locallyLipschitz α)
  · obtain ⟨U₁, hU₁, hx₁, v₁, C₁, hA⟩ := h₁.exists_local x
    obtain ⟨U₂, hU₂, hx₂, v₂, C₂, hB⟩ := h₂.exists_local x
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, _, _,
      IsWeakC2Approximation.add hK1 hK3 (hU₁.inter hU₂) (hA.mono inter_subset_left)
        (hB.mono inter_subset_right)⟩

/-- Differences, for one fixed metric. -/
theorem WeaklyTwiceDifferentiableWrt.sub [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) {g : SmoothRiemannianMetric I M} {u₁ u₂ : M → ℝ}
    (h₁ : WeaklyTwiceDifferentiableWrt g u₁) (h₂ : WeaklyTwiceDifferentiableWrt g u₂) :
    WeaklyTwiceDifferentiableWrt g (fun x => u₁ x - u₂ x) := by
  refine ⟨h₁.continuous.sub h₂.continuous, ?_, fun x => ?_⟩
  · intro α
    exact (h₁.locallyLipschitz α).sub (h₂.locallyLipschitz α)
  · obtain ⟨U₁, hU₁, hx₁, v₁, C₁, hA⟩ := h₁.exists_local x
    obtain ⟨U₂, hU₂, hx₂, v₂, C₂, hB⟩ := h₂.exists_local x
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, _, _,
      IsWeakC2Approximation.sub hK1 hK3 (hU₁.inter hU₂) (hA.mono inter_subset_left)
        (hB.mono inter_subset_right)⟩

/-- `C²` functions, for one fixed metric: the constant family `u_ε = u` on the interior of a
compact neighbourhood. -/
theorem weaklyTwiceDifferentiableWrt_of_contMDiff [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    WeaklyTwiceDifferentiableWrt g u := by
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le one_le_two
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  refine ⟨hu.continuous, chartLocallyLipschitz_of_contMDiff hu1, fun x => ?_⟩
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨Cg, hCg⟩ := DifferentialGeometry.Geometry.exists_metric_mfderiv_bound_on_compact g hu1 hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hK1 g u univ isOpen_univ hu.contMDiffOn).mono (subset_univ K))
  have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB x (mem_of_mem_nhds hKx))
  have hKfin : riemannianVolumeMeasure I M g K ≠ ⊤ :=
    (hK.measure_lt_top (μ := riemannianVolumeMeasure I M g)).ne
  refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKx, fun _ => u,
    max (Cg : ℝ) (B * (riemannianVolumeMeasure I M g K).toReal),
    ⟨fun _ _ => hu.contMDiffOn, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    exact Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hs
  · exact ae_of_all _ fun y => ⟨hu.mdifferentiableAt (by norm_num),
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => gradientFun g u y) _ _)⟩
  · intro _ _ y hy w
    have h : |(show ℝ from mfderiv I 𝓘(ℝ) u y w)| ≤ (Cg : ℝ) * Real.sqrt (g.inner y w w) :=
      (Real.norm_eq_abs _).symm.le.trans (hCg y (interior_subset hy) w)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro _ _
    change ∫⁻ y in interior K, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g u y)))
      ∂riemannianVolumeMeasure I M g ≤ _
    calc ∫⁻ y in interior K, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g u y)))
          ∂riemannianVolumeMeasure I M g
        ≤ ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g u y)))
          ∂riemannianVolumeMeasure I M g := lintegral_mono_set interior_subset
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal B ∂riemannianVolumeMeasure I M g := by
          refine setLIntegral_mono' hK.measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hB y hy))
      _ = ENNReal.ofReal B * riemannianVolumeMeasure I M g K := setLIntegral_const _ _
      _ = ENNReal.ofReal (B * (riemannianVolumeMeasure I M g K).toReal) := by
          rw [ENNReal.ofReal_mul hBnn, ENNReal.ofReal_toReal hKfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Prop. 4.7, `C²` clause**, over Hessian continuity and the existence of a metric. -/
theorem c2Statement_of [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hmetric : MetricExistsStatement I M) : C2Statement I M := by
  intro u hu
  obtain ⟨g⟩ := hmetric
  exact (weaklyTwiceDifferentiableWrt_of_contMDiff hK1 g hu).weaklyTwiceDifferentiable

/-- **Prop. 4.7, sum clause**, over Hessian continuity, local Hessian additivity and metric
independence. -/
theorem addStatement_of [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) (hK5 : MetricIndependenceStatement I M) :
    AddStatement I M := by
  intro u₁ u₂ h₁ h₂
  refine ⟨h₁.continuous.add h₂.continuous, ?_, fun x => ?_⟩
  · intro α
    exact (h₁.locallyLipschitz α).add (h₂.locallyLipschitz α)
  · obtain ⟨U₁, hU₁, hx₁, g, v₁, C₁, hA⟩ := h₁.exists_local x
    obtain ⟨U₂, hU₂, hx₂, v₂, C₂, hB⟩ := (hK5 u₂ h₂ g).exists_local x
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, g, _, _,
      IsWeakC2Approximation.add hK1 hK3 (hU₁.inter hU₂) (hA.mono inter_subset_left)
        (hB.mono inter_subset_right)⟩

/-- **Prop. 4.7, difference clause**, over the same three statements. -/
theorem subStatement_of [I.Boundaryless]
    (hK1 : HessianNormContinuousOnStatement I M)
    (hK3 : HessianAddOnStatement I M) (hK5 : MetricIndependenceStatement I M) :
    SubStatement I M := by
  intro u₁ u₂ h₁ h₂
  refine ⟨h₁.continuous.sub h₂.continuous, ?_, fun x => ?_⟩
  · intro α
    exact (h₁.locallyLipschitz α).sub (h₂.locallyLipschitz α)
  · obtain ⟨U₁, hU₁, hx₁, g, v₁, C₁, hA⟩ := h₁.exists_local x
    obtain ⟨U₂, hU₂, hx₂, v₂, C₂, hB⟩ := (hK5 u₂ h₂ g).exists_local x
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, g, _, _,
      IsWeakC2Approximation.sub hK1 hK3 (hU₁.inter hU₂) (hA.mono inter_subset_left)
        (hB.mono inter_subset_right)⟩

end RicciFlow.Bamler.Weak
