module

public import GenericTypeI.Defs.PendingBamEntropy
public import GenericTypeI.Entropy.BamCor38
public import GenericTypeI.Entropy.HeatConjPairing
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bamler's Corollary 3.7: variance monotonicity

This file formalizes R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 506, label `Cor_conj_HK_monotone`), Corollary 3.7:
for two nonnegative unit-mass solutions `v₁, v₂` of the conjugate heat equation, the function
`t ↦ Var_t(v₁ dg_t, v₂ dg_t) + H_n t` is nondecreasing.

The analytic core of Bamler's proof is Theorem 3.5 (`Thm_HE_dist`): the squared Riemannian
distance is a subsolution of the heat equation on `M × M` with right-hand side `-H_n`, in the
barrier/viscosity sense.  The **primary reduction** of this file is
`bamEntropy_cor3_7_of_barrier`, from two explicit analytic inputs:
`BamlerDistanceSqHeatBound` (the integrated Theorem 3.5 barrier/maximum principle) and
`BamEntropyProductPairing` (the product-flow forward/conjugate pairing).  Both are stated,
not proved.  A secondary route, `bamEntropy_cor3_7_of_varianceEvolution`, isolates the
differentiated variance inequality `BamEntropyVarianceEvolution`; it is not the packet
deliverable.

Consequently this file does **not** discharge
`GenericTypeI.Pending.bamEntropy_cor3_7`.  The dimension-zero case is unconditional.  The
genuine missing external input is Theorem 3.5; DGprod has variation/index-form machinery
but no packaged distance-squared heat inequality.

## References

* Bamler, arXiv:2008.07093v3, Theorem 3.5 and Corollary 3.7.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open Filter MeasureTheory Set
open scoped ENNReal Topology Manifold ContDiff

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

section GenericVariance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- If all distances in `X` are bounded by `C`, then Bamler's variance is at most `C²`. -/
theorem variance_le_of_dist_le [Nonempty X] (μ ν : ProbabilityMeasure X) {C : ℝ}
    (hC : ∀ x y : X, dist x y ≤ C) :
    variance μ ν ≤ ENNReal.ofReal (C ^ 2) := by
  have hC0 : 0 ≤ C := le_trans dist_nonneg (hC (Classical.arbitrary X) (Classical.arbitrary X))
  calc variance μ ν
      = ∫⁻ x, ∫⁻ y, distSqKernel x y ∂(ν : Measure X) ∂(μ : Measure X) := rfl
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C ^ 2) ∂(ν : Measure X) ∂(μ : Measure X) := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hC x y) 2)
    _ = ENNReal.ofReal (C ^ 2) := by simp

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- On a nonempty compact (pseudo)metric space all distances are bounded by a constant. -/
theorem exists_dist_le_of_compact [CompactSpace X] [Nonempty X] :
    ∃ C : ℝ, ∀ x y : X, dist x y ≤ C :=
  ⟨(Metric.diam (Set.univ : Set X) : ℝ), fun x y =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)⟩

end GenericVariance

/-- **Monotonicity from a lower derivative bound.**  If `f` is continuous on `[a,b]` and at every
interior point has a derivative `c ≥ -H`, then `f a ≤ f b + H (b - a)`.  This is the elementary
step turning Bamler's variance-evolution inequality into Corollary 3.7. -/
theorem le_add_of_deriv_ge_on_Icc {f : ℝ → ℝ} {a b H : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ c : ℝ, HasDerivAt f c t ∧ -H ≤ c) :
    f a ≤ f b + H * (b - a) := by
  have hmono : MonotoneOn (fun t : ℝ => f t + H * t) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (D := Set.Icc a b)
      (f := fun t : ℝ => f t + H * t) (f' := fun t : ℝ => deriv (fun s : ℝ => f s + H * s) t)
      (convex_Icc a b) (hcont.add (continuous_const.mul continuous_id).continuousOn) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨c, hc, -⟩ := hderiv t ht
      have hder : HasDerivAt (fun s : ℝ => f s + H * s) (c + H) t :=
        hc.add (hasDerivAt_const_mul (x := t) H)
      simpa only [hder.deriv] using hder.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨c, hc, hge⟩ := hderiv t ht
      have hder : HasDerivAt (fun s : ℝ => f s + H * s) (c + H) t :=
        hc.add (hasDerivAt_const_mul (x := t) H)
      rw [hder.deriv]
      linarith
  have h := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  change f a + H * a ≤ f b + H * b at h
  linarith


section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

local instance instMeasurableSpaceBamCor37 : MeasurableSpace M := borel M
local instance instBorelSpaceBamCor37 : BorelSpace M := ⟨rfl⟩

/-- The variance of two conjugate heat densities at a fixed time `t ∈ J`, with the Riemannian
distance of the time-`t` metric. -/
abbrev conjHeatDensityVarianceAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂) (t : ℝ) (ht : t ∈ J) : ℝ≥0∞ :=
  letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  variance
    (volumeDensityProbabilityMeasure (I := I) S t (v₁ t) (h₁.isProbability t ht))
    (volumeDensityProbabilityMeasure (I := I) S t (v₂ t) (h₂.isProbability t ht))

/-- **The differentiated variance inequality** — the analytic input of Bamler's Corollary 3.7
(arXiv:2008.07093v3, Theorem 3.5 paired with the two conjugate heat equations).

For every pair of conjugate heat densities `v₁, v₂` on a time set `J`, the real-valued function
`t ↦ Var_t(v₁ dg_t, v₂ dg_t)` has a continuous representative on `J` whose derivative at every
interior time is at least `-H_n`.  This is precisely the pointwise inequality obtained by
integrating `(∂_t - Δ_x - Δ_y) d_t² ≥ -H_n` against `v₁(x,t) v₂(y,t) dg_t(x) dg_t(y)` and using
the conjugate heat equations for `v₁, v₂` (Bamler's pairing computation in the proof of
Corollary 3.7); the deep geometric estimate is Theorem 3.5.

This predicate is an explicit hypothesis, not an assumed constant.  The file proves that it implies
Corollary 3.7. -/
def BamEntropyVarianceEvolution : Prop :=
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (_hn : 0 < Module.finrank ℝ E),
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (J : Set ℝ), J ⊆ D.carrier →
  ∀ (v₁ v₂ : ℝ → M → ℝ),
    ∀ (h₁ : IsConjHeatDensityOn (I := I) S J v₁),
    ∀ (h₂ : IsConjHeatDensityOn (I := I) S J v₂),
    ∃ f : ℝ → ℝ,
      (∀ (t : ℝ) (ht : t ∈ J),
        f t = (conjHeatDensityVarianceAt (I := I) S h₁ h₂ t ht).toReal) ∧
      ContinuousOn f J ∧
      (∀ (t : ℝ), t ∈ J → t ∈ interior J →
        ∃ c : ℝ, HasDerivAt f c t ∧
          -bamlerHn (Module.finrank ℝ E) ≤ c)

omit [BoundarylessManifold I M] in
/-- The variance at a fixed time is finite on a compact manifold. -/
theorem variance_volumeDensity_ne_top
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t : ℝ} (ht : t ∈ J) :
    conjHeatDensityVarianceAt (I := I) S h₁ h₂ t ht ≠ ⊤ := by
  unfold conjHeatDensityVarianceAt
  let ms : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  change @variance M ms.toPseudoMetricSpace instMeasurableSpaceBamCor37
    (volumeDensityProbabilityMeasure (I := I) S t (v₁ t) (h₁.isProbability t ht))
    (volumeDensityProbabilityMeasure (I := I) S t (v₂ t) (h₂.isProbability t ht)) ≠ ⊤
  obtain ⟨C, hC⟩ := @exists_dist_le_of_compact M ms.toPseudoMetricSpace inferInstance inferInstance
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (@variance_le_of_dist_le M ms.toPseudoMetricSpace instMeasurableSpaceBamCor37
      inferInstance _ _ C hC)

/-- **Corollary 3.7 in dimension zero.**  If the model space is a point, all Riemannian
distances vanish and both sides of the variance inequality are zero; this holds for every
Ricci flow and every pair of conjugate heat densities. -/
theorem bamEntropy_cor3_7_zero_finrank
    (h0 : Module.finrank ℝ E = 0) :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
  change conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ ≤
    conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ +
      ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp h0
  have hz₁ : conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ = 0 :=
    variance_eq_zero_of_subsingleton (E := E) (I := I) (S.base.metric t₁) _ _
  have hz₂ : conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ = 0 :=
    variance_eq_zero_of_subsingleton (E := E) (I := I) (S.base.metric t₂) _ _
  rw [hz₁, hz₂]
  exact zero_le

/-- **Bamler's Corollary 3.7 from the differentiated variance inequality.**  The elementary
monotonicity step: a continuous real function with derivative at least `-H_n` on an interval
satisfies `f t₁ ≤ f t₂ + H_n (t₂ - t₁)`, and `f` represents the variance. -/
theorem bamEntropy_cor3_7_of_varianceEvolution
    (h : BamEntropyVarianceEvolution (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
  change conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ ≤
    conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ +
      ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))
  rcases lt_or_eq_of_le hle with hlt | rfl
  · by_cases hfin : Module.finrank ℝ E = 0
    · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hfin
      have hz : conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ = 0 :=
        variance_eq_zero_of_subsingleton (E := E) (I := I) (S.base.metric t₁) _ _
      rw [hz]
      exact zero_le
    · have hfin' : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hfin
      have hHn : 0 ≤ bamlerHn (Module.finrank ℝ E) :=
        (bamlerHn_pos (Nat.one_le_iff_ne_zero.mpr hfin)).le
      obtain ⟨f, hf_eq, hf_cont, hf_deriv⟩ :=
        h hfin' D hD S hS J hJ v₁ v₂ h₁ h₂
      have hsub : Set.Icc t₁ t₂ ⊆ J := by
        intro t ht
        exact h₁.ordConnected.out ht₁ ht₂ ht
      have hcont : ContinuousOn f (Set.Icc t₁ t₂) := hf_cont.mono hsub
      have hderiv : ∀ t ∈ Set.Ioo t₁ t₂,
          ∃ c : ℝ, HasDerivAt f c t ∧ -bamlerHn (Module.finrank ℝ E) ≤ c := by
        intro t ht
        have htJ : t ∈ J := hsub ⟨ht.1.le, ht.2.le⟩
        have hinter : t ∈ interior J := by
          refine interior_maximal ?_ isOpen_Ioo ht
          intro u hu
          exact hsub ⟨hu.1.le, hu.2.le⟩
        exact hf_deriv t htJ hinter
      have hmain := le_add_of_deriv_ge_on_Icc hle hcont hderiv
      rw [hf_eq t₁ ht₁, hf_eq t₂ ht₂] at hmain
      have hHdt : 0 ≤ bamlerHn (Module.finrank ℝ E) * (t₂ - t₁) :=
        mul_nonneg hHn (sub_nonneg.mpr hle)
      have hfin1 : conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ ≠ ⊤ :=
        variance_volumeDensity_ne_top (I := I) S h₁ h₂ ht₁
      have hfin2 : conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ ≠ ⊤ :=
        variance_volumeDensity_ne_top (I := I) S h₁ h₂ ht₂
      calc conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁
          = ENNReal.ofReal
              (conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁).toReal :=
            (ENNReal.ofReal_toReal hfin1).symm
        _ ≤ ENNReal.ofReal
              ((conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂).toReal +
                bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) :=
            ENNReal.ofReal_le_ofReal hmain
        _ = ENNReal.ofReal
              (conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂).toReal +
              ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) :=
            ENNReal.ofReal_add ENNReal.toReal_nonneg hHdt
        _ = conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ +
              ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) := by
            rw [ENNReal.ofReal_toReal hfin2]
  · simp only [sub_self, mul_zero, ENNReal.ofReal_zero, add_zero]
    exact le_rfl

/-- **Bamler's Corollary 3.8 from the differentiated variance inequality.**  Composing the
conditional Corollary 3.7 above with `bamEntropy_cor3_8_of_cor3_7` from
`GenericTypeI/Entropy/BamCor38.lean`. -/
theorem bamEntropy_cor3_8_of_varianceEvolution
    (h : BamEntropyVarianceEvolution (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyCor3_8Statement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_cor3_8_of_cor3_7 (bamEntropy_cor3_7_of_varianceEvolution h)

end FixedManifold


open Filter MeasureTheory Set
open scoped ENNReal Topology Manifold ContDiff

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure


section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

local instance instMeasurableSpaceBamCor37Barrier : MeasurableSpace M := borel M
local instance instBorelSpaceBamCor37Barrier : BorelSpace M := ⟨rfl⟩

/-- **Integrated form of Bamler's Theorem 3.5 barrier inequality.**  For every compact
time interval `[t₁,t₂]` there is a smooth product-heat solution `u` with initial value
`d_{t₁}²` and the upper bound `u(t) ≤ d_t² + H_n (t - t₁)`.

This is the maximum-principle consequence of the barrier inequality
`(∂_t - Δ_x - Δ_y) d_t² ≥ -H_n` and of smooth forward-heat existence on `M × M`. -/
def BamlerDistanceSqHeatBound : Prop :=
  ∀ (_hn : 0 < Module.finrank ℝ E),
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (t₁ t₂ : ℝ), t₁ ∈ D.carrier → t₂ ∈ D.carrier → t₁ < t₂ →
    ∃ u : ℝ → M → M → ℝ,
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × M => u q.1.1 q.1.2 q.2)
        ((Set.Ioo t₁ t₂ ×ˢ (Set.univ : Set M)) ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun q : (ℝ × M) × M => u q.1.1 q.1.2 q.2)
        ((Set.Icc t₁ t₂ ×ˢ (Set.univ : Set M)) ×ˢ (Set.univ : Set M)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, ∀ x y : M, 0 ≤ u t x y) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ x y : M,
        HasDerivAt (fun s : ℝ => u s x y)
          (laplacianAt (I := I) (flowG (I := I) S) t (fun x' => u t x' y) x +
            laplacianAt (I := I) (flowG (I := I) S) t (fun y' => u t x y') y) t) ∧
      (∀ x y : M,
        u t₁ x y =
          ((riemannianEDistOf (I := I) (S.base.metric t₁) x y).toReal) ^ 2) ∧
      (∀ t ∈ Set.Icc t₁ t₂, ∀ x y : M,
        u t x y ≤
          ((riemannianEDistOf (I := I) (S.base.metric t) x y).toReal) ^ 2 +
            bamlerHn (Module.finrank ℝ E) * (t - t₁))

/-- **Forward/conjugate product pairing.**  If `u` solves the product heat equation on
`[t₁,t₂]` and `v₁, v₂` are conjugate heat densities on `J ⊇ [t₁,t₂]`, then the integral
of `u v₁ v₂` against the product of the time-`t` Riemannian volume measures is constant
in `t`. -/
def BamEntropyProductPairing : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (J : Set ℝ), J ⊆ D.carrier →
  ∀ (v₁ v₂ : ℝ → M → ℝ),
    ∀ (_h₁ : IsConjHeatDensityOn (I := I) S J v₁),
    ∀ (_h₂ : IsConjHeatDensityOn (I := I) S J v₂),
  ∀ (t₁ t₂ : ℝ), t₁ ∈ J → t₂ ∈ J → t₁ < t₂ →
  ∀ (u : ℝ → M → M → ℝ),
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × M => u q.1.1 q.1.2 q.2)
      (((Set.Ioo t₁ t₂ ×ˢ (Set.univ : Set M)) ×ˢ (Set.univ : Set M))) →
    ContinuousOn (fun q : (ℝ × M) × M => u q.1.1 q.1.2 q.2)
      (((Set.Icc t₁ t₂ ×ˢ (Set.univ : Set M)) ×ˢ (Set.univ : Set M))) →
    (∀ t ∈ Set.Icc t₁ t₂, ∀ x y : M, 0 ≤ u t x y) →
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ x y : M,
      HasDerivAt (fun s : ℝ => u s x y)
        (laplacianAt (I := I) (flowG (I := I) S) t (fun x' => u t x' y) x +
          laplacianAt (I := I) (flowG (I := I) S) t (fun y' => u t x y') y) t) →
    ∫⁻ p : M × M, ENNReal.ofReal (u t₂ p.1 p.2 * v₁ t₂ p.1 * v₂ t₂ p.2)
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂))) =
      ∫⁻ p : M × M, ENNReal.ofReal (u t₁ p.1 p.2 * v₁ t₁ p.1 * v₂ t₁ p.2)
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₁)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₁)))

omit [BoundarylessManifold I M] in
/-- Bamler's variance of two conjugate heat densities as a double integral against the
product of the time-`t` Riemannian volume measures. -/
theorem conjHeatDensityVarianceAt_eq_prod
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t : ℝ} (ht : t ∈ J) :
    conjHeatDensityVarianceAt (I := I) S h₁ h₂ t ht =
      ∫⁻ p : M × M, ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal) ^ 2 *
          v₁ t p.1 * v₂ t p.2)
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) := by
  unfold conjHeatDensityVarianceAt variance
  simp only [volumeDensityProbabilityMeasure, volumeDensityMeasure,
    ProbabilityMeasure.coe_mk]
  have hf₁ : Measurable (fun y : M => ENNReal.ofReal (v₁ t y)) :=
    ENNReal.measurable_ofReal.comp (h₁.contMDiff t ht).continuous.measurable
  have hf₂ : Measurable (fun z : M => ENNReal.ofReal (v₂ t z)) :=
    ENNReal.measurable_ofReal.comp (h₂.contMDiff t ht).continuous.measurable
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M)
      (S.base.metric t)
  have hcont : Continuous (fun p : M × M =>
      (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2) :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t)).pow 2
  have hd : Measurable (fun p : M × M =>
      ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  change (∫⁻ y, ∫⁻ z,
        ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) y z).toReal ^ 2)
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
          (fun z : M => ENNReal.ofReal (v₂ t z)))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
          (fun y : M => ENNReal.ofReal (v₁ t y)))) = _
  calc ∫⁻ y, ∫⁻ z,
        ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) y z).toReal ^ 2)
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
          (fun z : M => ENNReal.ofReal (v₂ t z)))
        ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
          (fun y : M => ENNReal.ofReal (v₁ t y)))
      = ∫⁻ p : M × M, ENNReal.ofReal
          ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2)
          ∂(((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
              (fun y : M => ENNReal.ofReal (v₁ t y))).prod
            ((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
              (fun z : M => ENNReal.ofReal (v₂ t z)))) := by
        rw [MeasureTheory.lintegral_prod _ hd.aemeasurable]
    _ = ∫⁻ p : M × M, ENNReal.ofReal
          ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2)
          ∂(((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
              (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))).withDensity
            (fun p : M × M =>
              ENNReal.ofReal (v₁ t p.1) * ENNReal.ofReal (v₂ t p.2))) := by
        rw [MeasureTheory.prod_withDensity hf₁ hf₂]
    _ = ∫⁻ p : M × M,
          (ENNReal.ofReal (v₁ t p.1) * ENNReal.ofReal (v₂ t p.2)) *
            ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2)
          ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) := by
        rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul
          (μ := (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)))
          (f := fun p : M × M =>
            ENNReal.ofReal (v₁ t p.1) * ENNReal.ofReal (v₂ t p.2))
          (g := fun p : M × M =>
            ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2))
          ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd))]
        all_goals first | exact hd | simp only [Pi.mul_apply]
    _ = ∫⁻ p : M × M, ENNReal.ofReal
          (((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal) ^ 2 *
            v₁ t p.1 * v₂ t p.2)
          ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) := by
        refine lintegral_congr fun p => ?_
        rw [← ENNReal.ofReal_mul (h₁.nonneg t ht p.1)]
        rw [← ENNReal.ofReal_mul (mul_nonneg (h₁.nonneg t ht p.1) (h₂.nonneg t ht p.2))]
        congr 1
        ring

omit [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M] in
/-- The total mass of a conjugate heat density is one. -/
theorem conjHeatDensityMass_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v : ℝ → M → ℝ} (h : IsConjHeatDensityOn (I := I) S J v)
    {t : ℝ} (ht : t ∈ J) :
    ∫⁻ x, ENNReal.ofReal (v t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) = 1 := by
  have hm := (h.isProbability t ht).measure_univ
  rwa [volumeDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hm

omit [ConnectedSpace M] [BoundarylessManifold I M] in
/-- The product density `v₁(t,x)v₂(t,y)` has total mass one against `dg_t ⊗ dg_t`. -/
theorem conjHeatDensityPairMass_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t : ℝ} (ht : t ∈ J) :
    ∫⁻ p : M × M, ENNReal.ofReal (v₁ t p.1 * v₂ t p.2)
      ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).prod
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))) = 1 := by
  have hm₁ := conjHeatDensityMass_one (I := I) S h₁ ht
  have hm₂ := conjHeatDensityMass_one (I := I) S h₂ ht
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M)
      (S.base.metric t)
  have h1meas : Measurable (fun x : M => ENNReal.ofReal (v₁ t x)) :=
    ENNReal.measurable_ofReal.comp (h₁.contMDiff t ht).continuous.measurable
  have h2meas : Measurable (fun y : M => ENNReal.ofReal (v₂ t y)) :=
    ENNReal.measurable_ofReal.comp (h₂.contMDiff t ht).continuous.measurable
  have hmeas : Measurable (fun p : M × M => ENNReal.ofReal (v₁ t p.1 * v₂ t p.2)) :=
    ENNReal.measurable_ofReal.comp
      (((h₁.contMDiff t ht).continuous.measurable.comp measurable_fst).mul
        ((h₂.contMDiff t ht).continuous.measurable.comp measurable_snd))
  rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable]
  simp_rw [ENNReal.ofReal_mul (h₁.nonneg t ht _)]
  rw [show (∫⁻ x : M, ∫⁻ y : M,
        ENNReal.ofReal (v₁ t x) * ENNReal.ofReal (v₂ t y)
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) =
      ∫⁻ x : M, ENNReal.ofReal (v₁ t x) *
        (∫⁻ y : M, ENNReal.ofReal (v₂ t y)
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) from by
    refine lintegral_congr fun x => ?_
    rw [MeasureTheory.lintegral_const_mul]
    exact h2meas]
  rw [MeasureTheory.lintegral_mul_const]
  · rw [hm₁, hm₂, mul_one]
  · exact h1meas

/-- **Bamler's Corollary 3.7 from the integrated barrier bound and the product pairing.**
The only geometric input is `BamlerDistanceSqHeatBound`; the product pairing is the
analytic `BamEntropyProductPairing`. -/
theorem bamEntropy_cor3_7_of_barrier
    (hB : BamlerDistanceSqHeatBound (E := E) (H := H) (I := I) (M := M))
    (hP : BamEntropyProductPairing (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · by_cases hfin : Module.finrank ℝ E = 0
    · exact bamEntropy_cor3_7_zero_finrank (E := E) (H := H) (I := I) (M := M) hfin
        D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
    · have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hfin
      have hHn : 0 ≤ bamlerHn (Module.finrank ℝ E) :=
        (bamlerHn_pos (Nat.one_le_iff_ne_zero.mpr hfin)).le
      have hHdt : 0 ≤ bamlerHn (Module.finrank ℝ E) * (t₂ - t₁) :=
        mul_nonneg hHn (sub_nonneg.mpr hlt.le)
      have hscH : SecondCountableTopology H := I.secondCountableTopology
      have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
      have h1meas : Measurable (fun x : M => ENNReal.ofReal (v₁ t₂ x)) :=
        ENNReal.measurable_ofReal.comp (h₁.contMDiff t₂ ht₂).continuous.measurable
      have h2meas : Measurable (fun y : M => ENNReal.ofReal (v₂ t₂ y)) :=
        ENNReal.measurable_ofReal.comp (h₂.contMDiff t₂ ht₂).continuous.measurable
      have h1m : Measurable (fun p : M × M => v₁ t₂ p.1) :=
        (h₁.contMDiff t₂ ht₂).continuous.measurable.comp measurable_fst
      have h2m : Measurable (fun p : M × M => v₂ t₂ p.2) :=
        (h₂.contMDiff t₂ ht₂).continuous.measurable.comp measurable_snd
      have h12meas : Measurable (fun p : M × M =>
          ENNReal.ofReal (v₁ t₂ p.1 * v₂ t₂ p.2)) :=
        ENNReal.measurable_ofReal.comp (h1m.mul h2m)
      change conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₁ ht₁ ≤
        conjHeatDensityVarianceAt (I := I) S h₁ h₂ t₂ ht₂ +
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))
      obtain ⟨u, _hu_smooth, _hu_cont, _hu_nonneg, hu_eq, hu_init, hu_bound⟩ :=
        hB hpos D hD S hS t₁ t₂ (hJ ht₁) (hJ ht₂) hlt
      have hpair := hP D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ t₂ ht₁ ht₂ hlt u
        _hu_smooth _hu_cont _hu_nonneg hu_eq
      rw [conjHeatDensityVarianceAt_eq_prod (I := I) S h₁ h₂ ht₁,
        conjHeatDensityVarianceAt_eq_prod (I := I) S h₁ h₂ ht₂]
      let dg₁ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₁)
      let dg₂ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)
      let V₁ : ℝ≥0∞ := ∫⁻ p : M × M, ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric t₁) p.1 p.2).toReal) ^ 2 *
          v₁ t₁ p.1 * v₂ t₁ p.2) ∂(dg₁.prod dg₁)
      let V₂ : ℝ≥0∞ := ∫⁻ p : M × M, ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 *
          v₁ t₂ p.1 * v₂ t₂ p.2) ∂(dg₂.prod dg₂)
      let I₁ : ℝ≥0∞ := ∫⁻ p : M × M, ENNReal.ofReal
        (u t₁ p.1 p.2 * v₁ t₁ p.1 * v₂ t₁ p.2) ∂(dg₁.prod dg₁)
      let I₂ : ℝ≥0∞ := ∫⁻ p : M × M, ENNReal.ofReal
        (u t₂ p.1 p.2 * v₁ t₂ p.1 * v₂ t₂ p.2) ∂(dg₂.prod dg₂)
      have hI₁ : I₁ = V₁ := by
        refine lintegral_congr fun p => ?_
        rw [hu_init p.1 p.2]
      have hI₂_le : I₂ ≤ V₂ + ENNReal.ofReal
          (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) := by
        have hpoint : ∀ p : M × M,
            ENNReal.ofReal (u t₂ p.1 p.2 * v₁ t₂ p.1 * v₂ t₂ p.2) ≤
              ENNReal.ofReal
                ((((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 +
                  bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                    v₁ t₂ p.1 * v₂ t₂ p.2) := by
          intro p
          apply ENNReal.ofReal_le_ofReal
          have hb := hu_bound t₂ ⟨hlt.le, le_rfl⟩ p.1 p.2
          have hv : 0 ≤ v₁ t₂ p.1 * v₂ t₂ p.2 :=
            mul_nonneg (h₁.nonneg t₂ ht₂ p.1) (h₂.nonneg t₂ ht₂ p.2)
          have hm := mul_le_mul_of_nonneg_right hb hv
          nlinarith
        calc I₂
            ≤ ∫⁻ p : M × M, ENNReal.ofReal
                ((((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 +
                  bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                    v₁ t₂ p.1 * v₂ t₂ p.2) ∂(dg₂.prod dg₂) :=
              lintegral_mono hpoint
          _ = V₂ + ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) := by
              have hdmeas : Measurable (fun p : M × M => ENNReal.ofReal
                  (((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 *
                    v₁ t₂ p.1 * v₂ t₂ p.2)) := by
                apply ENNReal.measurable_ofReal.comp
                exact (((continuous_riemannianEDistOf_toReal (I := I)
                  (S.base.metric t₂)).pow 2).measurable.mul h1m).mul h2m
              have hsplit : ∀ p : M × M,
                  ENNReal.ofReal
                    ((((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 +
                      bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                        v₁ t₂ p.1 * v₂ t₂ p.2) =
                  ENNReal.ofReal
                    (((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 *
                      v₁ t₂ p.1 * v₂ t₂ p.2) +
                  ENNReal.ofReal
                    ((bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                      (v₁ t₂ p.1 * v₂ t₂ p.2)) := by
                intro p
                rw [show ((((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 +
                      bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                        v₁ t₂ p.1 * v₂ t₂ p.2) =
                    (((riemannianEDistOf (I := I) (S.base.metric t₂) p.1 p.2).toReal) ^ 2 *
                      v₁ t₂ p.1 * v₂ t₂ p.2) +
                    (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                      (v₁ t₂ p.1 * v₂ t₂ p.2) by ring]
                rw [ENNReal.ofReal_add
                  (mul_nonneg (mul_nonneg (sq_nonneg _) (h₁.nonneg t₂ ht₂ p.1))
                    (h₂.nonneg t₂ ht₂ p.2))
                  (mul_nonneg hHdt (mul_nonneg (h₁.nonneg t₂ ht₂ p.1)
                    (h₂.nonneg t₂ ht₂ p.2)))]
              simp_rw [hsplit]
              rw [MeasureTheory.lintegral_add_left hdmeas]
              rw [show (∫⁻ p : M × M, ENNReal.ofReal
                    ((bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                      (v₁ t₂ p.1 * v₂ t₂ p.2)) ∂(dg₂.prod dg₂)) =
                  ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) *
                    ∫⁻ p : M × M, ENNReal.ofReal (v₁ t₂ p.1 * v₂ t₂ p.2)
                      ∂(dg₂.prod dg₂) from by
                rw [← MeasureTheory.lintegral_const_mul]
                · refine lintegral_congr fun p => ?_
                  rw [ENNReal.ofReal_mul hHdt]
                · exact h12meas]
              rw [conjHeatDensityPairMass_one (I := I) S h₁ h₂ ht₂, mul_one]
      calc V₁ = I₁ := hI₁.symm
        _ = I₂ := hpair.symm
        _ ≤ V₂ + ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) := hI₂_le
  · simp only [sub_self, mul_zero, ENNReal.ofReal_zero, add_zero]
    exact le_rfl

end FixedManifold


end GenericTypeI.PendingPreview
