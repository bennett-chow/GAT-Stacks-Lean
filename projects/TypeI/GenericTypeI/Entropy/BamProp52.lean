module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Continuity
public import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.Monotonicity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity
public import GenericTypeI.Defs.PendingBamEntropy
public import GenericTypeI.Entropy.PerelmanHarnack

/-!
# Bamler's Proposition 5.2: Basic Properties of Pointed Nash Entropy

This file formalizes R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 987–1097, label `Prop_NN_basic_properties`),
Proposition 5.2, equations (5.3)–(5.7).

All interior derivative identities (5.3)–(5.5), the lower derivative bound in (5.6), the lower
doubling/comparison bound in (5.7), `N(0) = 0`, and continuity of `N(τ)` at every `τ > 0` are
proved **unconditionally** with zero axioms beyond `[propext, Classical.choice, Quot.sound]`.

Because `IsHeatKernel` only encodes the weak-* terminal limit `ν_{x₀,t₀;t₀-τ} ⇀ δ_{x₀}` as
`τ → 0⁺` without a short-time Gaussian asymptotic expansion for `K`, the `τ → 0⁺` limit
`N(τ) → 0` is isolated as an explicit `Prop` hypothesis `PointedNashEntropyZeroLimit`.  From
`PointedNashEntropyZeroLimit` alone (via `dW/dτ ≤ 0` and the Mean Value Theorem on `τ N(τ)`),
we deduce `W(τ) ≤ N(τ) ≤ 0`, `dN/dτ ≤ 0` (the upper bound of (5.6)), `N(τ₂) ≤ N(τ₁)` (the upper
bound of (5.7)), and continuity at `τ = 0`, yielding `BamEntropyProp5_2Statement`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open _root_.Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

/-! ## Explicit `τ → 0⁺` limit hypothesis -/

section ZeroLimitDef

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

/-- The `τ → 0⁺` continuity limit for the pointed Nash entropy `N_{x₀, t₀}(τ)`:
`lim_{τ → 0⁺} N_{x₀, t₀}(τ) = 0 = N_{x₀, t₀}(0)`.

Mathematically this follows from the short-time Gaussian asymptotic of the heat kernel, which is
not part of `IsHeatKernel`.  All other ingredients of Proposition 5.2 (including `W(τ) ≤ 0`,
`dN/dτ ≤ 0`, and `N(τ₂) ≤ N(τ₁)`) follow unconditionally or from this single limit. -/
def PointedNashEntropyZeroLimit [ConnectedSpace M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), IsHeatKernel (I := I) S K →
  IsHeatKernelSmooth (I := I) D K →
  IsHeatKernelPositive D K →
  IsHeatKernelUnitMass (I := I) S K →
  ∀ (x₀ : M), ∀ (t₀ : ℝ), t₀ ∈ D.carrier →
  0 < Module.finrank ℝ E →
    ContinuousWithinAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} 0

end ZeroLimitDef

/-! ## Continuity of `N_{x₀, t₀}(τ)` for `τ > 0` -/

section ContinuityPos

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M]

local instance instMeasurableSpaceBamProp52Cont : MeasurableSpace M := borel M
local instance instBorelSpaceBamProp52Cont : BorelSpace M := ⟨rfl⟩

/-- Continuity of `N_{x₀, t₀}(τ)` on any compact interval `[a, b] ⊆ {τ' > 0 | t₀ - τ' ∈ D.carrier}`
for a smooth positive heat kernel `K`.  Works up to the boundary of `D.carrier`. -/
theorem pointedNashEntropy_continuousOn_Icc
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {a b : ℝ} (ha : 0 < a) (hsub : Set.Icc a b ⊆ {τ' : ℝ | 0 < τ' ∧ t₀ - τ' ∈ D.carrier}) :
    ContinuousOn (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ') (Set.Icc a b) := by
  have _ := hD
  let g_rev : ℝ → SmoothRiemannianMetric I M := fun τ' => S.base.metric (t₀ - τ')
  have hgram : ∀ (q : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_rev p.1) q p.2 i j)
        (Set.Icc a b ×ˢ (trivializationAt E (TangentSpace I) q).baseSet) := by
    intro q i j
    have hcg := SolutionOn.continuousOn_chartGram S hS q i j
    have hmap : Continuous (fun p : ℝ × M => (t₀ - p.1, p.2)) :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd
    have hmaps : Set.MapsTo (fun p : ℝ × M => (t₀ - p.1, p.2))
        (Set.Icc a b ×ˢ (trivializationAt E (TangentSpace I) q).baseSet)
        (D.carrier ×ˢ (trivializationAt E (TangentSpace I) q).baseSet) := by
      intro p hp
      exact ⟨(hsub hp.1).2, hp.2⟩
    exact (hcg.comp hmap.continuousOn hmaps).congr fun _ _ => rfl
  let F : ℝ → M → ℝ := fun τ' y =>
    conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ') * K x₀ t₀ y (t₀ - τ')
  have hKcont : ContinuousOn (fun p : ℝ × M => K x₀ t₀ p.2 (t₀ - p.1))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    have hmap : Continuous (fun p : ℝ × M => (t₀ - p.1, p.2)) :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd
    have hmaps : Set.MapsTo (fun p : ℝ × M => (t₀ - p.1, p.2))
        (Set.Icc a b ×ˢ (Set.univ : Set M))
        ((D.carrier ∩ Set.Iio t₀) ×ˢ (Set.univ : Set M)) := by
      intro p hp
      have hτ := hsub hp.1
      exact ⟨⟨hτ.2, sub_lt_self t₀ hτ.1⟩, Set.mem_univ p.2⟩
    exact (hsm.jointCont_right x₀ t₀ ht₀).comp hmap.continuousOn hmaps
  have hpref_pos : ∀ p ∈ Set.Icc a b ×ˢ (Set.univ : Set M),
      0 < perelmanDensityPrefactor (Module.finrank ℝ E) p.1 := fun p hp =>
    prefactor_pos (Module.finrank ℝ E) (lt_of_lt_of_le ha hp.1.1)
  have hpref_cont : ContinuousOn
      (fun p : ℝ × M => perelmanDensityPrefactor (Module.finrank ℝ E) p.1)
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    unfold perelmanDensityPrefactor
    refine ((continuousOn_const.mul continuousOn_const).mul continuousOn_fst).rpow_const ?_
    intro p hp
    left
    have hpos1 : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hpos1.ne'
  have hKpos : ∀ p ∈ Set.Icc a b ×ˢ (Set.univ : Set M), 0 < K x₀ t₀ p.2 (t₀ - p.1) := by
    intro p hp
    have hτ := hsub hp.1
    exact hpos x₀ t₀ ht₀ p.2 (t₀ - p.1) hτ.2 (sub_lt_self t₀ hτ.1)
  have hFcont : ContinuousOn (fun p : ℝ × M => F p.1 p.2)
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    have hpot_cont : ContinuousOn
        (fun p : ℝ × M => conjHeatKernelPotential E K x₀ t₀ p.2 (t₀ - p.1))
        (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
      have heq : Set.EqOn
          (fun p : ℝ × M => conjHeatKernelPotential E K x₀ t₀ p.2 (t₀ - p.1))
          (fun p : ℝ × M =>
            -Real.log (K x₀ t₀ p.2 (t₀ - p.1) /
              perelmanDensityPrefactor (Module.finrank ℝ E) p.1))
          (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
        intro p _
        simp only [conjHeatKernelPotential, perelmanPotential, sub_sub_cancel]
      refine ContinuousOn.congr ?_ heq
      refine ((hKcont.div hpref_cont fun p hp => (hpref_pos p hp).ne').log ?_).neg
      intro p hp
      exact div_ne_zero (hKpos p hp).ne' (hpref_pos p hp).ne'
    exact hpot_cont.mul hKcont
  have hint_cont := integral_family_cont (I := I) (M := M) isCompact_Icc hgram hFcont
  have heq : Set.EqOn
      (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      (fun τ' : ℝ =>
        (∫ y, F τ' y ∂(riemannianMeasureFamily (I := I) (M := M) g_rev τ')) -
          (Module.finrank ℝ E : ℝ) / 2)
      (Set.Icc a b) := by
    intro τ' hτ'
    dsimp only
    have hτpos : 0 < τ' := (hsub hτ').1
    rw [pointedNashEntropy_eq_integral_conjHeatKernelMeasure S K x₀ t₀ hτpos
      (fun y => hKpos (τ', y) ⟨hτ', Set.mem_univ y⟩)]
    have hcont_y : Continuous (fun y : M => K x₀ t₀ y (t₀ - τ')) :=
      hKcont.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hτ', trivial⟩)
    rw [integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτpos) hcont_y
      (fun y => (hKpos (τ', y) ⟨hτ', Set.mem_univ y⟩).le)]
    rfl
  exact (hint_cont.sub continuousOn_const).congr heq

/-- Continuity of `N_{x₀, t₀}(τ)` at every `τ > 0` with `t₀ - τ ∈ D.carrier`, unconditional on
any short-time asymptotic. -/
theorem pointedNashEntropy_continuousWithinAt_pos
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {τ : ℝ} (hτ : 0 < τ) (hmem : t₀ - τ ∈ D.carrier) :
    ContinuousWithinAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} τ := by
  let A : Set ℝ := {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier}
  let a : ℝ := τ / 2
  have ha_pos : 0 < a := half_pos hτ
  have ha_lt : a < τ := half_lt_self hτ
  by_cases hex : ∃ b : ℝ, τ < b ∧ t₀ - b ∈ D.carrier
  · obtain ⟨b, hτb, hbmem⟩ := hex
    have hsub : Set.Icc a b ⊆ {τ' : ℝ | 0 < τ' ∧ t₀ - τ' ∈ D.carrier} := by
      intro τ' hτ'
      refine ⟨lt_of_lt_of_le ha_pos hτ'.1, ?_⟩
      have hsubD : Set.Icc (t₀ - b) t₀ ⊆ D.carrier := hD.ordConnected.out hbmem ht₀
      exact hsubD ⟨by linarith [hτ'.2], by linarith [lt_of_lt_of_le ha_pos hτ'.1]⟩
    have hcont := pointedNashEntropy_continuousOn_Icc hD S hS K hsm hpos x₀ ht₀ ha_pos hsub
    have hnhds : Set.Icc a b ∈ 𝓝 τ := Icc_mem_nhds ha_lt hτb
    exact (hcont τ ⟨ha_lt.le, hτb.le⟩).continuousAt hnhds |>.continuousWithinAt
  · have hsub : Set.Icc a τ ⊆ {τ' : ℝ | 0 < τ' ∧ t₀ - τ' ∈ D.carrier} := by
      intro τ' hτ'
      refine ⟨lt_of_lt_of_le ha_pos hτ'.1, ?_⟩
      have hsubD : Set.Icc (t₀ - τ) t₀ ⊆ D.carrier := hD.ordConnected.out hmem ht₀
      exact hsubD ⟨by linarith [hτ'.2], by linarith [lt_of_lt_of_le ha_pos hτ'.1]⟩
    have hcont := pointedNashEntropy_continuousOn_Icc hD S hS K hsm hpos x₀ ht₀ ha_pos hsub
    have hmem_nhds : Set.Icc a τ ∈ 𝓝[A] τ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Ioi a, isOpen_Ioi.mem_nhds ha_lt, ?_⟩
      rintro τ' ⟨hτ'a, hτ'A⟩
      refine ⟨le_of_lt hτ'a, ?_⟩
      by_contra hgt
      exact hex ⟨τ', lt_of_not_ge hgt, hτ'A.2⟩
    exact (hcont τ ⟨ha_lt.le, le_rfl⟩).mono_of_mem_nhdsWithin hmem_nhds

end ContinuityPos

/-! ## Interior derivative identities (5.3)–(5.5) under `[I.Boundaryless]` -/

section DerivativesBoundaryless

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M]

local instance instMeasurableSpaceBamProp52Deriv : MeasurableSpace M := borel M
local instance instBorelSpaceBamProp52Deriv : BorelSpace M := ⟨rfl⟩

/-- Any `τ > 0` with `t₀ - τ ∈ D.regular` sits inside a compact interval `[τ - δ, τ + δ]`
whose times lie in `U := {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular}`. -/
private lemma exists_closed_subinterval_regular
    {D : RealTimeInterval} {t₀ τ : ℝ} (hτ : 0 < τ) (hreg : t₀ - τ ∈ D.regular) :
    ∃ δ : ℝ, 0 < δ ∧
      Set.Icc (τ - δ) (τ + δ) ⊆ {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular} := by
  have hUopen : IsOpen {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular} :=
    isOpen_Ioi.inter (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen τ ⟨hτ, hreg⟩
  refine ⟨ε / 2, half_pos hε, fun r hr => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2, hε]

/- On any closed subinterval `Dr = RealTimeInterval.closed a b hab` contained in
`{r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular}`, the reversed heat kernel `u(r, y) := K x₀ t₀ y (t₀ - r)`
solves `∂_r u = Δ_{g_{t₀ - r}} u - R_{t₀ - r} u`, i.e., `IsHeatPotOn Dr G (-R) u`. -/
omit [I.Boundaryless] [CompactSpace M] in
private lemma conjHeatKernel_isHeatPotOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular}) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed a b hab)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) t₀)
      (fun r x => -S.scalar (t₀ - r) x)
      (fun r y => K x₀ t₀ y (t₀ - r)) := by
  let Dr := RealTimeInterval.closed a b hab
  have hmaps_reg : Set.MapsTo (fun q : ℝ × M => (t₀ - q.1, q.2))
      (Dr.regular ×ˢ (Set.univ : Set M)) ((D.regular ∩ Set.Iio t₀) ×ˢ Set.univ) := by
    rintro ⟨r, y⟩ ⟨hr, _⟩
    have hm := hsub (Dr.regular_subset hr)
    exact ⟨⟨hm.2, sub_lt_self t₀ hm.1⟩, Set.mem_univ y⟩
  have hmaps_car : Set.MapsTo (fun q : ℝ × M => (t₀ - q.1, q.2))
      (Dr.carrier ×ˢ (Set.univ : Set M)) ((D.carrier ∩ Set.Iio t₀) ×ˢ Set.univ) := by
    rintro ⟨r, y⟩ ⟨hr, _⟩
    have hm := hsub hr
    exact ⟨⟨D.regular_subset hm.2, sub_lt_self t₀ hm.1⟩, Set.mem_univ y⟩
  have hflip_sm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (t₀ - q.1, q.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hflip_cont : Continuous (fun q : ℝ × M => (t₀ - q.1, q.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  refine
    { jointSmooth := (hsm.jointSmooth_right x₀ t₀ ht₀).comp hflip_sm.contMDiffOn hmaps_reg
      jointCont := (hsm.jointCont_right x₀ t₀ ht₀).comp hflip_cont.continuousOn hmaps_car
      sliceSmooth := fun r hr => by
        have hm := hsub hr
        exact hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - r) (D.regular_subset hm.2)
          (sub_lt_self t₀ hm.1)
      equation := fun r hr y => by
        have hm := hsub (Dr.regular_subset hr)
        have hconj := hK.conj_heat_eq_regular x₀ ht₀ hm.2 (sub_lt_self t₀ hm.1) y
        have hsub_d : HasDerivAt (fun s : ℝ => t₀ - s) (-1) r :=
          (hasDerivAt_id r).const_sub t₀
        have hcomp := hconj.comp r hsub_d
        refine hcomp.congr_deriv ?_
        dsimp only [Function.comp_def, reverseFamily, laplacianAt]
        ring }

/-- **Identity (5.3) and (5.4) (unconditional)**: at any interior backward time `τ > 0`
(`t₀ - τ ∈ D.regular`), `N` is differentiable with derivative
`∫ |∇f|² + R dν - n / (2τ) = (W(τ) - N(τ)) / τ`, and `τ * N(τ)` has derivative `W(τ)`. -/
theorem tau_mul_pointedNashEntropy_hasDerivAt_boundaryless
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {τ : ℝ} (hτ : 0 < τ) (hreg : t₀ - τ ∈ D.regular) :
    HasDerivAt (fun τ' : ℝ => τ' * pointedNashEntropy (I := I) S K x₀ t₀ τ')
      (pointedWEntropy (I := I) S K x₀ t₀ τ) τ ∧
    HasDerivAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      ((pointedWEntropy (I := I) S K x₀ t₀ τ - pointedNashEntropy (I := I) S K x₀ t₀ τ) / τ)
      τ := by
  classical
  let n : ℕ := Module.finrank ℝ E
  let U : Set ℝ := {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular}
  have hUo : IsOpen U :=
    isOpen_Ioi.inter (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
  have hτU : τ ∈ U := ⟨hτ, hreg⟩
  obtain ⟨δ, hδ, hδsub⟩ := exists_closed_subinterval_regular hτ hreg
  let Dr := RealTimeInterval.closed (τ - δ) (τ + δ) (by linarith)
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) t₀
  let u : ℝ → M → ℝ := fun r y => K x₀ t₀ y (t₀ - r)
  let f : ℝ → M → ℝ := fun r => perelmanPotential n r (u r)
  have hu_pot := conjHeatKernel_isHeatPotOn S K hK hsm x₀ ht₀ (by linarith) hδsub
  have hu_pos : ∀ r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ), ∀ y : M, 0 < u r y := by
    intro r hr y
    have hm := hδsub (Dr.regular_subset hr.1)
    exact hpos x₀ t₀ ht₀ y (t₀ - r) (D.regular_subset hm.2) (sub_lt_self t₀ hm.1)
  have hτDr : τ ∈ Dr.regular := by
    change τ ∈ Set.Ioo (τ - δ) (τ + δ)
    exact ⟨by linarith, by linarith⟩
  let U' : Set ℝ := Dr.regular ∩ Set.Ioi 0
  have hU'o : IsOpen U' := Dr.regular_isOpen.inter isOpen_Ioi
  have hτU' : τ ∈ U' := ⟨hτDr, hτ⟩
  have hU'map : Set.MapsTo (fun r : ℝ => t₀ - r) U' D.regular := by
    intro r hr
    exact (hδsub (Dr.regular_subset hr.1)).2
  have hgram (q : M) (i j : Fin n) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (G.metric p.1) q p.2 i j)
        (U' ×ˢ (trivializationAt E (TangentSpace I) q).baseSet) := by
    simpa only [G] using revGram_smooth (I := I) (M := M) (S := S) hS t₀ hU'map q i j
  have hf_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U' ×ˢ Set.univ) :=
    potential_joint (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x) u n hu_pot hu_pos
  have hu_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U' ×ˢ Set.univ) :=
    hu_pot.jointSmooth.mono (Set.prod_mono (fun _ hr => hr.1) Set.Subset.rfl)
  have hvar := first_var_joint (I := I) (M := M) (g_fam := G.metric)
    (f := fun r y => u r y * f r y) hU'o hτU' hgram (hu_joint.mul hf_joint)
  let g := G.metric τ
  have hf_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f τ) :=
    potential_slice (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x) u n hu_pot
      hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩)
  have hu_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) :=
    hu_pot.sliceSmooth τ (Dr.regular_subset hτDr)
  have hdens_eq : perelmanDensity n τ (f τ) = u τ :=
    density_potential n (u τ) hτ (hu_pos τ ⟨hτDr, hτ⟩)
  have hgreen := integral_smul_laplacian_sub_eq_zero_family (I := I) (M := M) G.metric
    hf_slice hu_slice τ
  have hwgrad := weighted_grad_zero (I := I) g hf_slice hf_slice
  let μ_base := riemannianVolumeMeasure (I := I) (M := M) g
  have hmeas_exp : AEMeasurable
      (fun x : M => ENNReal.ofReal (expNegPotentialDensity (f τ) x)) μ_base :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hf_slice).continuous).aemeasurable
  have hwgrad_u :
      (∫ x, u τ x * (laplacianAt (I := I) G τ (f τ) x -
          g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x))
        ∂μ_base) = 0 := by
    have h1 : (fun x : M => u τ x * (laplacianAt (I := I) G τ (f τ) x -
          g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x))) =
        fun x : M => perelmanDensityPrefactor n τ *
          (expNegPotentialDensity (f τ) x * (ΔG (I := I) g ⟨_, hf_slice⟩ x -
            g.inner x ((gradG (I := I) g ⟨_, hf_slice⟩) x)
              ((gradG (I := I) g ⟨_, hf_slice⟩) x))) := by
      funext x
      have hux : u τ x = perelmanDensity n τ (f τ) x := (congrFun hdens_eq x).symm
      rw [hux, perelmanDensity, laplacianAt_eq_delta G τ hf_slice rfl x]
      change perelmanDensityPrefactor n τ * expNegPotentialDensity (f τ) x * _ = _
      simp only [gradient_eq_gradFun]
      change _ = perelmanDensityPrefactor n τ * (expNegPotentialDensity (f τ) x *
        (ΔG (I := I) g ⟨_, hf_slice⟩ x -
          g.inner x (gradFun (I := I) g (f τ) x) (gradFun (I := I) g (f τ) x)))
      ring
    rw [h1, integral_const_mul,
      ← expNegPotentialWeightedMeasure_integral_eq_base μ_base (f τ) _ hmeas_exp,
      hwgrad, mul_zero]
  have hu_lap_cont : Continuous (fun x : M => laplacianAt (I := I) G τ (u τ) x) := by
    have hcongr : (fun x : M => laplacianAt (I := I) G τ (u τ) x) =
        fun x => ΔG (I := I) g ⟨_, hu_slice⟩ x := by
      funext x; exact laplacianAt_eq_delta G τ hu_slice rfl x
    rw [hcongr]
    exact (Δ_g_contMDiff (I := I) g ⟨_, hu_slice⟩).continuous
  have hf_lap_cont : Continuous (fun x : M => laplacianAt (I := I) G τ (f τ) x) := by
    have hcongr : (fun x : M => laplacianAt (I := I) G τ (f τ) x) =
        fun x => ΔG (I := I) g ⟨_, hf_slice⟩ x := by
      funext x; exact laplacianAt_eq_delta G τ hf_slice rfl x
    rw [hcongr]
    exact (Δ_g_contMDiff (I := I) g ⟨_, hf_slice⟩).continuous
  have hgrad_sq_cont : Continuous (fun x : M =>
      g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x)) := by
    change Continuous (normGradSqFun (I := I) g (f τ))
    exact (normGradSqFun_contMDiff (I := I) g hf_slice).continuous
  have hR_cont : Continuous (fun x : M => S.scalar (t₀ - τ) x) := by
    change Continuous (metricScalarAt (I := I) (M := M) g)
    exact (metricScalar_smooth (I := I) (M := M) g).continuous
  have hu_cont : Continuous (u τ) := hu_slice.continuous
  have hf_cont : Continuous (f τ) := hf_slice.continuous
  have hint_fn (ϕ : M → ℝ) (hϕ : Continuous ϕ) : Integrable ϕ μ_base :=
    hϕ.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (HasCompactSupport.of_compactSpace _)
  have hgreen_u :
      (∫ x, (f τ x * laplacianAt (I := I) G τ (u τ) x -
          u τ x * laplacianAt (I := I) G τ (f τ) x) ∂μ_base) = 0 := by
    simpa only [riemannianMeasureFamily_def, g,
      laplacianAt_eq_delta G τ hu_slice rfl,
      laplacianAt_eq_delta G τ hf_slice rfl] using hgreen
  have hmass_tau : (∫ x, u τ x ∂μ_base) = 1 :=
    hmass x₀ t₀ ht₀ (t₀ - τ) (D.regular_subset hreg) (sub_lt_self t₀ hτ)
  have hderiv_val :
      (∫ x, (deriv (fun s : ℝ => u s x * f s x) τ +
          (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) G.metric τ x * (u τ x * f τ x))
        ∂(riemannianMeasureFamily (I := I) (M := M) G.metric τ)) =
      (∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) ∂μ_base) -
        (n : ℝ) / (2 * τ) := by
    have hpt : (fun x : M =>
        deriv (fun s : ℝ => u s x * f s x) τ +
          (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) G.metric τ x * (u τ x * f τ x)) =
        fun x : M =>
          (f τ x * laplacianAt (I := I) G τ (u τ) x -
            u τ x * laplacianAt (I := I) G τ (f τ) x) +
          2 * (u τ x * (laplacianAt (I := I) G τ (f τ) x -
            g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x))) +
          ((u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
            (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x)) -
            ((n : ℝ) / (2 * τ)) * u τ x) := by
      funext x
      have hu_d : HasDerivAt (fun s : ℝ => u s x)
          (laplacianAt (I := I) G τ (u τ) x - S.scalar (t₀ - τ) x * u τ x) τ := by
        simpa [u, G, laplacianAt, SolutionOn.scalar, sub_eq_add_neg, neg_mul] using
          hu_pot.equation τ hτDr x
      have hf_d : HasDerivAt (fun s : ℝ => f s x)
          (laplacianAt (I := I) G τ (f τ) x -
            g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x) +
            S.scalar (t₀ - τ) x - (n : ℝ) / (2 * τ)) τ := by
        simpa [f, g, sub_neg_eq_add] using
          potential_pde (I := I) Dr G (fun r z => -S.scalar (t₀ - r) z) u n hu_pot
            hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩) x
      have hmul_d : deriv (fun s : ℝ => u s x * f s x) τ =
          (laplacianAt (I := I) G τ (u τ) x - S.scalar (t₀ - τ) x * u τ x) * f τ x +
          u τ x * (laplacianAt (I := I) G τ (f τ) x -
            g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x) +
            S.scalar (t₀ - τ) x - (n : ℝ) / (2 * τ)) := (hu_d.mul hf_d).deriv
      have htr : traceTimeDerivMetric (I := I) G.metric τ x = 2 * S.scalar (t₀ - τ) x := by
        simpa [traceTimeDerivMetricAt] using revTrace_eq (I := I) hS t₀ τ hreg x
      rw [hmul_d, htr]
      ring
    change (∫ x, _ ∂μ_base) = _
    rw [hpt]
    have hI1 : Integrable (fun x : M => f τ x * laplacianAt (I := I) G τ (u τ) x -
        u τ x * laplacianAt (I := I) G τ (f τ) x) μ_base :=
      hint_fn _ ((hf_cont.mul hu_lap_cont).sub (hu_cont.mul hf_lap_cont))
    have hI2 : Integrable (fun x : M => 2 * (u τ x * (laplacianAt (I := I) G τ (f τ) x -
        g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x)))) μ_base :=
      hint_fn _ (continuous_const.mul (hu_cont.mul (hf_lap_cont.sub hgrad_sq_cont)))
    have hI3 : Integrable (fun x : M => u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
        (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x)) μ_base :=
      hint_fn _ (hu_cont.mul (hgrad_sq_cont.add hR_cont))
    have hI4 : Integrable (fun x : M => ((n : ℝ) / (2 * τ)) * u τ x) μ_base :=
      hint_fn _ (continuous_const.mul hu_cont)
    have hI12 : Integrable (fun x : M =>
        (f τ x * laplacianAt (I := I) G τ (u τ) x - u τ x * laplacianAt (I := I) G τ (f τ) x) +
        2 * (u τ x * (laplacianAt (I := I) G τ (f τ) x -
          g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x)))) μ_base :=
      hI1.add hI2
    have hI34 : Integrable (fun x : M =>
        u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) -
        ((n : ℝ) / (2 * τ)) * u τ x) μ_base :=
      hI3.sub hI4
    change (∫ x, ((f τ x * laplacianAt (I := I) G τ (u τ) x -
          u τ x * laplacianAt (I := I) G τ (f τ) x) +
        2 * (u τ x * (laplacianAt (I := I) G τ (f τ) x -
          g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x)))) +
        (u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) -
          ((n : ℝ) / (2 * τ)) * u τ x) ∂μ_base) = _
    rw [integral_add hI12 hI34]
    have hA : (∫ x, (f τ x * laplacianAt (I := I) G τ (u τ) x -
          u τ x * laplacianAt (I := I) G τ (f τ) x) +
        2 * (u τ x * (laplacianAt (I := I) G τ (f τ) x -
          g.inner x (gradientFun (I := I) g (f τ) x) (gradientFun (I := I) g (f τ) x)))
        ∂μ_base) = 0 := by
      rw [integral_add hI1 hI2, hgreen_u, zero_add, integral_const_mul, hwgrad_u, mul_zero]
    have hB : (∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) -
        ((n : ℝ) / (2 * τ)) * u τ x ∂μ_base) =
        (∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) ∂μ_base) -
        (n : ℝ) / (2 * τ) := by
      rw [integral_sub hI3 hI4, integral_const_mul, hmass_tau, mul_one]
    rw [hA, hB, zero_add]
  have hvar' : HasDerivAt (fun s : ℝ => ∫ x, u s x * f s x ∂(riemannianMeasureFamily G.metric s))
      ((∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) ∂μ_base) -
        (n : ℝ) / (2 * τ)) τ := hvar.congr_deriv hderiv_val
  have hN_eq : (fun r : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ r) =ᶠ[𝓝 τ]
      fun r : ℝ => (∫ x, u r x * f r x ∂(riemannianMeasureFamily G.metric r)) - (n : ℝ) / 2 := by
    filter_upwards [hU'o.mem_nhds hτU'] with r hr
    have hrpos : 0 < r := hr.2
    have hrmem : t₀ - r ∈ D.carrier := D.regular_subset (hδsub (Dr.regular_subset hr.1)).2
    have hr_kpos : ∀ y : M, 0 < K x₀ t₀ y (t₀ - r) := fun y =>
      hpos x₀ t₀ ht₀ y (t₀ - r) hrmem (sub_lt_self t₀ hrpos)
    rw [pointedNashEntropy_eq_integral_conjHeatKernelMeasure S K x₀ t₀ hrpos hr_kpos]
    have hcont_r : Continuous (fun y : M => K x₀ t₀ y (t₀ - r)) :=
      (hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - r) hrmem (sub_lt_self t₀ hrpos)).continuous
    rw [integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hrpos) hcont_r
      (fun y => (hr_kpos y).le)]
    congr 1
    rw [riemannianMeasureFamily_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change conjHeatKernelPotential E K x₀ t₀ y (t₀ - r) * K x₀ t₀ y (t₀ - r) = u r y * f r y
    have hfeq : f r y = conjHeatKernelPotential E K x₀ t₀ y (t₀ - r) := by
      simp only [f, u, n, conjHeatKernelPotential, sub_sub_cancel]
    rw [hfeq, mul_comm]
  have hN_deriv : HasDerivAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      ((∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
          (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) ∂μ_base) -
        (n : ℝ) / (2 * τ)) τ :=
    (hvar'.sub_const ((n : ℝ) / 2)).congr_of_eventuallyEq hN_eq
  have hW_eq : pointedWEntropy (I := I) S K x₀ t₀ τ =
      pointedNashEntropy (I := I) S K x₀ t₀ τ +
        τ * ((∫ x, u τ x * (g.inner x (gradientFun (I := I) g (f τ) x)
            (gradientFun (I := I) g (f τ) x) + S.scalar (t₀ - τ) x) ∂μ_base) -
          (n : ℝ) / (2 * τ)) := by
    have hτ_kpos : ∀ y : M, 0 < K x₀ t₀ y (t₀ - τ) := fun y =>
      hpos x₀ t₀ ht₀ y (t₀ - τ) (D.regular_subset hreg) (sub_lt_self t₀ hτ)
    have hN_val : pointedNashEntropy (I := I) S K x₀ t₀ τ =
        (∫ x, u τ x * f τ x ∂μ_base) - (n : ℝ) / 2 := by
      rw [pointedNashEntropy_eq_integral_conjHeatKernelMeasure S K x₀ t₀ hτ hτ_kpos,
        integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτ) hu_cont
          (fun y => (hτ_kpos y).le)]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      have hfeq : f τ y = conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ) := by
        simp only [f, u, n, conjHeatKernelPotential, sub_sub_cancel]
      rw [hfeq, mul_comm]
    rw [pointedWEntropy, bamlerWFunctional_eq_bamler_integral]
    have hmeas_w : AEMeasurable
        (fun y : M => ENNReal.ofReal (perelmanDensity n τ (f τ) y)) μ_base :=
      (ENNReal.continuous_ofReal.comp
        (by rw [hdens_eq]; exact hu_cont)).aemeasurable
    have hfeq_slice : (fun y : M => conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ)) = f τ := by
      funext y; simp only [f, u, n, conjHeatKernelPotential, sub_sub_cancel]
    have hmul_eq : perelmanWeightedMeasure μ_base n τ (f τ) =
        conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ) := by
      rw [← hfeq_slice]
      dsimp only [μ_base, n, g, G, reverseFamily, flowG]
      simpa only [sub_sub_cancel] using
        perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
          (E := E) (I := I) S K x₀ (sub_lt_self t₀ hτ) hτ_kpos
    change (∫ y, (τ * (g.inner y (gradientFun (I := I) g (fun z =>
          conjHeatKernelPotential E K x₀ t₀ z (t₀ - τ)) y)
        (gradientFun (I := I) g (fun z =>
          conjHeatKernelPotential E K x₀ t₀ z (t₀ - τ)) y) +
        metricScalarAt (I := I) (M := M) g y) +
        conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ) - (n : ℝ))
      ∂perelmanWeightedMeasure μ_base n τ
        (fun z => conjHeatKernelPotential E K x₀ t₀ z (t₀ - τ))) = _
    rw [hfeq_slice, hmul_eq,
      integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτ) hu_cont
        (fun y => (hτ_kpos y).le)]
    have hscalar_eq : ∀ y : M, metricScalarAt (I := I) (M := M) g y = S.scalar (t₀ - τ) y :=
      fun _ => rfl
    have hLHS :
        (∫ y, (τ * (g.inner y (gradientFun (I := I) g (f τ) y) (gradientFun (I := I) g (f τ) y) +
            metricScalarAt (I := I) (M := M) g y) + f τ y - (n : ℝ)) * u τ y ∂μ_base) =
        τ * (∫ y, u τ y * (g.inner y (gradientFun (I := I) g (f τ) y)
            (gradientFun (I := I) g (f τ) y) + S.scalar (t₀ - τ) y) ∂μ_base) +
          (∫ y, u τ y * f τ y ∂μ_base) - (n : ℝ) := by
      have h1 : Integrable (fun y : M => τ * (u τ y * (g.inner y (gradientFun (I := I) g (f τ) y)
          (gradientFun (I := I) g (f τ) y) + S.scalar (t₀ - τ) y))) μ_base :=
        hint_fn _ (continuous_const.mul (hu_cont.mul (hgrad_sq_cont.add hR_cont)))
      have h2 : Integrable (fun y : M => u τ y * f τ y) μ_base :=
        hint_fn _ (hu_cont.mul hf_cont)
      have h3 : Integrable (fun y : M => (n : ℝ) * u τ y) μ_base :=
        hint_fn _ (continuous_const.mul hu_cont)
      have heq_int :
          (fun y : M => (τ * (g.inner y (gradientFun (I := I) g (f τ) y)
              (gradientFun (I := I) g (f τ) y) + metricScalarAt (I := I) (M := M) g y) +
              f τ y - (n : ℝ)) * u τ y) =
          fun y : M => (τ * (u τ y * (g.inner y (gradientFun (I := I) g (f τ) y)
              (gradientFun (I := I) g (f τ) y) + S.scalar (t₀ - τ) y)) +
            u τ y * f τ y) - (n : ℝ) * u τ y := by
        funext y; rw [hscalar_eq y]; ring
      have h12 : Integrable (fun y : M =>
          τ * (u τ y * (g.inner y (gradientFun (I := I) g (f τ) y)
            (gradientFun (I := I) g (f τ) y) + S.scalar (t₀ - τ) y)) +
          u τ y * f τ y) μ_base := h1.add h2
      rw [heq_int, integral_sub h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul, hmass_tau, mul_one]
    have hcongr_w :
        (∫ y, (τ * (g.inner y (gradientFun (I := I) g (f τ) y)
              (gradientFun (I := I) g (f τ) y) + metricScalarAt (I := I) (M := M) g y) +
              conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ) - (n : ℝ)) *
            K x₀ t₀ y (t₀ - τ)
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (t₀ - τ))) =
        ∫ y, (τ * (g.inner y (gradientFun (I := I) g (f τ) y)
              (gradientFun (I := I) g (f τ) y) + metricScalarAt (I := I) (M := M) g y) +
            f τ y - (n : ℝ)) * u τ y ∂μ_base := by
      dsimp only [μ_base, u, g, G, reverseFamily, flowG]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [congrFun hfeq_slice y]
    rw [hcongr_w, hLHS, hN_val]
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp [hτne]
    ring
  have hprod : HasDerivAt (fun τ' : ℝ => τ' * pointedNashEntropy (I := I) S K x₀ t₀ τ')
      (pointedWEntropy (I := I) S K x₀ t₀ τ) τ := by
    have h := (hasDerivAt_id τ).mul hN_deriv
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]
    exact hW_eq.symm
  refine ⟨hprod, hN_deriv.congr_deriv ?_⟩
  have hτne : τ ≠ 0 := hτ.ne'
  rw [hW_eq]
  field_simp [hτne]
  ring

/-- **Identity (5.5) (unconditional)**: at any interior backward time `τ > 0`
(`t₀ - τ ∈ D.regular`), `pointedWEntropy` has derivative
`-2 * τ * ∫ nashDissipationIntegrand ∂ν_{t₀ - τ} ≤ 0`, and so does
`τ' ↦ deriv (fun τ'' => τ'' * N(τ'')) τ'`. -/
theorem pointedWEntropy_hasDerivAt_boundaryless
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {τ : ℝ} (hτ : 0 < τ) (hreg : t₀ - τ ∈ D.regular)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ)) :
    HasDerivAt (fun τ' : ℝ => pointedWEntropy (I := I) S K x₀ t₀ τ')
      (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) τ ∧
    (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
      ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) ≤ 0 ∧
    HasDerivAt
      (fun τ' : ℝ => deriv (fun τ'' : ℝ => τ'' * pointedNashEntropy (I := I) S K x₀ t₀ τ'') τ')
      (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) τ := by
  classical
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨δ, hδ, hδsub⟩ := exists_closed_subinterval_regular hτ hreg
  let Dr := RealTimeInterval.closed (τ - δ) (τ + δ) (by linarith)
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) t₀
  let u : ℝ → M → ℝ := fun r y => K x₀ t₀ y (t₀ - r)
  have hu_pot := conjHeatKernel_isHeatPotOn S K hK hsm x₀ ht₀ (by linarith) hδsub
  have hu_pos : ∀ r ∈ Dr.regular ∩ Set.Ioi (0 : ℝ), ∀ y : M, 0 < u r y := by
    intro r hr y
    have hm := hδsub (Dr.regular_subset hr.1)
    exact hpos x₀ t₀ ht₀ y (t₀ - r) (D.regular_subset hm.2) (sub_lt_self t₀ hm.1)
  have hτDr : τ ∈ Dr.regular := by
    change τ ∈ Set.Ioo (τ - δ) (τ + δ)
    exact ⟨by linarith, by linarith⟩
  have hw := w_rev_square (I := I) S hS t₀ u hu_pot hu_pos hτDr hτ hreg
  dsimp only [WEntropyHasFirstVariationAt, wFunctionalAlong] at hw
  have hw_eq :
      wFunctionalAlong (volumeMeasureFamily (I := I) (M := M) (reverseFamily (flowG (I := I) S) t₀))
          (Module.finrank ℝ E) (fun r : ℝ => r)
          (fun r x => S.scalar (t₀ - r) x)
          (fun r x => ((reverseFamily (flowG (I := I) S) t₀).metric r).inner x
            (gradientFun (I := I) ((reverseFamily (flowG (I := I) S) t₀).metric r)
              (perelmanPotential (Module.finrank ℝ E) r (u r)) x)
            (gradientFun (I := I) ((reverseFamily (flowG (I := I) S) t₀).metric r)
              (perelmanPotential (Module.finrank ℝ E) r (u r)) x))
          (fun r => perelmanPotential (Module.finrank ℝ E) r (u r)) =
      fun r : ℝ => pointedWEntropy (I := I) S K x₀ t₀ r := by
    funext r
    dsimp only [wFunctionalAlong]
    simp only [pointedWEntropy, bamlerWFunctional, volumeMeasureFamily, reverseFamily,
      flowG, u, conjHeatKernelPotential, sub_sub_cancel]
    rfl
  rw [hw_eq] at hw
  have hf_eq : perelmanPotential n τ (u τ) =
      conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ := by
    funext y
    simp only [u, n, conjHeatKernelPotentialFamily, conjHeatKernelPotential, sub_sub_cancel]
  have hcongr_int :
      (∫ x, perelmanDensity n τ (perelmanPotential n τ (u τ)) x *
          normSq0S (I := I) (G.metric τ) x 2
            (metricRicciAt (I := I) (M := M) (G.metric τ) x +
              hessianSec (I := I)
                (metricCov (I := I) (M := M) (G.metric τ))
                (metricCov_smooth (I := I) (M := M) (G.metric τ))
                (perelmanPotential n τ (u τ))
                (potential_slice (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x)
                  u n hu_pot hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩)) x -
              (1 / (2 * τ)) • metricTensor0S (I := I) (G.metric τ) x)
        ∂(volumeMeasureFamily (I := I) (M := M) G τ)) =
      ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ) := by
    have hdens : perelmanDensity n τ (perelmanPotential n τ (u τ)) = u τ :=
      density_potential n (u τ) hτ (hu_pos τ ⟨hτDr, hτ⟩)
    have hnsq : ∀ y : M,
        normSq0S (I := I) (G.metric τ) y 2
          (metricRicciAt (I := I) (M := M) (G.metric τ) y +
            hessianSec (I := I)
              (metricCov (I := I) (M := M) (G.metric τ))
              (metricCov_smooth (I := I) (M := M) (G.metric τ))
              (perelmanPotential n τ (u τ))
              (potential_slice (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x)
                u n hu_pot hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩)) y -
            (1 / (2 * τ)) • metricTensor0S (I := I) (G.metric τ) y) =
        nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y := by
      intro y
      have hhess_congr :
          ∀ {f1 f2 : M → ℝ} (_hf12 : f1 = f2)
            (hf1 : ContMDiff I 𝓘(Real, Real) ∞ f1)
            (hf2 : ContMDiff I 𝓘(Real, Real) ∞ f2),
            hessianSec (I := I)
              (metricCov (I := I) (M := M) (S.base.metric (t₀ - τ)))
              (metricCov_smooth (I := I) (M := M) (S.base.metric (t₀ - τ)))
              f1 hf1 y =
            hessianSec (I := I)
              (metricCov (I := I) (M := M) (S.base.metric (t₀ - τ)))
              (metricCov_smooth (I := I) (M := M) (S.base.metric (t₀ - τ)))
              f2 hf2 y := by
        rintro f1 _ rfl hf1 hf2; rfl
      have hhe := hhess_congr hf_eq
        (potential_slice (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x)
          u n hu_pot hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩)) hf
      change normSq0S (I := I) (S.base.metric (t₀ - τ)) y 2
          (metricRicciAt (I := I) (S.base.metric (t₀ - τ)) y +
              hessianSec (I := I)
                (metricCov (I := I) (M := M) (S.base.metric (t₀ - τ)))
                (metricCov_smooth (I := I) (M := M) (S.base.metric (t₀ - τ)))
                (perelmanPotential n τ (u τ))
                (potential_slice (I := I) Dr G (fun r x => -S.scalar (t₀ - r) x)
                  u n hu_pot hτDr hτ (hu_pos τ ⟨hτDr, hτ⟩)) y -
            (1 / (2 * τ)) • metricTensorField (I := I) (S.base.metric (t₀ - τ)) y) = _
      rw [hhe]
      rfl
    have hu_cont : Continuous (u τ) :=
      (hu_pot.sliceSmooth τ (Dr.regular_subset hτDr)).continuous
    have hτ_kpos : ∀ y : M, 0 ≤ K x₀ t₀ y (t₀ - τ) := fun y =>
      (hpos x₀ t₀ ht₀ y (t₀ - τ) (D.regular_subset hreg) (sub_lt_self t₀ hτ)).le
    rw [integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτ) hu_cont hτ_kpos]
    change (∫ x, perelmanDensity n τ (perelmanPotential n τ (u τ)) x * _
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (t₀ - τ))) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hdens, hnsq y, mul_comm]
  have hw' : HasDerivAt (fun τ' : ℝ => pointedWEntropy (I := I) S K x₀ t₀ τ')
      (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) τ :=
    hw.congr_deriv (by rw [hcongr_int])
  have hnonpos :
      (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ hf y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
    exact integral_nonneg fun y => normSq0S_nonneg _ y 2 _
  have hev_deriv :
      (fun τ' : ℝ => deriv (fun τ'' : ℝ => τ'' * pointedNashEntropy (I := I) S K x₀ t₀ τ'') τ')
        =ᶠ[𝓝 τ]
      fun τ' : ℝ => pointedWEntropy (I := I) S K x₀ t₀ τ' := by
    have hnhds : Set.Ioo (τ - δ) (τ + δ) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnhds] with τ' hτ'
    have hm := hδsub ⟨hτ'.1.le, hτ'.2.le⟩
    exact (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
      x₀ ht₀ hm.1 hm.2).1.deriv
  exact ⟨hw', hnonpos, hw'.congr_of_eventuallyEq hev_deriv⟩

end DerivativesBoundaryless

/-! ## Lower/upper bounds (5.6) and two-sided comparison (5.7) under `[I.Boundaryless]` -/

section BoundsBoundaryless

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M]

local instance instMeasurableSpaceBamProp52Bnd : MeasurableSpace M := borel M
local instance instBorelSpaceBamProp52Bnd : BorelSpace M := ⟨rfl⟩

/-- **Lower bound in (5.6) (unconditional)**: if `R(·, t₀ - τ) ≥ Rmin`, then
`-n / (2 * τ) + Rmin ≤ (W(τ) - N(τ)) / τ`. -/
theorem pointedNashEntropy_deriv_ge_of_scalar_ge
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    {τ : ℝ} (hτ : 0 < τ) (hmem : t₀ - τ ∈ D.carrier)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    {Rmin : ℝ} (hR : ∀ y : M, Rmin ≤ S.scalar (t₀ - τ) y) :
    -((Module.finrank ℝ E : ℝ) / (2 * τ)) + Rmin ≤
      (pointedWEntropy (I := I) S K x₀ t₀ τ - pointedNashEntropy (I := I) S K x₀ t₀ τ) / τ := by
  let g := S.base.metric (t₀ - τ)
  let f := conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ
  let ν := conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)
  have hτ_kpos : ∀ y : M, 0 < K x₀ t₀ y (t₀ - τ) := fun y =>
    hpos x₀ t₀ ht₀ y (t₀ - τ) hmem (sub_lt_self t₀ hτ)
  have hu_cont : Continuous (fun y : M => K x₀ t₀ y (t₀ - τ)) :=
    (hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτ)).continuous
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y' s' hs' hlt' => (hpos x' t' ht' y' s' hs' hlt').le) hmass ht₀ hmem
      (sub_lt_self t₀ hτ).le
  have hmeas_w : perelmanWeightedMeasure
      (riemannianVolumeMeasure (I := I) (M := M) g) (Module.finrank ℝ E) τ f = ν := by
    dsimp only [g, f, ν]
    rw [show conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ =
      fun y => conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ) from rfl]
    simpa only [sub_sub_cancel] using
      perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
        (E := E) (I := I) S K x₀ (sub_lt_self t₀ hτ) hτ_kpos
  have hf_cont : Continuous f := hf.continuous
  have hgrad_cont : Continuous (fun y : M =>
      g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y)) := by
    change Continuous (normGradSqFun (I := I) g f)
    exact (normGradSqFun_contMDiff (I := I) g hf).continuous
  have hR_cont : Continuous (fun y : M => S.scalar (t₀ - τ) y) := by
    change Continuous (metricScalarAt (I := I) (M := M) g)
    exact (metricScalar_smooth (I := I) (M := M) g).continuous
  have hint_nu : ∀ ϕ : M → ℝ, Continuous ϕ → Integrable ϕ ν := fun ϕ hϕ => by
    have : IsFiniteMeasure ν := inferInstance
    exact hϕ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW_split : pointedWEntropy (I := I) S K x₀ t₀ τ =
      τ * (∫ y, (g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
          S.scalar (t₀ - τ) y) ∂ν) +
        (∫ y, f y ∂ν) - (Module.finrank ℝ E : ℝ) := by
    rw [pointedWEntropy, bamlerWFunctional_eq_bamler_integral]
    change (∫ y, (τ * (g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
        metricScalarAt (I := I) (M := M) g y) + f y - (Module.finrank ℝ E : ℝ))
      ∂perelmanWeightedMeasure (riemannianVolumeMeasure (I := I) (M := M) g)
        (Module.finrank ℝ E) τ f) = _
    rw [hmeas_w]
    have h1 : Integrable (fun y : M =>
        τ * (g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
          S.scalar (t₀ - τ) y)) ν :=
      hint_nu _ (continuous_const.mul (hgrad_cont.add hR_cont))
    have h2 : Integrable f ν := hint_nu f hf_cont
    have h3 : Integrable (fun _ : M => (Module.finrank ℝ E : ℝ)) ν :=
      hint_nu _ continuous_const
    have hcongr : (fun y : M =>
        τ * (g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
          metricScalarAt (I := I) (M := M) g y) + f y - (Module.finrank ℝ E : ℝ)) =
        fun y : M => (τ * (g.inner y (gradientFun (I := I) g f y)
            (gradientFun (I := I) g f y) + S.scalar (t₀ - τ) y) + f y) -
          (Module.finrank ℝ E : ℝ) := by
      funext y; rfl
    have h12 : Integrable (fun y : M =>
        τ * (g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
          S.scalar (t₀ - τ) y) + f y) ν := h1.add h2
    rw [hcongr, integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hN_val : pointedNashEntropy (I := I) S K x₀ t₀ τ =
      (∫ y, f y ∂ν) - (Module.finrank ℝ E : ℝ) / 2 :=
    pointedNashEntropy_eq_integral_conjHeatKernelMeasure S K x₀ t₀ hτ hτ_kpos
  have hgrad_nonneg : ∀ y : M, 0 ≤ g.inner y (gradientFun (I := I) g f y)
      (gradientFun (I := I) g f y) := fun y => by
    by_cases hz : gradientFun (I := I) g f y = 0
    · rw [hz]; simp
    · exact (g.pos y _ hz).le
  have hR_int : Rmin ≤ ∫ y, (g.inner y (gradientFun (I := I) g f y)
      (gradientFun (I := I) g f y) + S.scalar (t₀ - τ) y) ∂ν := by
    have hconst : Rmin = ∫ _y, Rmin ∂ν := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hconst]
    exact integral_mono (hint_nu _ continuous_const) (hint_nu _ (hgrad_cont.add hR_cont))
      (fun y => by linarith [hgrad_nonneg y, hR y])
  have hmul : τ * Rmin ≤ τ * ∫ y, (g.inner y (gradientFun (I := I) g f y)
      (gradientFun (I := I) g f y) + S.scalar (t₀ - τ) y) ∂ν :=
    mul_le_mul_of_nonneg_left hR_int hτ.le
  rw [hW_split, hN_val]
  rw [le_div_iff₀ hτ]
  have hgoal : (-(Module.finrank ℝ E : ℝ) / (2 * τ) + Rmin) * τ =
      -((Module.finrank ℝ E : ℝ) / 2) + τ * Rmin := by
    field_simp [hτ.ne']
  have hgoal' : (-((Module.finrank ℝ E : ℝ) / (2 * τ)) + Rmin) * τ =
      -((Module.finrank ℝ E : ℝ) / 2) + τ * Rmin := by
    field_simp [hτ.ne']
  rw [hgoal']
  linarith

/- ODE scalar curvature lower bound along `[t₀ - τ₂, t₀ - τ₁]` for any `Rmin : ℝ` (positive,
zero, or negative) whenever `0 < 1 - (2/n) * Rmin * (τ₂ - τ₁)`. -/
omit [SigmaCompactSpace M] in
private lemma scalar_ge_barrier_of_lower
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ τ₁ τ₂ Rmin : ℝ} (ht₀ : t₀ ∈ D.carrier)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂)
    (hmem₁ : t₀ - τ₁ ∈ D.carrier) (hmem₂ : t₀ - τ₂ ∈ D.carrier)
    (hn : 0 < Module.finrank ℝ E)
    (hRinit : ∀ y : M, Rmin ≤ S.scalar (t₀ - τ₂) y)
    (hdom : 0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁)) :
    ∀ τ ∈ Set.Icc τ₁ τ₂, ∀ y : M,
      Rmin / (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ)) ≤ S.scalar (t₀ - τ) y := by
  classical
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  let s₀ : ℝ := t₀ - τ₂
  let T : ℝ := τ₂ - τ₁
  have hT : 0 < T := sub_pos.mpr hτ₁₂
  let S' := S.timeShift s₀
  have hS' : IsSolutionOn (I := I) S' := isSolutionOn_timeShift (I := I) hS s₀
  have hslab : Set.Icc 0 T ⊆ (D.timeShift s₀).carrier := by
    intro t ht
    change t + s₀ ∈ D.carrier
    refine hD.ordConnected.out hmem₂ hmem₁ ⟨?_, ?_⟩
    · dsimp only [s₀]; linarith [ht.1]
    · dsimp only [s₀, T] at ht ⊢; linarith [ht.2]
  have hregular : ∀ t ∈ Set.Icc 0 T, 0 < t → t ∈ (D.timeShift s₀).regular := by
    intro t ht ht0
    change t + s₀ ∈ D.regular
    rw [hD.regular_eq]
    refine interior_mono (hD.ordConnected.out hmem₂ ht₀) ?_
    rw [interior_Icc]
    refine ⟨?_, ?_⟩
    · dsimp only [s₀]; linarith
    · dsimp only [s₀, T] at ht ⊢; linarith [ht.2, hτ₁]
  have hden : ∀ t ∈ Set.Icc 0 T, 0 < 1 - (2 / n) * Rmin * t := by
    intro t ht
    by_cases hR0 : 0 ≤ (2 / n) * Rmin
    · have hmul : (2 / n) * Rmin * t ≤ (2 / n) * Rmin * T :=
        mul_le_mul_of_nonneg_left ht.2 hR0
      linarith [hdom]
    · have hmul : (2 / n) * Rmin * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hR0) ht.1
      linarith
  have hcont_scalar : ContinuousOn (fun p : ℝ × M => S'.scalar p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) :=
    hS'.scalarCont.mono (Set.prod_mono hslab Set.Subset.rfl)
  have hcont_barrier : ContinuousOn (scalarLowerBarrier n Rmin) (Set.Icc 0 T) := by
    have hden_cont : ContinuousOn (fun t : ℝ => 1 - (2 / n) * Rmin * t) (Set.Icc 0 T) := by
      fun_prop
    exact (continuousOn_const (c := Rmin)).div hden_cont (fun t ht => (hden t ht).ne')
  obtain ⟨K, hK⟩ := exists_scalarLowerReaction_lipschitzOn_valueSet n T S'.scalar
    (scalarLowerBarrier n Rmin)
    (DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet_isCompact
      (M := M) T S'.scalar (scalarLowerBarrier n Rmin) hcont_scalar hcont_barrier)
  have hsm := smoothOfSolution (I := I) (M := M) S' hS'
  have hreg := scalarRegularityOfSmooth (I := I) (M := M) S' hsm (flowG (I := I) S')
    T n Rmin K hslab (fun _ _ => rfl) (fun t ht => (hden t ht).ne')
  have hevol : ScalarEvolutionEquationOn (D := D.timeShift s₀) S'.scalar
      (fun t y => laplacianAt (I := I) (flowG (I := I) S') t (S'.scalar t) y)
      (ricciNorm (I := I) S') := by
    intro t y
    simpa only [ricciNorm] using
      hsm.scalarEvolution (flowG (I := I) S') (fun _ => rfl) (fun _ => rfl) t y
  have hlap : ScalarLaplacianRealizesHeatOperatorOn (I := I) (flowG (I := I) S') T S'.scalar
      (fun t y => laplacianAt (I := I) (flowG (I := I) S') t (S'.scalar t) y) :=
    ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt (I := I) (M := M) (fun _ _ _ => rfl)
  have hricci : ∀ t ∈ Set.Icc 0 T, ∀ y : M,
      (1 / n) * S'.scalar t y ^ 2 ≤ ricciNorm (I := I) S' t y :=
    fun t _ y => by simpa only [n] using ricciNorm_ge_scalar_sq_div_finrank S' t y
  have hinit' : InitialScalarLowerBound (M := M) S'.scalar Rmin := fun y => by
    simpa only [S', SolutionOn.timeShift_scalar, zero_add, s₀] using hRinit y
  have hmain := scalar_curvature_lower_bound_of_scalarEvolution_of_regularity
    (I := I) (M := M) (D := D.timeShift s₀) (flowG (I := I) S')
    T n Rmin hT hn_pos.ne' S'.scalar
    (fun t y => laplacianAt (I := I) (flowG (I := I) S') t (S'.scalar t) y)
    (ricciNorm (I := I) S') K hslab hregular hden hreg hevol hlap hricci hinit' hK
  intro τ hτ y
  have hmem_t : τ₂ - τ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hτ.2, sub_le_sub_left hτ.1 τ₂⟩
  have hb := hmain (τ₂ - τ) hmem_t y
  have heq_sc : S'.scalar (τ₂ - τ) y = S.scalar (t₀ - τ) y := by
    simp only [S', SolutionOn.timeShift_scalar, s₀]
    congr 1; ring
  rw [heq_sc] at hb
  exact hb

/-- **Lower comparison in (5.7) (unconditional)**: for `0 < τ₁ ≤ τ₂` with `R ≥ Rmin` on
`[t₀ - τ₂, t₀ - τ₁]` and `0 < 1 - (2/n) Rmin (τ₂ - τ₁)`,
`N(τ₁) - (n/2) log((τ₂/τ₁)(1 - (2/n) Rmin (τ₂ - τ₁))) ≤ N(τ₂)`. -/
theorem pointedNashEntropy_lower_comparison
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    (hn : 0 < Module.finrank ℝ E)
    (hpot : ∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    {Rmin τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hmem₁ : t₀ - τ₁ ∈ D.carrier) (hmem₂ : t₀ - τ₂ ∈ D.carrier)
    (hR : ∀ u ∈ D.carrier, t₀ - τ₂ ≤ u → u ≤ t₀ - τ₁ → ∀ y : M, Rmin ≤ S.scalar u y)
    (hdom : 0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁)) :
    pointedNashEntropy (I := I) S K x₀ t₀ τ₁ -
        (Module.finrank ℝ E : ℝ) / 2 *
          Real.log (τ₂ / τ₁ * (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁))) ≤
      pointedNashEntropy (I := I) S K x₀ t₀ τ₂ := by
  rcases eq_or_lt_of_le hτ₁₂ with rfl | hlt
  · simp [div_self hτ₁.ne']
  have hbar := scalar_ge_barrier_of_lower hD S hS ht₀ hτ₁ hlt hmem₁ hmem₂ hn
    (hR (t₀ - τ₂) hmem₂ le_rfl (by linarith)) hdom
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  let B : ℝ → ℝ := fun τ =>
    -(n / 2) * Real.log τ + (n / 2) * Real.log (1 - (2 / n) * Rmin * (τ₂ - τ))
  have hden_pos : ∀ τ ∈ Set.Icc τ₁ τ₂, 0 < 1 - (2 / n) * Rmin * (τ₂ - τ) := by
    intro τ hτ
    by_cases hR0 : 0 ≤ (2 / n) * Rmin
    · have : (2 / n) * Rmin * (τ₂ - τ) ≤ (2 / n) * Rmin * (τ₂ - τ₁) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hτ.1 τ₂) hR0
      linarith [hdom]
    · have : (2 / n) * Rmin * (τ₂ - τ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hR0) (sub_nonneg.mpr hτ.2)
      linarith
  have hsub_carrier : Set.Icc τ₁ τ₂ ⊆ {τ' : ℝ | 0 < τ' ∧ t₀ - τ' ∈ D.carrier} := by
    intro τ hτ
    exact ⟨lt_of_lt_of_le hτ₁ hτ.1,
      hD.ordConnected.out hmem₂ hmem₁ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
  have hN_cont : ContinuousOn (fun τ : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ)
      (Set.Icc τ₁ τ₂) :=
    pointedNashEntropy_continuousOn_Icc hD S hS K hsm hpos x₀ ht₀ hτ₁ hsub_carrier
  have hB_cont : ContinuousOn B (Set.Icc τ₁ τ₂) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul (Real.continuousOn_log.mono fun τ hτ =>
        (lt_of_lt_of_le hτ₁ hτ.1).ne')
    · refine continuousOn_const.mul (Real.continuousOn_log.comp ?_ fun τ hτ =>
        (hden_pos τ hτ).ne')
      fun_prop
  have hB_deriv : ∀ τ ∈ Set.Ioo τ₁ τ₂,
      HasDerivAt B (-(n / (2 * τ)) + Rmin / (1 - (2 / n) * Rmin * (τ₂ - τ))) τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_trans hτ₁ hτ.1
    have hd1 : HasDerivAt (fun r : ℝ => -(n / 2) * Real.log r) (-(n / 2) * τ⁻¹) τ :=
      (Real.hasDerivAt_log hτ_pos.ne').const_mul (-(n / 2))
    have hlin : HasDerivAt (fun r : ℝ => 1 - (2 / n) * Rmin * (τ₂ - r)) ((2 / n) * Rmin) τ := by
      have h1 : HasDerivAt (fun r : ℝ => τ₂ - r) (-1) τ := (hasDerivAt_id τ).const_sub τ₂
      have h2 := (h1.const_mul ((2 / n) * Rmin)).const_sub 1
      refine h2.congr_deriv ?_
      ring
    have hd2 : HasDerivAt
        (fun r : ℝ => (n / 2) * Real.log (1 - (2 / n) * Rmin * (τ₂ - r)))
        ((n / 2) * ((2 / n) * Rmin / (1 - (2 / n) * Rmin * (τ₂ - τ)))) τ :=
      (hlin.log (hden_pos τ ⟨hτ.1.le, hτ.2.le⟩).ne').const_mul (n / 2)
    refine (hd1.add hd2).congr_deriv ?_
    have hdp : 1 - (2 / n) * Rmin * (τ₂ - τ) ≠ 0 :=
      (hden_pos τ ⟨hτ.1.le, hτ.2.le⟩).ne'
    field_simp [hτ_pos.ne', hn_pos.ne', hdp]
  have hdiff_reg : ∀ τ ∈ Set.Ioo τ₁ τ₂, t₀ - τ ∈ D.regular := by
    intro τ hτ
    rw [hD.regular_eq]
    refine interior_mono (hD.ordConnected.out hmem₂ hmem₁) ?_
    rw [interior_Icc]
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmono : MonotoneOn (fun τ : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ - B τ)
      (Set.Icc τ₁ τ₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc τ₁ τ₂) (hN_cont.sub hB_cont) ?_ ?_
    · rw [interior_Icc]
      intro τ hτ
      have hN_d := (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
        x₀ ht₀ (lt_trans hτ₁ hτ.1) (hdiff_reg τ hτ)).2
      exact (hN_d.sub (hB_deriv τ hτ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      have hτ_pos : 0 < τ := lt_trans hτ₁ hτ.1
      have hreg_τ : t₀ - τ ∈ D.regular := hdiff_reg τ hτ
      have hmem_τ : t₀ - τ ∈ D.carrier := D.regular_subset hreg_τ
      have hN_d := (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
        x₀ ht₀ hτ_pos hreg_τ).2
      have hge := pointedNashEntropy_deriv_ge_of_scalar_ge S K hK hpos hmass x₀ ht₀ hτ_pos hmem_τ
        (hpot τ hτ_pos hmem_τ) (hbar τ ⟨hτ.1.le, hτ.2.le⟩)
      have hsub_d : HasDerivAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ' - B τ')
          ((pointedWEntropy (I := I) S K x₀ t₀ τ - pointedNashEntropy (I := I) S K x₀ t₀ τ) / τ -
            (-(n / (2 * τ)) + Rmin / (1 - 2 / n * Rmin * (τ₂ - τ)))) τ :=
        hN_d.sub (hB_deriv τ hτ)
      rw [hsub_d.deriv]
      linarith [hge]
  have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hBdiff : B τ₂ - B τ₁ =
      -(n / 2) * Real.log (τ₂ / τ₁ * (1 - (2 / n) * Rmin * (τ₂ - τ₁))) := by
    dsimp only [B]
    have hlog_div : Real.log τ₂ - Real.log τ₁ = Real.log (τ₂ / τ₁) :=
      (Real.log_div (lt_trans hτ₁ hlt).ne' hτ₁.ne').symm
    have hlog_mul : Real.log (τ₂ / τ₁) + Real.log (1 - (2 / n) * Rmin * (τ₂ - τ₁)) =
        Real.log (τ₂ / τ₁ * (1 - (2 / n) * Rmin * (τ₂ - τ₁))) :=
      (Real.log_mul (div_pos (lt_trans hτ₁ hlt) hτ₁).ne' hdom.ne').symm
    simp only [sub_self, mul_zero, sub_zero, Real.log_one]
    linear_combination (-(n / 2)) * hlog_div + (-(n / 2)) * hlog_mul
  linarith [hle, hBdiff]

/-- **Deducing `W(τ) ≤ N(τ) ≤ 0` and `dN/dτ ≤ 0` from `lim_{τ → 0⁺} N(τ) = 0`**:
since `d(τ N)/dτ = W` and `W` is antitone on `(0, τ]`, the Mean Value Theorem on `[ε, τ]` gives
`W(τ) ≤ (τ N(τ) - ε N(ε)) / (τ - ε) → N(τ)` as `ε → 0⁺`.  Thus `N' = (W - N)/τ ≤ 0`, so `N` is
antitone on `(0, τ]`, hence `N(τ) ≤ lim_{ε → 0⁺} N(ε) = 0`, and `W(τ) ≤ N(τ) ≤ 0`. -/
theorem pointedWEntropy_le_zero_of_tendsto_zero
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    (hpot : ∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    (hlim0 : Tendsto (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ') (𝓝[>] 0) (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) (hreg : t₀ - τ ∈ D.regular) :
    pointedWEntropy (I := I) S K x₀ t₀ τ ≤ pointedNashEntropy (I := I) S K x₀ t₀ τ ∧
    pointedNashEntropy (I := I) S K x₀ t₀ τ ≤ 0 ∧
    pointedWEntropy (I := I) S K x₀ t₀ τ ≤ 0 := by
  have hIoc_reg : ∀ r ∈ Set.Ioc 0 τ, 0 < r ∧ t₀ - r ∈ D.regular := by
    intro r hr
    refine ⟨hr.1, ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hrτ
    · exact hreg
    · rw [hD.regular_eq]
      refine interior_mono (hD.ordConnected.out (D.regular_subset hreg) ht₀) ?_
      rw [interior_Icc]
      exact ⟨by linarith, by linarith [hr.1]⟩
  have hW_anti : AntitoneOn (fun r : ℝ => pointedWEntropy (I := I) S K x₀ t₀ r) (Set.Ioc 0 τ) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hsub_ab : Set.Icc a b ⊆ Set.Ioc 0 τ := fun r hr =>
      ⟨lt_of_lt_of_le ha.1 hr.1, hr.2.trans hb.2⟩
    have hW_cont :
        ContinuousOn (fun r : ℝ => pointedWEntropy (I := I) S K x₀ t₀ r) (Set.Icc a b) := by
      intro r hr
      have hm := hIoc_reg r (hsub_ab hr)
      have hfd := (pointedWEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass x₀ ht₀
        hm.1 hm.2 (hpot r hm.1 (D.regular_subset hm.2))).1
      exact hfd.continuousAt.continuousWithinAt
    have hW_diff : DifferentiableOn ℝ (fun r : ℝ => pointedWEntropy (I := I) S K x₀ t₀ r)
        (interior (Set.Icc a b)) := by
      intro r hr
      have hm := hIoc_reg r (hsub_ab (interior_subset hr))
      have hfd := (pointedWEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass x₀ ht₀
        hm.1 hm.2 (hpot r hm.1 (D.regular_subset hm.2))).1
      exact hfd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hW_cont hW_diff (fun r hr => ?_)
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hm := hIoc_reg r (hsub_ab (interior_subset hr))
    have hd := pointedWEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass x₀ ht₀
      hm.1 hm.2 (hpot r hm.1 (D.regular_subset hm.2))
    rw [hd.1.deriv]
    exact hd.2.1
  have hW_le_N : ∀ r ∈ Set.Ioc 0 τ,
      pointedWEntropy (I := I) S K x₀ t₀ r ≤ pointedNashEntropy (I := I) S K x₀ t₀ r := by
    intro r hr
    let g : ℝ → ℝ := fun s => s * pointedNashEntropy (I := I) S K x₀ t₀ s
    have hIoc_r : Set.Ioc 0 r ⊆ Set.Ioc 0 τ := fun s hs => ⟨hs.1, hs.2.trans hr.2⟩
    have hg_slope : ∀ ε ∈ Set.Ioo 0 r,
        pointedWEntropy (I := I) S K x₀ t₀ r ≤ (g r - g ε) / (r - ε) := by
      intro ε hε
      have hsub_εr : Set.Icc ε r ⊆ Set.Ioc 0 τ := fun s hs =>
        ⟨lt_of_lt_of_le hε.1 hs.1, hs.2.trans hr.2⟩
      have hg_cont : ContinuousOn g (Set.Icc ε r) := fun s hs => by
        have hm := hIoc_reg s (hsub_εr hs)
        exact (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
          x₀ ht₀ hm.1 hm.2).1.continuousAt.continuousWithinAt
      have hg_deriv : ∀ s ∈ Set.Ioo ε r,
          HasDerivAt g (pointedWEntropy (I := I) S K x₀ t₀ s) s := fun s hs => by
        have hm := hIoc_reg s (hsub_εr ⟨hs.1.le, hs.2.le⟩)
        exact (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
          x₀ ht₀ hm.1 hm.2).1
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s => pointedWEntropy (I := I) S K x₀ t₀ s) hε.2 hg_cont hg_deriv
      rw [← hslope]
      exact hW_anti (hIoc_r ⟨lt_trans hε.1 hξ.1, hξ.2.le⟩) hr hξ.2.le
    have htend : Tendsto (fun ε : ℝ => (g r - g ε) / (r - ε)) (𝓝[>] 0)
        (𝓝 (pointedNashEntropy (I := I) S K x₀ t₀ r)) := by
      have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        simpa [g, zero_mul] using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hlim0
      have hnum : Tendsto (fun ε : ℝ => g r - g ε) (𝓝[>] 0) (𝓝 (g r - 0)) :=
        tendsto_const_nhds.sub hg0
      have hden : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
      have hdiv := hnum.div hden (by simpa using hr.1.ne')
      have hval : (g r - 0) / (r - 0) = pointedNashEntropy (I := I) S K x₀ t₀ r := by
        dsimp only [g]
        field_simp [hr.1.ne']
        ring
      rwa [hval] at hdiv
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        pointedWEntropy (I := I) S K x₀ t₀ r ≤ (g r - g ε) / (r - ε) := by
      filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
      exact hg_slope ε hε
    exact ge_of_tendsto htend hev
  have hN_anti :
      AntitoneOn (fun r : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ r) (Set.Ioc 0 τ) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hsub_ab : Set.Icc a b ⊆ Set.Ioc 0 τ := fun r hr =>
      ⟨lt_of_lt_of_le ha.1 hr.1, hr.2.trans hb.2⟩
    have hN_cont : ContinuousOn (fun r : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ r)
        (Set.Icc a b) :=
      pointedNashEntropy_continuousOn_Icc hD S hS K hsm hpos x₀ ht₀ ha.1
        (fun r hr => ⟨(hsub_ab hr).1, D.regular_subset (hIoc_reg r (hsub_ab hr)).2⟩)
    have hN_diff : DifferentiableOn ℝ (fun r : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ r)
        (interior (Set.Icc a b)) := by
      intro r hr
      have hm := hIoc_reg r (hsub_ab (interior_subset hr))
      exact (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
        x₀ ht₀ hm.1 hm.2).2.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hN_cont hN_diff (fun r hr => ?_)
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hr_sub := hsub_ab (interior_subset hr)
    have hm := hIoc_reg r hr_sub
    have hd := (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
      x₀ ht₀ hm.1 hm.2).2
    rw [hd.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hW_le_N r hr_sub)) hm.1.le
  have hN_le0 : pointedNashEntropy (I := I) S K x₀ t₀ τ ≤ 0 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        pointedNashEntropy (I := I) S K x₀ t₀ τ ≤ pointedNashEntropy (I := I) S K x₀ t₀ ε := by
      filter_upwards [Ioo_mem_nhdsGT hτ] with ε hε
      exact hN_anti ⟨hε.1, hε.2.le⟩ ⟨hτ, le_rfl⟩ hε.2.le
    exact ge_of_tendsto hlim0 hev
  have hW_τ := hW_le_N τ ⟨hτ, le_rfl⟩
  exact ⟨hW_τ, hN_le0, hW_τ.trans hN_le0⟩

/-- **Upper comparison in (5.7) from `lim_{τ → 0⁺} N(τ) = 0`**: `N(τ₂) ≤ N(τ₁)` for
`0 < τ₁ ≤ τ₂` with `t₀ - τ₁, t₀ - τ₂ ∈ D.carrier`. -/
theorem pointedNashEntropy_antitone_of_tendsto_zero
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier)
    (hpot : ∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    (hlim0 : Tendsto (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ') (𝓝[>] 0) (𝓝 0))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hmem₁ : t₀ - τ₁ ∈ D.carrier) (hmem₂ : t₀ - τ₂ ∈ D.carrier) :
    pointedNashEntropy (I := I) S K x₀ t₀ τ₂ ≤ pointedNashEntropy (I := I) S K x₀ t₀ τ₁ := by
  rcases eq_or_lt_of_le hτ₁₂ with rfl | hlt
  · exact le_rfl
  have hsub_carrier : Set.Icc τ₁ τ₂ ⊆ {τ' : ℝ | 0 < τ' ∧ t₀ - τ' ∈ D.carrier} := fun τ hτ =>
    ⟨lt_of_lt_of_le hτ₁ hτ.1,
      hD.ordConnected.out hmem₂ hmem₁ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
  have hN_cont : ContinuousOn (fun τ : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ)
      (Set.Icc τ₁ τ₂) :=
    pointedNashEntropy_continuousOn_Icc hD S hS K hsm hpos x₀ ht₀ hτ₁ hsub_carrier
  have hdiff_reg : ∀ τ ∈ Set.Ioo τ₁ τ₂, t₀ - τ ∈ D.regular := by
    intro τ hτ
    rw [hD.regular_eq]
    refine interior_mono (hD.ordConnected.out hmem₂ hmem₁) ?_
    rw [interior_Icc]
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hN_diff : DifferentiableOn ℝ (fun τ : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ)
      (interior (Set.Icc τ₁ τ₂)) := by
    rw [interior_Icc]
    intro τ hτ
    exact (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
      x₀ ht₀ (lt_trans hτ₁ hτ.1) (hdiff_reg τ hτ)).2.differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc τ₁ τ₂) hN_cont hN_diff (fun τ hτ => ?_)
    ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  rw [interior_Icc] at hτ
  have hτpos : 0 < τ := lt_trans hτ₁ hτ.1
  have hreg_τ : t₀ - τ ∈ D.regular := hdiff_reg τ hτ
  have hd := (tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
    x₀ ht₀ hτpos hreg_τ).2
  have hle := pointedWEntropy_le_zero_of_tendsto_zero hD S hS K hK hsm hpos hmass x₀ ht₀
    hpot hlim0 hτpos hreg_τ
  rw [hd.deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle.1) hτpos.le

end BoundsBoundaryless

/-! ## Boundaryless lift transfer and main Proposition 5.2 theorem -/

section PullbackAndMain

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

local instance instMeasurableSpaceBamProp52Main : MeasurableSpace M := borel M
local instance instBorelSpaceBamProp52Main : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma hessianSec_pullbackCross_52
    {L : Type u} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [IsManifold 𝓘(ℝ, E) 1 L] [T2Space L]
    (g : SmoothRiemannianMetric I M) (Φ : L ≃ₘ⟮𝓘(ℝ, E), I⟯ M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (z : L) (slots : Fin 2 → TangentSpace 𝓘(ℝ, E) z) :
    hessianSec (I := 𝓘(ℝ, E))
        (metricCov (I := 𝓘(ℝ, E)) (Diffeomorph.pullbackMetricCross (I := 𝓘(ℝ, E)) (J := I) g Φ))
        (metricCov_smooth (I := 𝓘(ℝ, E)) _)
        (f ∘ (Φ : L → M)) (hf.comp Φ.contMDiff) z slots =
      hessianSec (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g)
        f hf (Φ z) (fun q : Fin 2 => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) := by
  let gΦ := Diffeomorph.pullbackMetricCross (I := 𝓘(ℝ, E)) (J := I) g Φ
  have hslots : slots = vec2 (I := 𝓘(ℝ, E)) (slots 0) (slots 1) := by
    funext q; fin_cases q <;> rfl
  have hslotsΦ :
      (fun q : Fin 2 => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) =
        vec2 (I := I) (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 0))
          (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 1)) := by
    funext q; fin_cases q <;> rfl
  conv_lhs => rw [hslots]
  conv_rhs => rw [hslotsΦ]
  rw [hessSec_inner_cov (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gΦ)
    (metricCov_smooth (I := 𝓘(ℝ, E)) gΦ) gΦ
    (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := 𝓘(ℝ, E)) gΦ)
    (f ∘ (Φ : L → M)) (hf.comp Φ.contMDiff) z (slots 0) (slots 1)]
  rw [hessSec_inner_cov (I := I) (metricCov (I := I) g) (metricCov_smooth (I := I) g) g
    (by simpa [metricCov] using leviCivitaConnection_isMetricCompatible (I := I) g)
    f hf (Φ z) (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 0))
    (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 1))]
  let Y : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : L → Type _) :=
    ⟨fun y => gradientFun (I := 𝓘(ℝ, E)) gΦ (f ∘ (Φ : L → M)) y,
      DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
        (I := 𝓘(ℝ, E)) gΦ (hf.comp Φ.contMDiff)⟩
  let Z : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun q => gradientFun (I := I) g f q,
      DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiff_total
        (I := I) g hf⟩
  have hpush :
      (fun q : M => pushFwdSectionCross (I := 𝓘(ℝ, E)) (J := I) Φ Y q) = fun q : M => Z q := by
    funext q
    rw [show q = Φ (Φ.symm q) from (Φ.apply_symm_apply q).symm,
      pushFwdSectionCross_apply_at_image]
    have hgrad := gradientFun_pullbackCross (I := 𝓘(ℝ, E)) (J := I) g Φ f (Φ.symm q)
      (hf.mdifferentiableAt (by simp))
    have hY : Y (Φ.symm q) =
        (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm q)).symm
          (Z (Φ (Φ.symm q))) := hgrad
    rw [hY, ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm q)).apply_symm_apply _
  change gΦ.inner z ((metricCov (I := 𝓘(ℝ, E)) gΦ (fun y => Y y) z) (slots 0)) (slots 1) =
    g.inner (Φ z) ((metricCov (I := I) g (fun q => Z q) (Φ z))
      (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 0))) (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 1))
  rw [Diffeomorph.pullbackMetricCross_inner,
    metricCov_pullbackCross (I := 𝓘(ℝ, E)) (J := I) g Φ Y z, hpush]

omit [BoundarylessManifold I M] in
private lemma bamProp5_2_boundaryless_pointwise [I.Boundaryless] [ConnectedSpace M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) {t₀ : ℝ} (ht₀ : t₀ ∈ D.carrier) (hn : 0 < Module.finrank ℝ E)
    (hpot : ∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    (hlim_within : ContinuousWithinAt
      (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
      {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} 0) :
    (pointedNashEntropy (I := I) S K x₀ t₀ 0 = 0) ∧
    (∀ (τ : ℝ), 0 ≤ τ → t₀ - τ ∈ D.carrier →
      ContinuousWithinAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
        {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} τ) ∧
    (∀ (Rmin : ℝ),
      (∀ τ : ℝ, 0 < τ → t₀ - τ ∈ D.carrier →
        ∀ y : M, Rmin ≤ S.scalar (t₀ - τ) y) →
      (∀ (τ : ℝ), ∀ (hτ : 0 < τ), ∀ (hreg : t₀ - τ ∈ D.regular),
        have hmem : t₀ - τ ∈ D.carrier := D.regular_subset hreg
        (pointedNashEntropy (I := I) S K x₀ t₀ 0 = 0) ∧
        HasDerivAt (fun τ' : ℝ => τ' * pointedNashEntropy (I := I) S K x₀ t₀ τ')
          (pointedWEntropy (I := I) S K x₀ t₀ τ) τ ∧
        pointedWEntropy (I := I) S K x₀ t₀ τ ≤ 0 ∧
        HasDerivAt
          (fun τ' : ℝ =>
            deriv (fun τ'' : ℝ => τ'' * pointedNashEntropy (I := I) S K x₀ t₀ τ'') τ')
          (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ
              (hpot τ hτ hmem) y
            ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) τ ∧
        (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ
            (hpot τ hτ hmem) y
          ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) ≤ 0 ∧
        (∃ dN : ℝ,
          HasDerivAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ') dN τ ∧
          -((Module.finrank ℝ E : ℝ) / (2 * τ)) + Rmin ≤ dN ∧ dN ≤ 0)) ∧
      (∀ (τ₁ τ₂ : ℝ), 0 < τ₁ → τ₁ ≤ τ₂ →
        t₀ - τ₁ ∈ D.carrier → t₀ - τ₂ ∈ D.carrier →
        (∀ u : ℝ, u ∈ D.carrier → t₀ - τ₂ ≤ u → u ≤ t₀ - τ₁ →
          ∀ y : M, Rmin ≤ S.scalar u y) →
        0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁) →
        pointedNashEntropy (I := I) S K x₀ t₀ τ₁ -
            (Module.finrank ℝ E : ℝ) / 2 *
              Real.log (τ₂ / τ₁ *
                (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁))) ≤
          pointedNashEntropy (I := I) S K x₀ t₀ τ₂ ∧
        pointedNashEntropy (I := I) S K x₀ t₀ τ₂ ≤
          pointedNashEntropy (I := I) S K x₀ t₀ τ₁)) := by
  refine ⟨pointedNashEntropy_zero S K x₀ t₀, ?_, ?_⟩
  · intro τ hτ hmem
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact hlim_within
    · exact pointedNashEntropy_continuousWithinAt_pos hD S hS K hsm hpos x₀ ht₀ hτ_pos hmem
  · intro Rmin hR
    refine ⟨?_, ?_⟩
    · intro τ hτ hreg
      have hmem : t₀ - τ ∈ D.carrier := D.regular_subset hreg
      have hsub_nhds : Tendsto (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
          (𝓝[>] 0) (𝓝 0) := by
        have hIoc_sub : Set.Ioc 0 τ ⊆ {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} := by
          intro r hr
          exact ⟨hr.1.le, hD.ordConnected.out hmem ht₀ ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
        have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[{τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier}] 0 :=
          nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioc_mem_nhdsGT hτ) hIoc_sub)
        simpa only [pointedNashEntropy_zero] using hlim_within.mono_left hmono
      have hd12 := tau_mul_pointedNashEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
        x₀ ht₀ hτ hreg
      have hd55 := pointedWEntropy_hasDerivAt_boundaryless S hS K hK hsm hpos hmass
        x₀ ht₀ hτ hreg (hpot τ hτ hmem)
      have hW0 := pointedWEntropy_le_zero_of_tendsto_zero hD S hS K hK hsm hpos hmass
        x₀ ht₀ hpot hsub_nhds hτ hreg
      have hge := pointedNashEntropy_deriv_ge_of_scalar_ge S K hK hpos hmass x₀ ht₀ hτ hmem
        (hpot τ hτ hmem) (hR τ hτ hmem)
      refine ⟨pointedNashEntropy_zero S K x₀ t₀, hd12.1, hW0.2.2, hd55.2.2, hd55.2.1,
        (pointedWEntropy (I := I) S K x₀ t₀ τ - pointedNashEntropy (I := I) S K x₀ t₀ τ) / τ,
        hd12.2, hge, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hW0.1) hτ.le⟩
    · intro τ₁ τ₂ hτ₁ hτ₁₂ hmem₁ hmem₂ hR' hdom
      have hsub_nhds : Tendsto (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
          (𝓝[>] 0) (𝓝 0) := by
        have hIoc_sub : Set.Ioc 0 τ₁ ⊆ {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} := by
          intro r hr
          exact ⟨hr.1.le, hD.ordConnected.out hmem₁ ht₀ ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
        have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[{τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier}] 0 :=
          nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioc_mem_nhdsGT hτ₁) hIoc_sub)
        simpa only [pointedNashEntropy_zero] using hlim_within.mono_left hmono
      exact ⟨pointedNashEntropy_lower_comparison hD S hS K hK hsm hpos hmass x₀ ht₀ hn hpot
          hτ₁ hτ₁₂ hmem₁ hmem₂ hR' hdom,
        pointedNashEntropy_antitone_of_tendsto_zero hD S hS K hK hsm hpos hmass x₀ ht₀ hpot
          hsub_nhds hτ₁ hτ₁₂ hmem₁ hmem₂⟩

/-- **Bamler's Proposition 5.2** (arXiv:2008.07093v3, `HK08-arxiv-3.tex`, line 987, label
`Prop_NN_basic_properties`), proved from the isolated `τ → 0⁺` limit `PointedNashEntropyZeroLimit`
with zero axioms beyond `[propext, Classical.choice, Quot.sound]`. -/
theorem bamEntropy_prop5_2_of_zeroLimit [ConnectedSpace M]
    (h0 : PointedNashEntropyZeroLimit (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyProp5_2Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x₀ t₀ ht₀ hn hpot
  let L := BoundarylessLift I M
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let _ : IsManifold 𝓘(ℝ, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : BoundarylessManifold 𝓘(ℝ, E) L := inferInstance
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let S' : SolutionOn (I := 𝓘(ℝ, E)) (M := L) D := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(ℝ, E)) S' := IsSolutionOn.pullback S hS Φ
  let K' : L → ℝ → L → ℝ → ℝ := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(ℝ, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(ℝ, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  have hpos' : IsHeatKernelPositive D K' := fun x t ht y s hs hst =>
    hpos (Φ x) t ht (Φ y) s hs hst
  have hmass' : IsHeatKernelUnitMass (I := 𝓘(ℝ, E)) S' K' := by
    intro x t ht s hs hst
    have hmeas_eq := riemannianVolumeMeasure_pullback_cross (S.base.metric s) Φ
    have hKcont : Continuous (fun y : L => K' x t y s) :=
      ((hK.sliceSmooth_right (Φ x) t ht s hs hst).continuous).comp Φ.continuous
    change (∫ y, K' x t y s
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L)
        (Diffeomorph.pullbackMetricCross (S.base.metric s) Φ)) = 1
    rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hKcont.aestronglyMeasurable]
    simpa only [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using
      hmass (Φ x) t ht s hs hst
  have hpot_eq (τ : ℝ) :
      conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ =
      (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ) ∘ (Φ : L → M) := by
    funext z
    simp only [conjHeatKernelPotentialFamily, conjHeatKernelPotential, perelmanPotential,
      Function.comp_apply, K', liftHeatKernel, Diffeomorph.apply_symm_apply]
  have hpot' : ∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ) := by
    intro τ hτ hmem
    rw [hpot_eq τ]
    exact (hpot τ hτ hmem).comp Φ.contMDiff
  have hN_eq_mem : ∀ {τ : ℝ}, 0 ≤ τ → t₀ - τ ∈ D.carrier →
      pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ =
      pointedNashEntropy (I := I) S K x₀ t₀ τ := by
    intro τ hτ hmem
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · simp [pointedNashEntropy]
    · have hKp : ∀ y : M, 0 < K x₀ t₀ y (t₀ - τ) := fun y =>
        hpos x₀ t₀ ht₀ y (t₀ - τ) hmem (sub_lt_self t₀ hτpos)
      have hKp' : ∀ y : L, 0 < K' (Φ.symm x₀) t₀ y (t₀ - τ) := fun y => by
        simpa [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using hKp (Φ y)
      rw [pointedNashEntropy_eq_integral_conjHeatKernelMeasure S' K' (Φ.symm x₀) t₀ hτpos hKp',
        pointedNashEntropy_eq_integral_conjHeatKernelMeasure S K x₀ t₀ hτpos hKp]
      have hKc : Continuous (fun y : M => K x₀ t₀ y (t₀ - τ)) :=
        (hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
      have hKc' : Continuous (fun y : L => K' (Φ.symm x₀) t₀ y (t₀ - τ)) :=
        (hK'.sliceSmooth_right (Φ.symm x₀) t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
      rw [integral_conjHeatKernelMeasure_of_lt S' K' (sub_lt_self t₀ hτpos) hKc'
          (fun y => (hKp' y).le),
        integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτpos) hKc
          (fun y => (hKp y).le)]
      have hmeas_eq := riemannianVolumeMeasure_pullback_cross (S.base.metric (t₀ - τ)) Φ
      have hfc' : Continuous (fun y : L =>
          conjHeatKernelPotential E K' (Φ.symm x₀) t₀ y (t₀ - τ) *
            K' (Φ.symm x₀) t₀ y (t₀ - τ)) :=
        (hpot' τ hτpos hmem).continuous.mul hKc'
      change (∫ y : L, conjHeatKernelPotential E K' (Φ.symm x₀) t₀ y (t₀ - τ) *
          K' (Φ.symm x₀) t₀ y (t₀ - τ)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L)
            (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ)) -
        (Module.finrank ℝ E : ℝ) / 2 = _
      rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hfc'.aestronglyMeasurable]
      have heq_f : (fun y : M =>
          conjHeatKernelPotential E K' (Φ.symm x₀) t₀ (Φ.symm y) (t₀ - τ) *
            K' (Φ.symm x₀) t₀ (Φ.symm y) (t₀ - τ)) =
          fun y : M => conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ) *
            K x₀ t₀ y (t₀ - τ) := by
        funext y
        simp only [conjHeatKernelPotential, perelmanPotential, K', liftHeatKernel,
          Diffeomorph.apply_symm_apply]
      rw [heq_f]
  have hW_eq_mem : ∀ {τ : ℝ}, 0 < τ → t₀ - τ ∈ D.carrier →
      pointedWEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ =
      pointedWEntropy (I := I) S K x₀ t₀ τ := by
    intro τ hτpos hmem
    have hKp : ∀ y : M, 0 < K x₀ t₀ y (t₀ - τ) := fun y =>
      hpos x₀ t₀ ht₀ y (t₀ - τ) hmem (sub_lt_self t₀ hτpos)
    have hKp' : ∀ y : L, 0 < K' (Φ.symm x₀) t₀ y (t₀ - τ) := fun y => by
      simpa [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using hKp (Φ y)
    have hKc : Continuous (fun y : M => K x₀ t₀ y (t₀ - τ)) :=
      (hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
    have hKc' : Continuous (fun y : L => K' (Φ.symm x₀) t₀ y (t₀ - τ)) :=
      (hK'.sliceSmooth_right (Φ.symm x₀) t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
    rw [pointedWEntropy, bamlerWFunctional_eq_bamler_integral,
      pointedWEntropy, bamlerWFunctional_eq_bamler_integral]
    have hm1 := perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
      (E := E) (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) (sub_lt_self t₀ hτpos) hKp'
    have hm2 := perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
      (E := E) (I := I) S K x₀ (sub_lt_self t₀ hτpos) hKp
    simp only [sub_sub_cancel] at hm1 hm2
    rw [hm1, hm2,
      integral_conjHeatKernelMeasure_of_lt S' K' (sub_lt_self t₀ hτpos) hKc'
        (fun y => (hKp' y).le),
      integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτpos) hKc
        (fun y => (hKp y).le)]
    have hmeas_eq := riemannianVolumeMeasure_pullback_cross (S.base.metric (t₀ - τ)) Φ
    have hgrad_pull : ∀ z : L,
        (S'.base.metric (t₀ - τ)).inner z
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z)
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z) =
          (S.base.metric (t₀ - τ)).inner (Φ z)
            (gradientFun (I := I) (S.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) (Φ z))
            (gradientFun (I := I) (S.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) (Φ z)) := by
      intro z
      have hfeq : (fun w : L => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) =
          (fun w : M => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) ∘ (Φ : L → M) :=
        hpot_eq τ
      rw [hfeq]
      have hpull := gradientFun_pullbackCross (S.base.metric (t₀ - τ)) Φ
        (fun w => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) z
        (((hpot τ hτpos hmem).contMDiffAt (x := Φ z)).mdifferentiableAt (by simp))
      change (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ).inner z
          (gradientFun (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ) _ z)
          (gradientFun (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ) _ z) = _
      rw [hpull, Diffeomorph.pullbackMetricCross_inner]
      have hcoe := Φ.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := z)
      have hmap : mfderiv 𝓘(ℝ, E) I (Φ : L → M) z
          ((Φ.mfderivToContinuousLinearEquiv (by simp) z).symm
            (gradientFun (I := I) (S.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) (Φ z))) =
          gradientFun (I := I) (S.base.metric (t₀ - τ))
            (fun w => conjHeatKernelPotential E K x₀ t₀ w (t₀ - τ)) (Φ z) := by
        rw [← hcoe]
        exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).apply_symm_apply _
      rw [hmap]
    have hsc_pull : ∀ z : L,
        metricScalarAt (I := 𝓘(ℝ, E)) (M := L) (S'.base.metric (t₀ - τ)) z =
          metricScalarAt (I := I) (M := M) (S.base.metric (t₀ - τ)) (Φ z) := fun z =>
      SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) S Φ (t₀ - τ) z
    have hcont_int : Continuous (fun z : L =>
        (τ * ((S'.base.metric (t₀ - τ)).inner z
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z)
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z) +
          metricScalarAt (I := 𝓘(ℝ, E)) (M := L) (S'.base.metric (t₀ - τ)) z) +
          conjHeatKernelPotential E K' (Φ.symm x₀) t₀ z (t₀ - τ) -
          (Module.finrank ℝ E : ℝ)) * K' (Φ.symm x₀) t₀ z (t₀ - τ)) := by
      have hgr : Continuous (fun z : L =>
          (S'.base.metric (t₀ - τ)).inner z
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z)
            (gradientFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
              (fun w => conjHeatKernelPotential E K' (Φ.symm x₀) t₀ w (t₀ - τ)) z)) := by
        change Continuous (normGradSqFun (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
          (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ))
        exact (normGradSqFun_contMDiff (I := 𝓘(ℝ, E)) (S'.base.metric (t₀ - τ))
          (hpot' τ hτpos hmem)).continuous
      have hsc := (metricScalar_smooth (I := 𝓘(ℝ, E)) (M := L) (S'.base.metric (t₀ - τ))).continuous
      exact (((continuous_const.mul (hgr.add hsc)).add
        (hpot' τ hτpos hmem).continuous).sub continuous_const).mul hKc'
    change (∫ z : L, _ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L)
        (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ)) = _
    rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hcont_int.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hgrad_pull (Φ.symm y), hsc_pull (Φ.symm y), Φ.apply_symm_apply]
    simp only [conjHeatKernelPotential, perelmanPotential, K', liftHeatKernel,
      Diffeomorph.apply_symm_apply]
  have hDiss_eq_mem : ∀ {τ : ℝ} (hτpos : 0 < τ) (hmem : t₀ - τ ∈ D.carrier),
      (∫ y, nashDissipationIntegrand (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ
          (hpot' τ hτpos hmem) y
        ∂conjHeatKernelMeasure (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ (t₀ - τ)) =
      ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ (hpot τ hτpos hmem) y
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ) := by
    intro τ hτpos hmem
    have hKc : Continuous (fun y : M => K x₀ t₀ y (t₀ - τ)) :=
      (hK.sliceSmooth_right x₀ t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
    have hKc' : Continuous (fun y : L => K' (Φ.symm x₀) t₀ y (t₀ - τ)) :=
      (hK'.sliceSmooth_right (Φ.symm x₀) t₀ ht₀ (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).continuous
    have hKp : ∀ y : M, 0 ≤ K x₀ t₀ y (t₀ - τ) := fun y =>
      (hpos x₀ t₀ ht₀ y (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).le
    have hKp' : ∀ y : L, 0 ≤ K' (Φ.symm x₀) t₀ y (t₀ - τ) := fun y =>
      (hpos' (Φ.symm x₀) t₀ ht₀ y (t₀ - τ) hmem (sub_lt_self t₀ hτpos)).le
    rw [integral_conjHeatKernelMeasure_of_lt S' K' (sub_lt_self t₀ hτpos) hKc' hKp',
      integral_conjHeatKernelMeasure_of_lt S K (sub_lt_self t₀ hτpos) hKc hKp]
    have hpt : ∀ z : L,
        nashDissipationIntegrand (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ (hpot' τ hτpos hmem) z =
          nashDissipationIntegrand (I := I) S K x₀ t₀ τ (hpot τ hτpos hmem) (Φ z) := by
      intro z
      let gM := S.base.metric (t₀ - τ)
      let gL := S'.base.metric (t₀ - τ)
      let AL : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := L) 2 z :=
        metricRicciAt (I := 𝓘(ℝ, E)) gL z +
          hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
            (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
            (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ)
            (hpot' τ hτpos hmem) z -
          (1 / (2 * τ)) • metricTensorField (I := 𝓘(ℝ, E)) gL z
      let AM : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 (Φ z) :=
        metricRicciAt (I := I) gM (Φ z) +
          hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
            (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ)
            (hpot τ hτpos hmem) (Φ z) -
          (1 / (2 * τ)) • metricTensorField (I := I) gM (Φ z)
      have hALM : ∀ slots : Fin 2 → TangentSpace 𝓘(ℝ, E) z,
          AL slots = AM (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) := by
        intro slots
        have hric := DifferentialGeometry.CheegerGromovCompactness.metricRicci_cross
          (I := 𝓘(ℝ, E)) (J := I) gM Φ z slots
        have hhess := hessianSec_pullbackCross_52 gM Φ (hpot τ hτpos hmem) z slots
        have hg := Diffeomorph.pullbackMetricCross_inner gM Φ z (slots 0) (slots 1)
        have hhe :
            hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
                (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
                (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ)
                (hpot' τ hτpos hmem) z slots =
              hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
                (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ)
                (hpot τ hτpos hmem) (Φ z)
                (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) := by
          have hc : ∀ hf1 hf2,
              hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
                  (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
                  (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ) hf1 z
                  slots =
                hessianSec (I := 𝓘(ℝ, E))
                  (metricCov (I := 𝓘(ℝ, E)) (Diffeomorph.pullbackMetricCross gM Φ))
                  (metricCov_smooth (I := 𝓘(ℝ, E)) _)
                  ((conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ) ∘ (Φ : L → M)) hf2 z
                  slots := by
            rw [hpot_eq τ]; intros; rfl
          rw [hc (hpot' τ hτpos hmem) ((hpot τ hτpos hmem).comp Φ.contMDiff)]
          exact hhess
        change (metricRicci (I := 𝓘(ℝ, E)) gL z slots +
              hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
                (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
                (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ)
                (hpot' τ hτpos hmem) z slots) -
            (1 / (2 * τ)) * gL.inner z (slots 0) (slots 1) =
          (metricRicci (I := I) gM (Φ z)
              (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) +
              hessianSec (I := I) (metricCov (I := I) gM) (metricCov_smooth (I := I) gM)
                (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ)
                (hpot τ hτpos hmem) (Φ z)
                (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q))) -
            (1 / (2 * τ)) * gM.inner (Φ z)
              (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 0))
              (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 1))
        change metricRicci (I := 𝓘(ℝ, E)) gL z slots =
            metricRicci (I := I) gM (Φ z)
              (fun q => mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots q)) at hric
        change gL.inner z (slots 0) (slots 1) =
            gM.inner (Φ z)
              (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 0))
              (mfderiv 𝓘(ℝ, E) I (Φ : L → M) z (slots 1)) at hg
        rw [hric, hhe, hg]
      obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓘(ℝ, E)) gL z
      exact CheegerGromovCompactness.normSq0S_pullbackCross_eval_of_orthonormal
        (I := 𝓘(ℝ, E)) (J := I) gM Φ z 2 basis hON AL AM hALM
    have hcont_d : Continuous (fun z : L =>
        nashDissipationIntegrand (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ (hpot' τ hτpos hmem) z *
          K' (Φ.symm x₀) t₀ z (t₀ - τ)) := by
      let gL := S'.base.metric (t₀ - τ)
      let AL_f : Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := L) (n := ∞) 2 :=
        metricRicci (I := 𝓘(ℝ, E)) gL +
          hessianSec (I := 𝓘(ℝ, E)) (metricCov (I := 𝓘(ℝ, E)) gL)
            (metricCov_smooth (I := 𝓘(ℝ, E)) gL)
            (conjHeatKernelPotentialFamily (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ)
            (hpot' τ hτpos hmem) -
          (1 / (2 * τ)) • metricTensorField (I := 𝓘(ℝ, E)) gL
      have hnc : Continuous (fun z : L =>
          nashDissipationIntegrand (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ
            (hpot' τ hτpos hmem) z) := by
        have hcongr : (fun z : L =>
            nashDissipationIntegrand (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ
              (hpot' τ hτpos hmem) z) = fun z => normSq0S (I := 𝓘(ℝ, E)) gL z 2 (AL_f z) := by
          funext z; rfl
        rw [hcongr]
        exact (DifferentialGeometry.Tensor.RSTensor.contMDiff_normSq_twoTensor
          (I := 𝓘(ℝ, E)) gL AL_f).continuous
      exact hnc.mul hKc'
    have hmeas_eq := riemannianVolumeMeasure_pullback_cross (S.base.metric (t₀ - τ)) Φ
    change (∫ z : L, _ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L)
        (Diffeomorph.pullbackMetricCross (S.base.metric (t₀ - τ)) Φ)) = _
    rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hcont_d.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hpt (Φ.symm y), Φ.apply_symm_apply]
    simp only [K', liftHeatKernel, Diffeomorph.apply_symm_apply]
  have hlim_within := h0 D hD S hS K hK hsm hpos hmass x₀ t₀ ht₀ hn
  have hlim_within' : ContinuousWithinAt
      (fun τ' : ℝ => pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ')
      {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} 0 := by
    have hcongr : Set.EqOn
        (fun τ' : ℝ => pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ')
        (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
        {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} := fun τ' hτ' => hN_eq_mem hτ'.1 hτ'.2
    exact (hlim_within.congr hcongr (hN_eq_mem le_rfl (by simpa using ht₀))).congr
      (fun _ _ => rfl) (by simp)
  have hres := bamProp5_2_boundaryless_pointwise (I := 𝓘(ℝ, E)) (M := L)
    hD S' hS' K' hK' hsm' hpos' hmass' (Φ.symm x₀) ht₀ hn hpot' hlim_within'
  refine ⟨pointedNashEntropy_zero S K x₀ t₀, ?_, ?_⟩
  · intro τ hτ hmem
    have hcongr : Set.EqOn
        (fun τ' : ℝ => pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ')
        (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
        {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} := fun τ' hτ' => hN_eq_mem hτ'.1 hτ'.2
    exact (hres.2.1 τ hτ hmem).congr hcongr.symm (hN_eq_mem hτ hmem).symm
  · intro Rmin hR
    have hR' : ∀ τ : ℝ, 0 < τ → t₀ - τ ∈ D.carrier →
        ∀ z : L, Rmin ≤ S'.scalar (t₀ - τ) z := fun τ hτ hmem z => by
      rw [SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) S Φ (t₀ - τ) z]
      exact hR τ hτ hmem (Φ z)
    have hresR := hres.2.2 Rmin hR'
    refine ⟨?_, ?_⟩
    · intro τ hτ hreg
      have hmem : t₀ - τ ∈ D.carrier := D.regular_subset hreg
      have hresτ := hresR.1 τ hτ hreg
      have hUopen : IsOpen {r : ℝ | 0 < r ∧ t₀ - r ∈ D.regular} :=
        isOpen_Ioi.inter (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
      have hev_N : (fun τ' : ℝ => pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ')
          =ᶠ[𝓝 τ] fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ' := by
        filter_upwards [hUopen.mem_nhds ⟨hτ, hreg⟩] with τ' hτ'
        exact hN_eq_mem hτ'.1.le (D.regular_subset hτ'.2)
      have hev_mul : (fun τ' : ℝ => τ' * pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ')
          =ᶠ[𝓝 τ] fun τ' : ℝ => τ' * pointedNashEntropy (I := I) S K x₀ t₀ τ' := by
        filter_upwards [hev_N] with τ' hτ'
        rw [hτ']
      have hev_deriv : (fun τ' : ℝ =>
            deriv (fun τ'' : ℝ => τ'' *
              pointedNashEntropy (I := 𝓘(ℝ, E)) S' K' (Φ.symm x₀) t₀ τ'') τ')
          =ᶠ[𝓝 τ] fun τ' : ℝ =>
            deriv (fun τ'' : ℝ => τ'' * pointedNashEntropy (I := I) S K x₀ t₀ τ'') τ' := by
        filter_upwards [hUopen.mem_nhds ⟨hτ, hreg⟩] with τ' hτ'
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hUopen.mem_nhds hτ'] with τ'' hτ''
        rw [hN_eq_mem hτ''.1.le (D.regular_subset hτ''.2)]
      have hd1 := (hresτ.2.1.congr_of_eventuallyEq hev_mul.symm).congr_deriv
        (hW_eq_mem hτ hmem)
      have hW0 : pointedWEntropy (I := I) S K x₀ t₀ τ ≤ 0 := by
        rw [← hW_eq_mem hτ hmem]; exact hresτ.2.2.1
      have hd55 := (hresτ.2.2.2.1.congr_of_eventuallyEq hev_deriv.symm).congr_deriv
        (by rw [hDiss_eq_mem hτ hmem])
      have hd55_le : (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ
          (hpot τ hτ hmem) y ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) ≤ 0 := by
        rw [← hDiss_eq_mem hτ hmem]; exact hresτ.2.2.2.2.1
      obtain ⟨dN, hdN, hdN_ge, hdN_le⟩ := hresτ.2.2.2.2.2
      exact ⟨pointedNashEntropy_zero S K x₀ t₀, hd1, hW0, hd55, hd55_le,
        dN, hdN.congr_of_eventuallyEq hev_N.symm, hdN_ge, hdN_le⟩
    · intro τ₁ τ₂ hτ₁ hτ₁₂ hmem₁ hmem₂ hR'' hdom
      have hR''L : ∀ u ∈ D.carrier, t₀ - τ₂ ≤ u → u ≤ t₀ - τ₁ →
          ∀ z : L, Rmin ≤ S'.scalar u z := fun u hu h1 h2 z => by
        rw [SolutionOn.pullback_scalar (I := 𝓘(ℝ, E)) S Φ u z]
        exact hR'' u hu h1 h2 (Φ z)
      have hcmp := hresR.2 τ₁ τ₂ hτ₁ hτ₁₂ hmem₁ hmem₂ hR''L hdom
      rw [hN_eq_mem hτ₁.le hmem₁, hN_eq_mem (le_trans hτ₁.le hτ₁₂) hmem₂] at hcmp
      exact hcmp

end PullbackAndMain

end GenericTypeI.PendingPreview

end

