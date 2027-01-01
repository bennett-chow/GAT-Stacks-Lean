/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension
import RicciFlow.Bamler.MetricFlow.PairRescaling
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.PairQuotientDistance

/-!
# Instant mixing with time-dependent slices

The general instant-mixing metric flow, used for the example of journal Remark 6.23 (Inventiones
p. 1223: a tangent flow may depend on the sequence of scales). For a family of complete separable
metric spaces `X s` with Borel probability measures `μ s`, the conjugate heat kernel from the
slice at `t` to the slice at `s` is the constant kernel `μ s` for `s < t` and the identity for
`s = t`. It is Markov and reproducing, every strict-past heat flow is constant, so the Gaussian
regularization law holds, and `(μ s)` is a conjugate heat flow.

* `MetricFlow.instantMixingFamily`, `MetricFlow.instantMixingFamilyConjugate`,
  `MetricFlowPair.instantMixingFamilyPair`: the flow, its conjugate heat flow and, for
  full-support measures, the metric flow pair.
* `MetricFlow.instantMixingFamily_const`, `MetricFlow.instantMixingFamilyConjugate_const`: the
  fixed-slice flow `MetricFlow.instantMixing` and its conjugate heat flow are the constant-family
  case, by definition.
* `MetricFlow.IsInstantMixing`, `MetricFlowPair.IsInstantMixing`: every strictly backward kernel
  is a prescribed measure (for pairs, the distinguished probability). This is stable under
  passing to the pair of the past of a point (`IsInstantMixing.pointedPastPair`) and under
  parabolic rescaling (`MetricFlowPair.IsInstantMixing.parabolicRescale`).
* `MetricFlowPair.aeIsometryOfIsInstantMixing`: two instantly mixing pairs whose slices on a
  window of actual times are isometric by maps carrying the distinguished probabilities are
  almost-always isometric on the window; their intrinsic distance there vanishes
  (`MetricFlowPair.fDistance_restrict_eq_zero_of_isInstantMixing`).
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

section Family

variable {I : Set ℝ} (X : I → Type u) [∀ s, MeasurableSpace (X s)]

/-- The time-dependent mixing kernel from the slice at `t` to the slice at `s`: the identity
when `s = t`, and the constant kernel with value `μ s` otherwise. -/
def mixingFamilyKernel (μ : ∀ s, Measure (X s)) (s t : I) : Kernel (X t) (X s) :=
  if h : s = t then cast (congrArg (fun r => Kernel (X r) (X s)) h) Kernel.id
  else Kernel.const (X t) (μ s)

variable {X} (μ : ∀ s, Measure (X s))

/-- The mixing kernel at equal times is the identity. -/
@[simp] theorem mixingFamilyKernel_self (t : I) : mixingFamilyKernel X μ t t = Kernel.id := by
  simp [mixingFamilyKernel]

/-- The mixing kernel at distinct times is constant. -/
theorem mixingFamilyKernel_of_ne {s t : I} (h : s ≠ t) :
    mixingFamilyKernel X μ s t = Kernel.const (X t) (μ s) := by
  simp [mixingFamilyKernel, h]

/-- Every row of the mixing kernel is a probability measure. -/
instance mixingFamilyKernel_isMarkov [∀ s, IsProbabilityMeasure (μ s)] (s t : I) :
    IsMarkovKernel (mixingFamilyKernel X μ s t) := by
  by_cases h : s = t
  · subst h
    rw [mixingFamilyKernel_self]
    infer_instance
  · rw [mixingFamilyKernel_of_ne μ h]
    infer_instance

variable [∀ s, MetricSpace (X s)] [∀ s, CompleteSpace (X s)] [∀ s, SeparableSpace (X s)]
  [∀ s, BorelSpace (X s)] [∀ s, IsProbabilityMeasure (μ s)]

/-- The instant-mixing metric flow with time-dependent slices `X s` and mixing probabilities
`μ s`: every point at time `t` has the conjugate heat kernel `μ s` at each earlier time `s`.
The Gaussian law holds because every strict-past heat flow is constant. -/
def instantMixingFamily : MetricFlow.{u} I where
  Slice := X
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := mixingFamilyKernel X μ s t
  markov _ _ _ := inferInstance
  kernel_refl t := mixingFamilyKernel_self μ t
  kernel_comp r s t hrs hst := by
    rcases eq_or_ne r s with rfl | hrs'
    · rw [mixingFamilyKernel_self, Kernel.id_comp]
    rcases eq_or_ne s t with rfl | hst'
    · rw [mixingFamilyKernel_self, Kernel.comp_id]
    have hrt : r ≠ t := fun h => hrs' (le_antisymm hrs (h ▸ hst))
    rw [mixingFamilyKernel_of_ne μ hrs', mixingFamilyKernel_of_ne μ hst',
      mixingFamilyKernel_of_ne μ hrt, Kernel.const_comp']
  gaussian_regularization s t hst _ u _ _ _ := by
    left
    refine ⟨∫ y, u y ∂μ s, fun x => ?_⟩
    simp [mixingFamilyKernel, ne_of_lt hst]

/-- The slices of the instant-mixing flow are the given spaces. -/
@[simp] theorem instantMixingFamily_slice (t : I) : (instantMixingFamily μ).Slice t = X t := rfl

/-- The strictly backward kernels of the instant-mixing flow are the mixing probabilities. -/
theorem instantMixingFamily_kernel_of_lt {s t : I} (hst : s < t) (x : X t) :
    (instantMixingFamily μ).kernel s t hst.le x = μ s := by
  change mixingFamilyKernel X μ s t x = μ s
  rw [mixingFamilyKernel_of_ne μ hst.ne, Kernel.const_apply]

/-- The mixing probabilities form a conjugate heat flow of the instant-mixing flow. -/
def instantMixingFamilyConjugate : (instantMixingFamily μ).ConjugateHeatFlow where
  probability s := ⟨μ s, (inferInstance : IsProbabilityMeasure (μ s))⟩
  reproduction s t _ := by
    change μ s = mixingFamilyKernel X μ s t ∘ₘ μ t
    rcases eq_or_ne s t with rfl | h
    · rw [mixingFamilyKernel_self, Measure.id_comp]
    · rw [mixingFamilyKernel_of_ne μ h, Measure.const_comp, measure_univ, one_smul]

/-- The distinguished probabilities of the instant-mixing flow are the mixing probabilities. -/
@[simp] theorem instantMixingFamilyConjugate_probability (t : I) :
    ((instantMixingFamilyConjugate μ).probability t :
      Measure ((instantMixingFamily μ).Slice t)) = μ t := rfl

end Family

section Const

variable (I : Set ℝ) (X : Type u) [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- **Bridge.** The fixed-slice instant-mixing flow `instantMixing` is the constant-family case
of `instantMixingFamily`, by definition. -/
theorem instantMixingFamily_const :
    instantMixingFamily (I := I) (X := fun _ => X) (fun _ => μ) = instantMixing I X μ := rfl

/-- **Bridge.** The conjugate heat flow `instantMixingConjugate` is the constant-family case of
`instantMixingFamilyConjugate`, by definition. -/
theorem instantMixingFamilyConjugate_const :
    instantMixingFamilyConjugate (I := I) (X := fun _ => X) (fun _ => μ) =
      instantMixingConjugate I X μ := rfl

end Const

section Mixing

variable {I : Set ℝ}

/-- A metric flow mixes instantly to the measures `m`: every strictly backward conjugate heat
kernel `ν_{x;s}`, `s < t`, is `m s`, whatever the base point `x ∈ 𝒳_t`. -/
def IsInstantMixing (F : MetricFlow.{u} I) (m : ∀ t, Measure (F.Slice t)) : Prop :=
  ∀ (s t : I) (hst : s < t) (x : F.Slice t), F.kernel s t hst.le x = m s

/-- The instant-mixing flow mixes instantly to its mixing probabilities. -/
theorem instantMixingFamily_isInstantMixing {X : I → Type u} [∀ s, MeasurableSpace (X s)]
    (μ : ∀ s, Measure (X s)) [∀ s, MetricSpace (X s)] [∀ s, CompleteSpace (X s)]
    [∀ s, SeparableSpace (X s)] [∀ s, BorelSpace (X s)] [∀ s, IsProbabilityMeasure (μ s)] :
    (instantMixingFamily μ).IsInstantMixing μ :=
  fun _ _ hst x => instantMixingFamily_kernel_of_lt μ hst x

variable {F : MetricFlow.{u} I} {m : ∀ t, Measure (F.Slice t)}

/-- For an instantly mixing flow, the intrinsic support of a slice is the support of the
mixing measure; in particular it is everything when that measure has full support. -/
theorem IsInstantMixing.sliceSupport_eq_univ (hF : F.IsInstantMixing m) {s : I}
    (hm : (m s).support = univ) : F.sliceSupport s = univ := by
  refine eq_univ_of_forall fun y => ?_
  simp only [sliceSupport, mem_iInter]
  intro t hst x
  rw [hF s t hst x, hm]
  exact mem_univ y

/-- A slice whose intrinsic support is everything is isometric to its support slice. -/
def supportFlowSliceEquiv (F : MetricFlow.{u} I) {s : I} (h : F.sliceSupport s = univ) :
    F.supportFlow.Slice s ≃ᵢ F.Slice s where
  toFun := Subtype.val
  invFun x := (⟨x, h ▸ mem_univ x⟩ : F.sliceSupport s)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := F.supportFlow_isometry s

/-- The support-slice isometry is the inclusion. -/
@[simp] theorem supportFlowSliceEquiv_apply (F : MetricFlow.{u} I) {s : I}
    (h : F.sliceSupport s = univ) (x : F.supportFlow.Slice s) :
    F.supportFlowSliceEquiv h x = x.val := rfl

/-- The pair of the past of a point of an instantly mixing flow mixes instantly. -/
theorem IsInstantMixing.pointedPastPair (hF : F.IsInstantMixing m) (t₀ : I) (x₀ : F.Slice t₀) :
    (F.pointedPastPair t₀ x₀).flow.IsInstantMixing
      fun t => ((F.pointedPastPair t₀ x₀).conjugate.probability t : Measure _) := by
  intro s t hst z
  refine (F.supportFlow_measurableEmbedding ⟨s, s.2.1⟩).map_injective ?_
  exact ((F.supportFlow_map_kernel _ _ _ z).trans (hF ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst z.val)).trans
    ((F.map_pointedPastPair_probability t₀ x₀ s).trans (hF _ _ s.2.2 x₀)).symm

/-- In the pair of the past of a point of an instantly mixing flow with full-support mixing
measures, each slice is isometric to the original slice by a map carrying the distinguished
probability to the mixing measure. -/
theorem IsInstantMixing.exists_pointedPastPair_slice (hF : F.IsInstantMixing m)
    (hm : ∀ t, (m t).support = univ) (t₀ : I) (x₀ : F.Slice t₀)
    (s : (F.pointedPastPair t₀ x₀).times) :
    ∃ e : (F.pointedPastPair t₀ x₀).flow.Slice s ≃ᵢ F.Slice ⟨s, s.2.1⟩,
      ((F.pointedPastPair t₀ x₀).conjugate.probability s : Measure _).map e =
        m ⟨s, s.2.1⟩ :=
  ⟨F.supportFlowSliceEquiv (hF.sliceSupport_eq_univ (hm _)),
    (F.map_pointedPastPair_probability t₀ x₀ s).trans (hF _ _ s.2.2 x₀)⟩

/-- Parabolic rescaling preserves instant mixing, with the transported mixing measures. -/
theorem IsInstantMixing.parabolicRescale (hF : F.IsInstantMixing m) (c : ℝ≥0) [NeZero c]
    (t₀ : ℝ) : (F.parabolicRescale c t₀).IsInstantMixing
      fun t' => (m (parabolicPreTime t')).map (F.parabolicRescaleEquiv c t₀ t') := by
  intro s' t' hst z
  obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t').surjective z
  rw [F.parabolicRescale_kernel_apply c t₀ hst.le x,
    hF _ _ (parabolicPreTime_lt_iff.mpr hst) x]

/-- Transporting a measure to a rescaled copy and then along a rescaled isometric equivalence is
transporting it along the equivalence and then to the rescaled copy. -/
private theorem map_congr_map_mk {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (c : ℝ≥0) (e : X ≃ᵢ Y)
    (ν : Measure X) :
    (ν.map (ScaledMetric.mk : X → ScaledMetric c X)).map (ScaledMetric.congr c e) =
      (ν.map e).map ScaledMetric.mk := by
  rw [Measure.map_map (ScaledMetric.congr c e).continuous.measurable ScaledMetric.measurable_mk,
    Measure.map_map ScaledMetric.measurable_mk e.continuous.measurable]
  rfl

/-- In a parabolic rescaling, a slice isometry carrying a conjugate heat flow induces one from
the rescaled slice to the rescaled target, carrying the transported conjugate heat flow. -/
theorem exists_parabolicRescale_slice (μ : F.ConjugateHeatFlow) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    (t' : parabolicTimes I c t₀) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} (e : F.Slice (parabolicPreTime t') ≃ᵢ Y)
    (he : (μ.probability (parabolicPreTime t') : Measure _).map e = ν) :
    ∃ e' : (F.parabolicRescale c t₀).Slice t' ≃ᵢ ScaledMetric c Y,
      ((μ.parabolicRescale F c t₀).probability t' : Measure _).map e' =
        ν.map ScaledMetric.mk := by
  refine ⟨ScaledMetric.congr c e, ?_⟩
  rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map, ← he]
  exact map_congr_map_mk c e _

end Mixing

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

open MetricFlow

section Family

variable {I : Set ℝ} {X : I → Type u} [∀ s, MeasurableSpace (X s)] (μ : ∀ s, Measure (X s))
  [∀ s, MetricSpace (X s)] [∀ s, CompleteSpace (X s)] [∀ s, SeparableSpace (X s)]
  [∀ s, BorelSpace (X s)] [∀ s, IsProbabilityMeasure (μ s)]

/-- The metric flow pair of the instant-mixing flow with full-support mixing probabilities,
defined at every time. -/
def instantMixingFamilyPair (hμ : ∀ s, (μ s).support = univ) : MetricFlowPair.{u} I :=
  ofConjugateHeatFlow (instantMixingFamily μ) (instantMixingFamilyConjugate μ) hμ

/-- The instant-mixing pair is defined at every time. -/
@[simp] theorem instantMixingFamilyPair_times (hμ : ∀ s, (μ s).support = univ) :
    (instantMixingFamilyPair μ hμ).times = I := rfl

/-- The flow of the instant-mixing pair is the instant-mixing flow. -/
@[simp] theorem instantMixingFamilyPair_flow (hμ : ∀ s, (μ s).support = univ) :
    (instantMixingFamilyPair μ hμ).flow = instantMixingFamily μ := rfl

end Family

section Mixing

variable {I K₁ K₂ W : Set ℝ}

/-- A metric flow pair mixes instantly to its distinguished probabilities: every strictly
backward conjugate heat kernel `ν_{x;s}`, `s < t`, is the distinguished probability `μ_s`. -/
def IsInstantMixing (P : MetricFlowPair.{u} I) : Prop :=
  P.flow.IsInstantMixing fun t => (P.conjugate.probability t : Measure (P.flow.Slice t))

/-- The instant-mixing pair mixes instantly. -/
theorem isInstantMixing_instantMixingFamilyPair {X : I → Type u} [∀ s, MeasurableSpace (X s)]
    (μ : ∀ s, Measure (X s)) [∀ s, MetricSpace (X s)] [∀ s, CompleteSpace (X s)]
    [∀ s, SeparableSpace (X s)] [∀ s, BorelSpace (X s)] [∀ s, IsProbabilityMeasure (μ s)]
    (hμ : ∀ s, (μ s).support = univ) : (instantMixingFamilyPair μ hμ).IsInstantMixing :=
  instantMixingFamily_isInstantMixing μ

/-- The pair of the past of a point of an instantly mixing flow mixes instantly. -/
theorem _root_.Bamler.MetricFlow.IsInstantMixing.isInstantMixing_pointedPastPair
    {F : MetricFlow.{u} I} {m : ∀ t, Measure (F.Slice t)} (hF : F.IsInstantMixing m) (t₀ : I)
    (x₀ : F.Slice t₀) : (F.pointedPastPair t₀ x₀).IsInstantMixing :=
  hF.pointedPastPair t₀ x₀

/-- The pair of the past of a point of an instantly mixing pair mixes instantly. -/
theorem IsInstantMixing.pointedPast {P : MetricFlowPair.{u} I} (hP : P.IsInstantMixing)
    (t₀ : P.times) (x₀ : P.flow.Slice t₀) : (P.pointedPast t₀ x₀).IsInstantMixing :=
  MetricFlow.IsInstantMixing.pointedPastPair hP t₀ x₀

/-- Parabolic rescaling preserves instant mixing. -/
theorem IsInstantMixing.parabolicRescale {P : MetricFlowPair.{u} I} (hP : P.IsInstantMixing)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) : (P.parabolicRescale c t₀).IsInstantMixing := by
  have hμ (t' : parabolicTimes P.times c t₀) :
      ((P.conjugate.parabolicRescale P.flow c t₀).probability t' : Measure _) =
        (P.conjugate.probability (parabolicPreTime t') : Measure _).map
          (P.flow.parabolicRescaleEquiv c t₀ t') := by
    rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map]
  intro s' t' hst z
  exact (MetricFlow.IsInstantMixing.parabolicRescale hP c t₀ s' t' hst z).trans (hμ s').symm

/-- **Almost-always isometry of instantly mixing pairs.** Two instantly mixing pairs whose
slices at every time of a window `W` of actual times are isometric by maps carrying the
distinguished probabilities are almost-always isometric on `W`: the slice maps transport every
conjugate heat kernel, because the strictly backward kernels are the distinguished probabilities
and the equal-time kernels are point masses. -/
def aeIsometryOfIsInstantMixing (P : MetricFlowPair.{u} K₁) (Q : MetricFlowPair.{u} K₂)
    (hP : P.IsInstantMixing) (hQ : Q.IsInstantMixing) (hWP : W ⊆ P.times) (hWQ : W ⊆ Q.times)
    (e : ∀ t : W, P.flow.Slice ⟨t, hWP t.2⟩ ≃ᵢ Q.flow.Slice ⟨t, hWQ t.2⟩)
    (he : ∀ t : W, (P.conjugate.probability ⟨t, hWP t.2⟩ : Measure _).map (e t) =
      Q.conjugate.probability ⟨t, hWQ t.2⟩) :
    AEIsometry (P.restrict (hWP.trans P.subset)) (Q.restrict (hWQ.trans Q.subset)) where
  times := W
  subset_left _ ht := ⟨ht, hWP ht⟩
  subset_right _ ht := ⟨ht, hWQ ht⟩
  null_left := by rw [sdiff_eq_empty.mpr fun _ ht => ht.1, measure_empty]
  null_right := by rw [sdiff_eq_empty.mpr fun _ ht => ht.1, measure_empty]
  iso :=
    { slice := e
      map_kernel := fun s t hst x => by
        rcases eq_or_lt_of_le hst with h | h
        · subst h
          have hPk : P.flow.kernel ⟨s, hWP s.2⟩ ⟨s, hWP s.2⟩ le_rfl x = Measure.dirac x := by
            rw [P.flow.kernel_refl]
            exact Kernel.id_apply _
          have hQk : Q.flow.kernel ⟨s, hWQ s.2⟩ ⟨s, hWQ s.2⟩ le_rfl (e s x) =
              Measure.dirac (e s x) := by
            rw [Q.flow.kernel_refl]
            exact Kernel.id_apply _
          exact (congrArg (fun ν => ν.map (e s)) hPk).trans
            ((Measure.map_dirac' (e s).continuous.measurable x).trans hQk.symm)
        · exact (congrArg (fun ν => ν.map (e s)) (hP ⟨s, hWP s.2⟩ ⟨t, hWP t.2⟩ h x)).trans
            ((he s).trans (hQ ⟨s, hWQ s.2⟩ ⟨t, hWQ t.2⟩ h (e t x)).symm) }
  map_probability t := he t

/-- Two instantly mixing pairs with slice-wise isometries carrying the distinguished
probabilities on a window `W` of actual times are almost-always isometric on `W`, retaining
every time of `W`. -/
theorem isAEIsometricOn_restrict_of_isInstantMixing (P : MetricFlowPair.{u} K₁)
    (Q : MetricFlowPair.{u} K₂) (hP : P.IsInstantMixing) (hQ : Q.IsInstantMixing)
    (hWP : W ⊆ P.times) (hWQ : W ⊆ Q.times)
    (he : ∀ t : W, ∃ e : P.flow.Slice ⟨t, hWP t.2⟩ ≃ᵢ Q.flow.Slice ⟨t, hWQ t.2⟩,
      (P.conjugate.probability ⟨t, hWP t.2⟩ : Measure _).map e =
        Q.conjugate.probability ⟨t, hWQ t.2⟩) :
    (P.restrict (hWP.trans P.subset)).IsAEIsometricOn (Q.restrict (hWQ.trans Q.subset)) W := by
  choose e he using he
  exact ⟨aeIsometryOfIsInstantMixing P Q hP hQ hWP hWQ e he, subset_rfl⟩

/-- Two instantly mixing pairs with slice-wise isometries carrying the distinguished
probabilities on a window `W` of actual times are at intrinsic distance zero on `W`. -/
theorem fDistance_restrict_eq_zero_of_isInstantMixing (P : MetricFlowPair.{u} K₁)
    (Q : MetricFlowPair.{u} K₂) (hP : P.IsInstantMixing) (hQ : Q.IsInstantMixing)
    (hWP : W ⊆ P.times) (hWQ : W ⊆ Q.times) (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂) {J : Set ℝ}
    (hJ : J ⊆ W)
    (he : ∀ t : W, ∃ e : P.flow.Slice ⟨t, hWP t.2⟩ ≃ᵢ Q.flow.Slice ⟨t, hWQ t.2⟩,
      (P.conjugate.probability ⟨t, hWP t.2⟩ : Measure _).map e =
        Q.conjugate.probability ⟨t, hWQ t.2⟩) :
    fDistance (P.restrict h₁) (Q.restrict h₂) J = 0 :=
  (isAEIsometricOn_restrict_of_isInstantMixing P Q hP hQ hWP hWQ he).mono hJ |>.fDistance_eq_zero

end Mixing

end Bamler.MetricFlowPair
