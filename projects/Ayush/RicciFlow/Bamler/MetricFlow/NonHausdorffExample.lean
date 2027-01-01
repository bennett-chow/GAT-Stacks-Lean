/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Separation
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.MeasureTheory.MetricMeanDistance.TwoPoint
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-!
# The non-Hausdorff metric flow of journal Example 3.49

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Example 3.49 (arXiv 2008.09298v2, `Ex_not_Hausdorff`), Remark 3.35 and Example 4.12
(`Ex_non_Hausdorff_continuity`).

Given a metric space `X*` with a point `x*`, the space-time set is
`𝒳 = X* × {0} ∪ {x*} × ℝ₋ ⊆ X* × ℝ`, the time is the second coordinate, `d₀ = d*`, and
`ν_{x;t} = δ_{(x*,t)}` for `t < 0`, `ν_{x;0} = δ_x`. The source prints `{0} × ℝ₋`, naming the
point `x* = 0`; the base point here is arbitrary. Definition 3.1(3) requires complete separable
slices, so `X*` is complete and separable, not an arbitrary metric space as printed.

* `nonHausdorffFlow X x₀`: the exact flow over `(-∞, 0]`; its slices are the actual fibers of
  `nonHausdorffCarrier X x₀` and its kernels are the printed Dirac masses.
* Example 3.49 and Remark 3.35 (not Hausdorff): `nonHausdorffFlow_t2Space_iff`, the natural
  topology is Hausdorff exactly when `X*` has at most one point; all points of the time-zero
  slice are topologically indistinguishable (`nonHausdorffFlow_inseparable_zero`), so the
  topology is not even `T₀` (`nonHausdorffFlow_t0Space_iff`).
* Remark 3.35 (`𝒳_t → 𝒳` not open): `nonHausdorffFlow_not_isOpenMap_sliceInclusion`, the slice
  inclusion is not an open map at any time, for every `X*`. The time-zero inclusion is moreover
  open onto its image, equivalently an embedding, exactly when `X*` has at most one point
  (`nonHausdorffFlow_isOpenMap_rangeFactorization_zero_iff`,
  `nonHausdorffFlow_isEmbedding_sliceInclusion_zero_iff`); it is always continuous.
* Example 4.12: `nonHausdorffFlow_isPastContinuousAt_zero_iff`, the flow is past continuous at
  time `0` exactly when `X*` has at most one point.

The flow is `0`-concentrated (`nonHausdorffFlow_isHConcentrated`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

noncomputable section

namespace Bamler.MetricFlow

variable (X : Type u) (x₀ : X)

/-! ### The space-time set and its slices -/

/-- The space-time set `X* × {0} ∪ {x*} × ℝ₋` of journal Example 3.49 inside `X* × ℝ`. -/
def nonHausdorffCarrier : Set (X × ℝ) := (univ ×ˢ {0}) ∪ ({x₀} ×ˢ Iic 0)

/-- The points of `X*` lying over the time `t` in the space-time set. -/
def nonHausdorffSliceSet (t : ℝ) : Set X := {x | (x, t) ∈ nonHausdorffCarrier X x₀}

/-- The time-`t` slice of journal Example 3.49 with the restricted distance `d*`. -/
abbrev NonHausdorffSlice (t : ℝ) : Type u := nonHausdorffSliceSet X x₀ t

variable {X x₀}

/-- Below time zero only the base point lies over `t`; at time zero every point does. -/
theorem mem_nonHausdorffSliceSet_iff {t : ℝ} (ht : t ≤ 0) (x : X) :
    x ∈ nonHausdorffSliceSet X x₀ t ↔ t = 0 ∨ x = x₀ := by
  change (x, t) ∈ nonHausdorffCarrier X x₀ ↔ _
  simp only [nonHausdorffCarrier, mem_union, mem_prod, mem_univ, mem_singleton_iff, true_and,
    mem_Iic]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h, ht⟩

/-- At time zero every point of `X*` lies in the slice. -/
theorem mem_nonHausdorffSliceSet_zero (x : X) : x ∈ nonHausdorffSliceSet X x₀ 0 :=
  Or.inl ⟨mem_univ x, rfl⟩

/-- At time zero the slice is all of `X*`. -/
theorem nonHausdorffSliceSet_zero : nonHausdorffSliceSet X x₀ 0 = univ :=
  eq_univ_of_forall mem_nonHausdorffSliceSet_zero

/-- The base point lies over every nonpositive time. -/
theorem base_mem_nonHausdorffSliceSet {t : ℝ} (ht : t ≤ 0) : x₀ ∈ nonHausdorffSliceSet X x₀ t :=
  Or.inr ⟨rfl, ht⟩

/-- Strictly negative slices are the single base point. -/
theorem nonHausdorffSliceSet_of_ne {t : ℝ} (ht : t ≤ 0) (h0 : t ≠ 0) :
    nonHausdorffSliceSet X x₀ t = {x₀} := by
  ext x
  rw [mem_nonHausdorffSliceSet_iff ht, mem_singleton_iff]
  simp [h0]

/-- The base point `(x*, t)` of a nonpositive time slice. -/
def nonHausdorffBase {t : ℝ} (ht : t ≤ 0) : NonHausdorffSlice X x₀ t :=
  ⟨x₀, base_mem_nonHausdorffSliceSet ht⟩

/-- A strictly negative slice has exactly one point. -/
theorem nonHausdorffSlice_eq_base {t : ℝ} (ht : t ≤ 0) (h0 : t ≠ 0)
    (y : NonHausdorffSlice X x₀ t) : y = nonHausdorffBase ht := by
  apply Subtype.ext
  have hy : (y : X) ∈ nonHausdorffSliceSet X x₀ t := y.property
  exact ((mem_nonHausdorffSliceSet_iff ht (y : X)).mp hy).resolve_left h0

/-- Every slice of a one-point `X*` is a subsingleton. -/
instance [Subsingleton X] (t : ℝ) : Subsingleton (NonHausdorffSlice X x₀ t) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-! ### The backward kernels -/

/-- The point where the conjugate heat kernel of `y` at time `s` is concentrated: `y` itself
at equal times and the base point `(x*, s)` at strictly earlier times. -/
def nonHausdorffTransport {s : ℝ} (t : ℝ) (hs : s ≤ 0) (y : NonHausdorffSlice X x₀ t) :
    NonHausdorffSlice X x₀ s :=
  if h : s = t then ⟨y.1, h ▸ y.2⟩ else nonHausdorffBase hs

/-- At equal times a point is transported to itself. -/
theorem nonHausdorffTransport_self {t : ℝ} (ht : t ≤ 0) (y : NonHausdorffSlice X x₀ t) :
    nonHausdorffTransport t ht y = y := by
  simp [nonHausdorffTransport]

/-- At strictly different times every point is transported to the base point. -/
theorem nonHausdorffTransport_of_ne {s t : ℝ} (hs : s ≤ 0) (hst : s ≠ t)
    (y : NonHausdorffSlice X x₀ t) : nonHausdorffTransport t hs y = nonHausdorffBase hs := by
  simp [nonHausdorffTransport, hst]

/-- The base point is transported to the base point. -/
theorem nonHausdorffTransport_base {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    nonHausdorffTransport t hs (nonHausdorffBase ht : NonHausdorffSlice X x₀ t) =
      nonHausdorffBase hs := by
  by_cases h : s = t
  · subst h
    exact nonHausdorffTransport_self hs _
  · exact nonHausdorffTransport_of_ne hs h _

/-- Transports compose. -/
theorem nonHausdorffTransport_comp {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (hr : r ≤ 0)
    (hs : s ≤ 0) (y : NonHausdorffSlice X x₀ t) :
    nonHausdorffTransport s hr (nonHausdorffTransport t hs y) = nonHausdorffTransport t hr y := by
  by_cases hrs' : r = s
  · subst hrs'
    exact nonHausdorffTransport_self hr _
  · have hrt : r ≠ t := fun h => hrs' (le_antisymm hrs (h ▸ hst))
    rw [nonHausdorffTransport_of_ne hr hrs', nonHausdorffTransport_of_ne hr hrt]

/-- The transport map is measurable: it is the identity or constant. -/
theorem measurable_nonHausdorffTransport [MeasurableSpace X] {s : ℝ} (t : ℝ) (hs : s ≤ 0) :
    Measurable (nonHausdorffTransport (X := X) (x₀ := x₀) t hs) := by
  by_cases h : s = t
  · subst h
    have he : nonHausdorffTransport (X := X) (x₀ := x₀) s hs = id :=
      funext (nonHausdorffTransport_self hs)
    rw [he]
    exact measurable_id
  · have he : nonHausdorffTransport (X := X) (x₀ := x₀) t hs = fun _ => nonHausdorffBase hs :=
      funext (nonHausdorffTransport_of_ne hs h)
    rw [he]
    exact measurable_const

variable [MetricSpace X]

/-- The space-time set is closed. -/
theorem isClosed_nonHausdorffCarrier : IsClosed (nonHausdorffCarrier X x₀) :=
  (isClosed_univ.prod isClosed_singleton).union (isClosed_singleton.prod isClosed_Iic)

/-- Each slice set is closed. -/
theorem isClosed_nonHausdorffSliceSet (t : ℝ) : IsClosed (nonHausdorffSliceSet X x₀ t) :=
  isClosed_nonHausdorffCarrier.preimage (continuous_id.prodMk continuous_const)

instance [CompleteSpace X] (t : ℝ) : CompleteSpace (NonHausdorffSlice X x₀ t) :=
  (isClosed_nonHausdorffSliceSet t).completeSpace_coe

instance [SeparableSpace X] (t : ℝ) : SeparableSpace (NonHausdorffSlice X x₀ t) :=
  (IsSeparable.of_separableSpace _).separableSpace

variable (X x₀)
variable [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SeparableSpace X]

/-- Journal Example 3.49: the metric flow over `(-∞, 0]` whose slices are the fibers of
`X* × {0} ∪ {x*} × ℝ₋`, with `d₀ = d*`, `ν_{x;s} = δ_{(x*,s)}` for `s < 0` and
`ν_{x;0} = δ_x`. -/
abbrev nonHausdorffFlow : MetricFlow.{u} (Iic (0 : ℝ)) where
  Slice t := NonHausdorffSlice X x₀ t
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := Kernel.deterministic (nonHausdorffTransport (t : ℝ) (mem_Iic.mp s.2))
    (measurable_nonHausdorffTransport _ _)
  markov _ _ _ := inferInstance
  kernel_refl t := by
    ext y : 1
    rw [Kernel.deterministic_apply, Kernel.id_apply, nonHausdorffTransport_self]
  kernel_comp r s t hrs hst := by
    ext y : 1
    rw [Kernel.deterministic_comp_deterministic, Kernel.deterministic_apply,
      Kernel.deterministic_apply, Function.comp_apply,
      nonHausdorffTransport_comp hrs hst (mem_Iic.mp r.2) (mem_Iic.mp s.2)]
  gaussian_regularization s t hst _ u _ _ _ := by
    left
    refine ⟨u (nonHausdorffBase (mem_Iic.mp s.2)), fun y => ?_⟩
    have hne : (s : ℝ) ≠ t := ne_of_lt hst
    change ∫ z, u z ∂(Kernel.deterministic _ _ y) = _
    rw [Kernel.deterministic_apply, nonHausdorffTransport_of_ne (mem_Iic.mp s.2) hne,
      integral_dirac]

variable {X x₀}

/-- The flow kernels are the printed Dirac masses. -/
theorem nonHausdorffFlow_kernel_apply (s t : Iic (0 : ℝ)) (hst : s ≤ t)
    (y : (nonHausdorffFlow X x₀).Slice t) :
    (nonHausdorffFlow X x₀).kernel s t hst y =
      Measure.dirac (nonHausdorffTransport (t : ℝ) (mem_Iic.mp s.2) y) :=
  Kernel.deterministic_apply (measurable_nonHausdorffTransport _ _) y

/-- Strict-past kernels are the Dirac mass at the base point `(x*, s)`. -/
theorem nonHausdorffFlow_kernel_of_lt (s t : Iic (0 : ℝ)) (hst : s < t)
    (y : (nonHausdorffFlow X x₀).Slice t) :
    (nonHausdorffFlow X x₀).kernel s t hst.le y =
      Measure.dirac (nonHausdorffBase (mem_Iic.mp s.2)) := by
  rw [nonHausdorffFlow_kernel_apply,
    nonHausdorffTransport_of_ne (mem_Iic.mp s.2) (fun h => (ne_of_lt hst) (Subtype.ext h))]

/-- The kernel of a base point is the Dirac mass at the earlier base point. -/
theorem nonHausdorffFlow_kernel_base (s t : Iic (0 : ℝ)) (hst : s ≤ t) :
    (nonHausdorffFlow X x₀).kernel s t hst (nonHausdorffBase (mem_Iic.mp t.2)) =
      Measure.dirac (nonHausdorffBase (mem_Iic.mp s.2)) := by
  rw [nonHausdorffFlow_kernel_apply, nonHausdorffTransport_base]

/-- The example flow is `0`-concentrated. -/
theorem nonHausdorffFlow_isHConcentrated : (nonHausdorffFlow X x₀).IsHConcentrated 0 := by
  intro s t hst x y
  rcases eq_or_lt_of_le hst with h | h
  · subst h
    rw [(nonHausdorffFlow X x₀).kernel_refl, Kernel.id_apply, Kernel.id_apply,
      metricVariance_dirac_dirac]
    exact le_self_add
  · rw [nonHausdorffFlow_kernel_of_lt s t h, nonHausdorffFlow_kernel_of_lt s t h,
      metricVariance_dirac_dirac, edist_self]
    simp

/-! ### The natural topology -/

/-- The time zero of the flow. -/
abbrev nonHausdorffZero : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩

/-- The point `x` of the time-zero slice `X*`. -/
def nonHausdorffSlicePointZero (x : X) : (nonHausdorffFlow X x₀).Slice nonHausdorffZero :=
  ⟨x, mem_nonHausdorffSliceSet_zero x⟩

/-- The time-zero distance is `d₀ = d*`. -/
@[simp] theorem dist_nonHausdorffSlicePointZero (x y : X) :
    dist (nonHausdorffSlicePointZero (x₀ := x₀) x) (nonHausdorffSlicePointZero y) = dist x y :=
  rfl

/-- The space-time point `(x, 0)` of the time-zero slice. -/
def nonHausdorffPointZero (x : X) : (nonHausdorffFlow X x₀).SpaceTime :=
  ⟨nonHausdorffZero, nonHausdorffSlicePointZero x⟩

/-- The `X*`-coordinate of a space-time point. -/
def nonHausdorffCoord (z : (nonHausdorffFlow X x₀).SpaceTime) : X :=
  (z.point : NonHausdorffSlice X x₀ z.time).1

/-- Distinct points of the time-zero slice have the same strict-past history. -/
theorem nonHausdorffFlow_samePastHistory_zero (x y : X) :
    (nonHausdorffFlow X x₀).SamePastHistory (nonHausdorffPointZero x)
      (nonHausdorffPointZero y) := by
  refine ⟨rfl, fun s hsx hsy => ?_⟩
  apply Subtype.ext
  change (nonHausdorffFlow X x₀).kernel s _ hsx.le _ =
    (nonHausdorffFlow X x₀).kernel s _ hsy.le _
  rw [nonHausdorffFlow_kernel_of_lt s _ hsx, nonHausdorffFlow_kernel_of_lt s _ hsy]

/-- Example 3.49: all points of the time-zero slice are topologically indistinguishable in
the natural topology. -/
theorem nonHausdorffFlow_inseparable_zero (x y : X) :
    Inseparable (nonHausdorffPointZero (x₀ := x₀) x) (nonHausdorffPointZero y) :=
  (nonHausdorffFlow X x₀).inseparable_of_samePastHistory _ _
    (isLeftAccumulationTime_Iic (t := 0) le_rfl) (nonHausdorffFlow_samePastHistory_zero x y)

/-- Example 3.49 and Remark 3.35: the natural topology is Hausdorff exactly when `X*` has at
most one point. -/
theorem nonHausdorffFlow_t2Space_iff :
    T2Space (nonHausdorffFlow X x₀).SpaceTime ↔ Subsingleton X := by
  constructor
  · intro h
    exact ⟨fun x y => congrArg nonHausdorffCoord
      (nonHausdorffFlow_inseparable_zero (x₀ := x₀) x y).eq⟩
  · intro h
    rw [t2Space_iff_pastHistory_separates]
    rintro ⟨tx, px⟩ ⟨ty, py⟩ _ hhist
    obtain rfl : tx = ty := hhist.1
    rw [Subsingleton.elim px py]

/-- The natural topology is even `T₀` only when `X*` has at most one point. -/
theorem nonHausdorffFlow_t0Space_iff :
    T0Space (nonHausdorffFlow X x₀).SpaceTime ↔ Subsingleton X := by
  constructor
  · intro h
    exact ⟨fun x y => congrArg nonHausdorffCoord
      (nonHausdorffFlow_inseparable_zero (x₀ := x₀) x y).eq⟩
  · intro h
    have := (nonHausdorffFlow_t2Space_iff (x₀ := x₀)).mpr h
    infer_instance

/-- Example 3.49: if `X*` has two points, the natural topology is not Hausdorff. -/
theorem nonHausdorffFlow_not_t2Space [Nontrivial X] :
    ¬ T2Space (nonHausdorffFlow X x₀).SpaceTime := by
  rw [nonHausdorffFlow_t2Space_iff]
  exact not_subsingleton X

/-! ### The slice inclusions -/

/-- Every slice inclusion is continuous, as in journal Proposition 3.34(b). -/
theorem nonHausdorffFlow_continuous_sliceInclusion (t : Iic (0 : ℝ)) :
    Continuous (fun y : (nonHausdorffFlow X x₀).Slice t =>
      (⟨t, y⟩ : (nonHausdorffFlow X x₀).SpaceTime)) :=
  (nonHausdorffFlow X x₀).continuous_sliceInclusion t
    (isLeftAccumulationTime_Iic (mem_Iic.mp t.2))

/-- Remark 3.35: no slice inclusion `𝒳_t → 𝒳` is an open map, for every `X*`. The base point
`(x*, t)` has the earlier base points in each of its parabolic balls. -/
theorem nonHausdorffFlow_not_isOpenMap_sliceInclusion (t : Iic (0 : ℝ)) :
    ¬ IsOpenMap (fun y : (nonHausdorffFlow X x₀).Slice t =>
      (⟨t, y⟩ : (nonHausdorffFlow X x₀).SpaceTime)) := by
  intro h
  set F := nonHausdorffFlow X x₀
  have hmem : (⟨t, nonHausdorffBase (mem_Iic.mp t.2)⟩ : F.SpaceTime) ∈
      range (fun y : F.Slice t => (⟨t, y⟩ : F.SpaceTime)) := ⟨_, rfl⟩
  obtain ⟨r, hr, hball⟩ := (F.isOpen_natural_iff _).mp h.isOpen_range _ hmem
  have ht0 : (t : ℝ) ≤ 0 := mem_Iic.mp t.2
  have hr2 : (0 : ℝ) < ((r ^ 2 : ℝ≥0) : ℝ) := by exact_mod_cast pow_pos hr 2
  have hb : (t : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.mpr (by linarith)
  set b : Iic (0 : ℝ) := ⟨_, hb⟩
  have hz : (⟨b, nonHausdorffBase (mem_Iic.mp b.2)⟩ : F.SpaceTime) ∈
      F.parabolicBall ⟨t, nonHausdorffBase ht0⟩ r hb := by
    refine ⟨le_rfl, ?_, ?_⟩
    · change (t : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ (t : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ)
      linarith
    · have hk : F.kernelProbability b t (sub_le_self _ (r ^ 2).coe_nonneg)
          (nonHausdorffBase ht0) =
          F.kernelProbability b b le_rfl (nonHausdorffBase (mem_Iic.mp b.2)) := by
        apply Subtype.ext
        change F.kernel b t _ (nonHausdorffBase ht0) =
          F.kernel b b _ (nonHausdorffBase (mem_Iic.mp b.2))
        rw [nonHausdorffFlow_kernel_base, nonHausdorffFlow_kernel_base]
      change wassersteinOnePrimal (F.kernelProbability b t _ (nonHausdorffBase ht0))
        (F.kernelProbability b b le_rfl (nonHausdorffBase (mem_Iic.mp b.2))) < (r : ℝ≥0∞)
      rw [hk, wassersteinOnePrimal_self]
      exact_mod_cast hr
  obtain ⟨y, hy⟩ := hball r hr le_rfl hb hz
  have htime := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hy
  change (t : ℝ) = (t : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) at htime
  linarith

/-- Remark 3.35: the time-zero slice inclusion is open onto its image exactly when `X*` has at
most one point. For two points the natural topology induces the indiscrete topology on `𝒳₀`. -/
theorem nonHausdorffFlow_isOpenMap_rangeFactorization_zero_iff :
    IsOpenMap (rangeFactorization (fun y : (nonHausdorffFlow X x₀).Slice nonHausdorffZero =>
      (⟨nonHausdorffZero, y⟩ : (nonHausdorffFlow X x₀).SpaceTime))) ↔ Subsingleton X := by
  set F := nonHausdorffFlow X x₀
  set ι := fun y : F.Slice nonHausdorffZero => (⟨nonHausdorffZero, y⟩ : F.SpaceTime)
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    by_contra hab
    set pa := nonHausdorffSlicePointZero (x₀ := x₀) a
    set pb := nonHausdorffSlicePointZero (x₀ := x₀) b
    have hne : pa ≠ pb := fun he => hab (congrArg Subtype.val he)
    have hpos : 0 < dist pa pb := dist_pos.mpr hne
    obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp (h _ (Metric.isOpen_ball (x := pa)
      (ε := dist pa pb)))
    have haV : ι pa ∈ V := by
      have : rangeFactorization ι pa ∈ rangeFactorization ι '' Metric.ball pa (dist pa pb) :=
        ⟨pa, Metric.mem_ball_self hpos, rfl⟩
      rw [← hpre] at this
      exact this
    have hbV : ι pb ∈ V :=
      ((nonHausdorffFlow_inseparable_zero (x₀ := x₀) a b).mem_open_iff hV).mp haV
    have hbmem : rangeFactorization ι pb ∈
        rangeFactorization ι '' Metric.ball pa (dist pa pb) := by
      rw [← hpre]
      exact hbV
    obtain ⟨c, hc, hcb⟩ := hbmem
    have hcb' : c = pb := by
      have := congrArg Subtype.val hcb
      simp only [rangeFactorization_coe] at this
      exact eq_of_heq (SpaceTime.mk.inj this).2
    rw [hcb', Metric.mem_ball, dist_comm] at hc
    exact lt_irrefl _ hc
  · intro h
    have : Subsingleton (range ι) := (subsingleton_range ι).coe_sort
    exact fun U _ => isOpen_discrete _

/-- Remark 3.35: the time-zero slice inclusion is a topological embedding exactly when `X*`
has at most one point. -/
theorem nonHausdorffFlow_isEmbedding_sliceInclusion_zero_iff :
    Topology.IsEmbedding (fun y : (nonHausdorffFlow X x₀).Slice nonHausdorffZero =>
      (⟨nonHausdorffZero, y⟩ : (nonHausdorffFlow X x₀).SpaceTime)) ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have hsep := h.isInducing.inseparable_iff.mp (nonHausdorffFlow_inseparable_zero (x₀ := x₀) a b)
    exact congrArg Subtype.val hsep.eq
  · intro h
    exact Topology.IsEmbedding.of_subsingleton _

/-! ### Past continuity at time zero -/

/-- Strict-past kernels collapse every probability measure to the base point. -/
theorem nonHausdorffFlow_kernel_comp_of_lt (s t : Iic (0 : ℝ)) (hst : s < t)
    (μ : ProbabilityMeasure ((nonHausdorffFlow X x₀).Slice t)) :
    (nonHausdorffFlow X x₀).kernel s t hst.le ∘ₘ (μ : Measure _) =
      Measure.dirac (nonHausdorffBase (mem_Iic.mp s.2)) := by
  have hk : (nonHausdorffFlow X x₀).kernel s t hst.le =
      Kernel.const _ (Measure.dirac (nonHausdorffBase (mem_Iic.mp s.2))) := by
    ext y : 1
    rw [nonHausdorffFlow_kernel_of_lt s t hst, Kernel.const_apply]
  rw [hk, Measure.const_comp, measure_univ, one_smul]

/-- Example 4.12, for two distinct points `a ≠ b` of `X*`: the flow is not past continuous at
time zero. The conjugate heat flow ending at the equal-weight pair on `a, b` has mean distance
`d(a, b) / 2` at time zero and `0` at every earlier time. -/
theorem nonHausdorffFlow_not_isPastContinuousAt_zero_of_ne {a b : X} (hab : a ≠ b) :
    ¬ (nonHausdorffFlow X x₀).IsPastContinuousAt nonHausdorffZero := by
  intro h
  set F := nonHausdorffFlow X x₀
  set G := F.restrict (show Iic (0 : ℝ) ∩ Iic ((nonHausdorffZero : Iic (0 : ℝ)) : ℝ) ⊆
    Iic (0 : ℝ) from inter_subset_left)
  have hJI : Iic (0 : ℝ) ⊆ Iic (0 : ℝ) ∩ Iic ((nonHausdorffZero : Iic (0 : ℝ)) : ℝ) :=
    fun x hx => ⟨hx, hx⟩
  set K := G.restrict hJI
  set t₀ : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩
  set pa : K.Slice t₀ := nonHausdorffSlicePointZero (x₀ := x₀) a
  set pb : K.Slice t₀ := nonHausdorffSlicePointZero (x₀ := x₀) b
  set μ := K.conjugateHeatFlowOfTerminal t₀ (fun r => r.property) (uniformPair pa pb)
  have hterm : (μ.probability t₀ : Measure (K.Slice t₀)) = (uniformPair pa pb : Measure _) :=
    congrArg (fun p : ProbabilityMeasure (K.Slice t₀) => (p : Measure (K.Slice t₀)))
      (K.conjugateHeatFlowOfTerminal_terminal t₀ (fun r => r.property) (uniformPair pa pb))
  have hpast (r : Iic (0 : ℝ)) (hr : (r : ℝ) < 0) :
      (μ.probability r : Measure (K.Slice r)) =
        @Measure.dirac (K.Slice r) _ (nonHausdorffBase (x₀ := x₀) (mem_Iic.mp r.2)) :=
    nonHausdorffFlow_kernel_comp_of_lt (x₀ := x₀) ⟨r, r.2⟩ nonHausdorffZero hr (uniformPair pa pb)
  have hK : K.IsHConcentrated 0 :=
    ((nonHausdorffFlow_isHConcentrated (X := X) (x₀ := x₀)).restrict F _).restrict G hJI
  have hfin (r : Iic (0 : ℝ)) :
      metricVariance (μ.probability r : Measure (K.Slice r)) (μ.probability r) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (K.variance_le hK μ μ r t₀ r.property)
    rw [hterm]
    exact ENNReal.add_ne_top.mpr ⟨metricVariance_uniformPair_ne_top pa pb, ENNReal.ofReal_ne_top⟩
  have hc := h (Iic (0 : ℝ)) hJI (show (0 : ℝ) ∈ Iic (0 : ℝ) from mem_Iic.mpr le_rfl) μ hfin
  have hd : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (dist a b / 4) (by positivity)
  set r : Iic (0 : ℝ) := ⟨-δ / 2, mem_Iic.mpr (by linarith)⟩
  have hr : (r : ℝ) < 0 := by
    change -δ / 2 < 0
    linarith
  have hdist : dist r t₀ < δ := by
    change |(-δ / 2) - 0| < δ
    rw [sub_zero, abs_of_neg (by linarith)]
    linarith
  have hbad := hclose hdist
  change dist (metricMeanDistance (μ.probability r : Measure (K.Slice r))
    (μ.probability r)).toReal (metricMeanDistance
      (μ.probability t₀ : Measure (K.Slice t₀)) (μ.probability t₀)).toReal < dist a b / 4 at hbad
  have hzero :
      metricMeanDistance (μ.probability r : Measure (K.Slice r)) (μ.probability r) = 0 := by
    rw [hpast r hr]
    exact metricMeanDistance_dirac_self _
  have hhalf : metricMeanDistance (μ.probability t₀ : Measure (K.Slice t₀)) (μ.probability t₀) =
      edist pa pb / 2 := by
    rw [hterm]
    exact metricMeanDistance_uniformPair pa pb
  rw [hzero, hhalf, ENNReal.toReal_div, edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hbad
  have hpab : dist pa pb = dist a b := rfl
  rw [hpab, ENNReal.toReal_zero, ENNReal.toReal_ofNat, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at hbad
  linarith

/-- Example 4.12: the flow is past continuous at time zero exactly when `X*` has at most one
point. -/
theorem nonHausdorffFlow_isPastContinuousAt_zero_iff :
    (nonHausdorffFlow X x₀).IsPastContinuousAt nonHausdorffZero ↔ Subsingleton X := by
  constructor
  · intro h
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    exact nonHausdorffFlow_not_isPastContinuousAt_zero_of_ne hab h
  · intro h
    exact IsTimeContinuousAt.past _ _
      (isTimeContinuous_of_subsingleton _ (fun _ => inferInstance) _)

/-- Example 4.12: if `X*` has two points, the flow is not past continuous at time zero. -/
theorem nonHausdorffFlow_not_isPastContinuousAt_zero [Nontrivial X] :
    ¬ (nonHausdorffFlow X x₀).IsPastContinuousAt nonHausdorffZero := by
  rw [nonHausdorffFlow_isPastContinuousAt_zero_iff]
  exact not_subsingleton X

end Bamler.MetricFlow
