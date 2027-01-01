/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric
import RicciFlow.Bamler.MetricFlow.FlowBoxMapSpacetime
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-!
# Distances of the flow box: condition (3) of a regular chart, and the slice ball

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (condition (3)) and Theorem 9.12(a). Lane FB-6 of the flow-box plan (scout
S-FLOWBOX) toward the named hypothesis `UnscathedChartRealizationK`
(`Bamler.MetricFlow.ChartRealization`).

Let `S` be an open set of the slice manifold `SliceManifold F t n` (IC-50), `r` a time until which
every point of `S` survives, `Φ_r : S → SliceManifold F r n` the flow-box map (IC-54),
`g'_r = Φ_r^* g_r` the metric of the flow box (FB-5b, `flowBoxMetric`) and
`flowBoxSlice r = toSlice ∘ Φ_r : S → X_r` its slice map. The slice map preserves distances
near every point: `d_r(φ_r a, φ_r b) = d_{g'_r}(a, b)`. This is condition (3) of Definition 9.11
for the flow box, in the exact shape of the field `RegularChart.localIsometry`.

At the base time `t = t(x)`, with carrier the slice ball `U = sliceBallOpens hI hIn hcompat n x A`
(IC-56), the metric of the flow box is the restricted slice metric (`flowBoxMetric_self`) and the
slice map is the inclusion (`flowBoxMap_self`), so IC-56's slice-ball data become the `cover` and
`isCompact_closure` fields of `RegularChart.IsChartOver` for the flow-box chart.

## Main results

- `RicciFlow.Geometry.exists_mem_nhds_riemannianEDistOf_localPullMetric_eq`: an injective local
  diffeomorphism `f` preserves distances near every point from `f^* g` to `g` (generic; a
  DG-exchange candidate, the two-point form of DG's
  `exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range`).
- `SliceManifold.exists_mem_nhds_riemannianEDistOf_flowBoxMetric_eq`: `Φ_r` preserves distances
  near every point, from `d_{g'_r}` to `d_{g_r}`.
- `SliceManifold.exists_mem_nhds_edist_flowBoxSlice_eq`: `d_r(φ_r a, φ_r b) = d_{g'_r}(a, b)` near
  every point (with IC-53's `exists_mem_nhds_edist_toSlice_eq`).
- `SliceManifold.flowBox_localIsometry`: **condition (3) for the flow box**, in the exact shape of
  the field `RegularChart.localIsometry` with `Carrier := S`, `times := J`,
  `metric := flowBoxMetric hI hIn hcompat S` and `slice := fun r => flowBoxSlice …`.
- `SliceManifold.mk_flowBoxSlice_self`: at the base time the flow-box slice point is the point
  itself in space-time (R-FB4's `flowBoxChart_apply_eq`).
- `SliceManifold.exists_mem_riemannianBallOf_flowBoxMetric_sliceBallOpens` (the `cover` field)
  and `SliceManifold.isCompact_closure_riemannianBallOf_flowBoxMetric_sliceBallOpens` (the
  `isCompact_closure` field) for the flow box over `sliceBallOpens` at the time of `x`.

## Proof of the local isometry

Near `Φ_r p`, `d_r` is the distance of the slice metric `g_r` (IC-53). Near `p`, `Φ_r` carries
`d_{g'_r}` to `d_{g_r}`: a `g_r`-ball `B(Φ_r p, R)` lies in the open range of `Φ_r`, and for
`a, b` with `Φ_r a, Φ_r b ∈ B(Φ_r p, R/3)`, the ball `B(Φ_r a, 2R/3)` lies in the range and
contains `Φ_r b`, so DG's `exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range` and
injectivity of `Φ_r` give `d_{g'_r}(a, b) = d_{g_r}(Φ_r a, Φ_r b)`. This follows IC-53's
`RegularChart.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq` for slice maps.
-/

open Set Filter Topology TopologicalSpace Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

section LocalPull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- **An injective local diffeomorphism is a local isometry for the pulled-back distance**: near
every point `p`, `d_g(f a, f b) = d_{f^* g}(a, b)`, where `f^* g` is DG's `localPullMetric`. The
two-point form of DG's `exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range`
(generic; a DG-exchange candidate). -/
theorem exists_mem_nhds_riemannianEDistOf_localPullMetric_eq (g : SmoothRiemannianMetric J M)
    {f : N → M} (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f) (p : N) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g (f a) (f b) = riemannianEDistOf (localPullMetric g f hf) a b := by
  obtain ⟨R, hR, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds g (f p)
    (hf.isOpen_range.mem_nhds (mem_range_self p))
  have hcont : Continuous fun c => riemannianEDistOf g (f p) (f c) :=
    (Geometry.Riemannian.continuous_riemannianEDist g (f p)).comp hf.contMDiff.continuous
  have hR3 : (0 : ℝ) < R / 3 := by positivity
  refine ⟨{c | riemannianEDistOf g (f p) (f c) < ENNReal.ofReal (R / 3)},
    (isOpen_lt hcont continuous_const).mem_nhds ?_, fun a ha b hb => ?_⟩
  · change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hR3
  have hsum : ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * R / 3) = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_add hR3.le (by positivity)]
    congr 1
    ring
  have hsum' : ENNReal.ofReal (R / 3) + ENNReal.ofReal (R / 3) = ENNReal.ofReal (2 * R / 3) := by
    rw [← ENNReal.ofReal_add hR3.le hR3.le]
    congr 1
    ring
  -- the `g`-ball of radius `2R/3` about `f a` lies in the range of `f`
  have hsub : riemannianBallOf g (f a) (2 * R / 3) ⊆ range f := fun x hx => hball <| by
    change riemannianEDistOf _ _ _ < _
    calc riemannianEDistOf g (f p) x
        ≤ riemannianEDistOf g (f p) (f a) + riemannianEDistOf g (f a) x :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * R / 3) := ENNReal.add_lt_add ha hx
      _ = ENNReal.ofReal R := hsum
  have hab : riemannianEDistOf g (f a) (f b) < ENNReal.ofReal (2 * R / 3) :=
    calc riemannianEDistOf g (f a) (f b)
        ≤ riemannianEDistOf g (f a) (f p) + riemannianEDistOf g (f p) (f b) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (R / 3) + ENNReal.ofReal (R / 3) :=
          ENNReal.add_lt_add (by rw [riemannianEDistOf_comm]; exact ha) hb
      _ = ENNReal.ofReal (2 * R / 3) := hsum'
  obtain ⟨w, hw, hd⟩ :=
    exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range g hf hinj a hsub hab
  obtain rfl := hinj hw
  exact hd.symm

end LocalPull

end RicciFlow.Geometry

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace SliceManifold

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The flow-box map is a local isometry for the distances** (lane FB-6): near every point `p`
of `S`, `d_{g_r}(Φ_r a, Φ_r b) = d_{g'_r}(a, b)`, where `g'_r = Φ_r^* g_r` is the metric of the
flow box and `g_r = SliceManifold.metric F r n`. -/
theorem exists_mem_nhds_riemannianEDistOf_flowBoxMetric_eq (S : Opens (SliceManifold F t n))
    (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (p : S) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr a)
          (flowBoxMap hI hIn hcompat S r hr b) =
        riemannianEDistOf (flowBoxMetric hI hIn hcompat S r) a b := by
  rw [flowBoxMetric_eq hI hIn hcompat S r hr]
  exact exists_mem_nhds_riemannianEDistOf_localPullMetric_eq _ _
    (injective_flowBoxMap hI hIn hcompat S r hr) p

/-- **The flow-box slice map preserves distances near every point** (lane FB-6): for a time
`r ∈ I` until which every point of `S` survives, every `p ∈ S` has a neighbourhood on which
`d_r(φ_r a, φ_r b) = d_{g'_r}(a, b)`, with `φ_r = flowBoxSlice … r` and `g'_r` the metric of the
flow box. Near `Φ_r p` the distance `d_r` is that of the slice metric (IC-53's
`exists_mem_nhds_edist_toSlice_eq`), and near `p` the map `Φ_r` carries `d_{g'_r}` to it
(`exists_mem_nhds_riemannianEDistOf_flowBoxMetric_eq`). -/
theorem exists_mem_nhds_edist_flowBoxSlice_eq (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hrI : r ∈ I)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (p : S) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (flowBoxSlice hI hIn hcompat S r hrI hr a) (flowBoxSlice hI hIn hcompat S r hrI hr b) =
        riemannianEDistOf (flowBoxMetric hI hIn hcompat S r) a b := by
  obtain ⟨U₁, hU₁, h₁⟩ := exists_mem_nhds_edist_toSlice_eq hrI (flowBoxMap hI hIn hcompat S r hr p)
  obtain ⟨U₂, hU₂, h₂⟩ :=
    exists_mem_nhds_riemannianEDistOf_flowBoxMetric_eq hI hIn hcompat S r hr p
  refine ⟨flowBoxMap hI hIn hcompat S r hr ⁻¹' U₁ ∩ U₂, inter_mem
    ((contMDiff_flowBoxMap hI hIn hcompat S r hr).continuous.continuousAt.preimage_mem_nhds hU₁)
    hU₂, fun a ha b hb => ?_⟩
  exact (h₁ _ ha.1 _ hb.1).trans (h₂ a ha.2 b hb.2)

/-- **Condition (3) for the flow box** (lane FB-6): if every point of the open set `S` survives
until every time of `J ⊆ I`, then every slice map `φ_r = flowBoxSlice … r`, `r ∈ J`, is a local
isometry from `(S, d_{g'_r})` to `(X_r, d_r)`, with `g'_r = flowBoxMetric hI hIn hcompat S r`. This
is the exact shape of the field `RegularChart.localIsometry` with `Carrier := S`, `times := J`,
`metric := flowBoxMetric hI hIn hcompat S` and
`slice := fun r => flowBoxSlice hI hIn hcompat S r (hJI r.2) _`. -/
theorem flowBox_localIsometry (S : Opens (SliceManifold F t n)) {J : Set ℝ} (hJI : J ⊆ I)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    ∀ (r : J) (p : S), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (flowBoxSlice hI hIn hcompat S r (hJI r.2) (fun y hy => hsurv y hy r.2) a)
          (flowBoxSlice hI hIn hcompat S r (hJI r.2) (fun y hy => hsurv y hy r.2) b) =
        riemannianEDistOf (I := 𝓡 n) (flowBoxMetric hI hIn hcompat S r) a b :=
  fun r p => exists_mem_nhds_edist_flowBoxSlice_eq hI hIn hcompat S r (hJI r.2) _ p

/-- **At the base time the flow-box slice point is the point itself** (R-FB4's
`flowBoxChart_apply_eq`): `(t, flowBoxSlice … t y) = y` in space-time (`mk_flowBoxSlice` and
`flowBoxMap_self`). -/
theorem mk_flowBoxSlice_self (S : Opens (SliceManifold F t n)) (htI : t ∈ I)
    (ht : ∀ y ∈ S, t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) :
    (⟨⟨t, htI⟩, flowBoxSlice hI hIn hcompat S t htI ht y⟩ : F.SpaceTime) =
      (((y : SliceManifold F t n) : F.regularPart) : F.SpaceTime) :=
  (mk_flowBoxSlice hI hIn hcompat S t htI ht y).trans
    (congrArg (fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime))
      (flowBoxMap_self hI hIn hcompat S ht y))

/-- **The `cover` field of `IsChartOver` for the flow box** (lane FB-6): over the slice ball
`U = sliceBallOpens hI hIn hcompat n x A` of the slice manifold at the time `t(x)` of `x`, with
centre `p` over `x`, every point `z` of the slice ball `B(x, A)` of the regular-part spacetime is
the time-`t(x)` flow-box slice point of some `w ∈ U` with `d_{g'_{t(x)}}(p, w) < A`. At the base
time `g'_{t(x)}` is the restricted slice metric (`flowBoxMetric_self`), so this is IC-56's
`exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens` read through `mk_flowBoxSlice_self`. -/
theorem exists_mem_riemannianBallOf_flowBoxMetric_sliceBallOpens {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A : ℝ} (p : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀)
    (htI : ((x : F.SpaceTime).time : ℝ) ∈ I)
    (ht : ∀ y ∈ sliceBallOpens hI hIn hcompat n x A,
      ((x : F.SpaceTime).time : ℝ) ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
        (y : F.regularPart)) :
    ∀ z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
      ∃ w ∈ riemannianBallOf (flowBoxMetric hI hIn hcompat (sliceBallOpens hI hIn hcompat n x A)
          ((x : F.SpaceTime).time : ℝ)) p A,
        (⟨⟨_, htI⟩, flowBoxSlice hI hIn hcompat (sliceBallOpens hI hIn hcompat n x A) _ htI ht w⟩ :
          F.SpaceTime) = z := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ :=
    exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens hI hIn hcompat hx₀ p hp z hz
  refine ⟨w, ?_, (mk_flowBoxSlice_self hI hIn hcompat _ htI ht w).trans
    (congrArg Subtype.val hwz)⟩
  rw [flowBoxMetric_self]
  exact hw

/-- **The `isCompact_closure` field of `IsChartOver` for the flow box** (lane FB-6): if
`P(x; A, -T⁻, T⁺)` is unscathed and `a < A`, the ball of radius `a` about the centre `p` over `x`
for the time-`t(x)` metric of the flow box over `U = sliceBallOpens hI hIn hcompat n x A` has
compact closure in `U`. At the base time `g'_{t(x)}` is the restricted slice metric
(`flowBoxMetric_self`), so this is IC-56's
`isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens`. -/
theorem isCompact_closure_riemannianBallOf_flowBoxMetric_sliceBallOpens {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A Tm Tp : ℝ} (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp)
    (p : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀) {a : ℝ} (ha : a < A) :
    IsCompact (closure (riemannianBallOf (flowBoxMetric hI hIn hcompat
      (sliceBallOpens hI hIn hcompat n x A) ((x : F.SpaceTime).time : ℝ)) p a)) := by
  rw [flowBoxMetric_self]
  exact isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens hI hIn hcompat hx₀ h p hp ha

end SliceManifold

end Bamler.MetricFlow

end
