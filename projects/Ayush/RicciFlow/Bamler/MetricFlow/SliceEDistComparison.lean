/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-!
# The chain distance of the regular-part spacetime is the distance of the slice metric

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.2
and Theorem 9.12(a). The single-time part of lane FB-6 of the flow-box plan (scout S-FLOWBOX)
toward the named hypothesis `UnscathedChartRealizationK` (R-FBP advisories A1 and A5).

Let `𝓢 = F.regularPartSpacetime hI hIn hcompat` be the regular part as a Ricci flow spacetime.
On one slice manifold `SliceManifold F t n` (IC-50) with its metric
`g_t = SliceManifold.metric F t n` (IC-51), the chain distance `𝓢.sliceEDist t` of Definition 9.2
(IC-49) is the Riemannian distance `d_{g_t} = riemannianEDistOf g_t`.

## Main results

- `RicciFlow.Geometry.riemannianEDistOf_map_le_of_locally_le`: a map between Riemannian manifolds
  that is locally `1`-Lipschitz for the Riemannian distances is globally `1`-Lipschitz (generic;
  a DG-exchange candidate).
- `RegularChart.riemannianEDistOf_sliceMetric_le`: every admissible slice map `ι_φ` is globally
  `1`-Lipschitz from `d_{g'_{φ,t}}` to `d_{g_t}`.
- `SliceManifold.sliceEDist_le_riemannianEDistOf`: `𝓢.sliceEDist t z w ≤ d_{g_t}(z, w)`
  (direction (a); R-FBP's proof).
- `SliceManifold.riemannianEDistOf_le_sliceEDist`: `d_{g_t}(z, w) ≤ 𝓢.sliceEDist t z w`
  (direction (b), the converse asked for by R-FB01), by induction along chains: consecutive points
  of a chain of finite length share an atlas chart, so the chain stays in `SliceManifold F t n`
  (`SliceManifold.exists_val_eq_of_chartSliceEDist_lt_top`).
- `SliceManifold.sliceEDist_eq_riemannianEDistOf`: the equality.
- `SliceManifold.edist_toSlice_le_riemannianEDistOf`: `d_t ≤ d_{g_t}` on the slice manifold,
  with no hypothesis. With IC-53's local equality (`exists_mem_nhds_edist_toSlice_eq`) and the
  pre-existing `edist_le_sliceEDist_regularPartSpacetime` this is what holds for `d_t`: `d_t` is
  locally equal to `d_{g_t} = sliceEDist` and globally at most it. A global equality is not
  claimed.
- Slice balls, for `x₀` over `x`: `SliceManifold.preimage_sliceBall_eq_riemannianBallOf` (the slice
  ball `B(x, A)` read in the slice manifold is the `g_t`-ball); for its open set
  `U = SliceManifold.sliceBallOpens hI hIn hcompat n x A` with the restricted metric
  `g_t.restrictOpen U`, every point has restricted distance `< A` from the centre
  (`riemannianEDistOf_restrictOpen_sliceBallOpens_lt`), which gives the `cover` field of
  `RegularChart.IsChartOver` read in `U`
  (`exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens`), and, for an unscathed
  `P(x; A, -T⁻, T⁺)`, the restricted balls of radius `a < A` have compact closure in `U` (the
  `isCompact_closure` field read in `U`:
  `isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens`).
- `SliceManifold.toSlice_eq_iff` (R-FBP advisory A5; R-FBP's proof).

## Credits

`sliceEDist_le_riemannianEDistOf` and `toSlice_eq_iff` are R-FBP's consumer proofs
(the project notes). The chain induction follows
`edist_le_sliceEDist_regularPartSpacetime` (`ChartRealization`).
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

section Lipschitz

open scoped Bundle

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [RegularSpace N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **A locally `1`-Lipschitz map between Riemannian manifolds is `1`-Lipschitz** for the
Riemannian distances: if every point has a neighbourhood on which
`d_h(f a, f b) ≤ d_g(a, b)`, then `d_h(f x, f y) ≤ d_g(x, y)` for all `x, y`.
`edist_le_riemannianEDistOf_of_locally_le` with the target carrying the extended pseudometric of
`h` (Mathlib's `PseudoEMetricSpace.ofRiemannianMetric`, whose topology is the given one). -/
theorem riemannianEDistOf_map_le_of_locally_le (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) {f : M → N}
    (hf : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf h (f a) (f b) ≤ riemannianEDistOf g a b) (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y := by
  let : Bundle.RiemannianBundle (fun z : N => TangentSpace J z) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E' (fun z : N => TangentSpace J z) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace N := .ofRiemannianMetric J N
  exact edist_le_riemannianEDistOf_of_locally_le (f := f) g hf x y

end Lipschitz

end RicciFlow.Geometry

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace RegularChart

/-- **Slice maps are `1`-Lipschitz into the slice manifold** (R-FBP advisory A1, first step of
direction (b)): for an admissible regular chart `φ` (`t ∈ φ.openTimes`, `dim φ = n`),
`d_{g_t}(ι_φ a, ι_φ b) ≤ d_{g'_{φ,t}}(a, b)` for all chart points `a, b`. The slice map is a
local isometry (`exists_mem_nhds_riemannianEDistOf_sliceMetric_eq`). -/
theorem riemannianEDistOf_sliceMetric_le (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a b : φ.Carrier) :
    riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
        (φ.toSliceManifold ht hn b) ≤
      riemannianEDistOf (φ.metric t) a b :=
  riemannianEDistOf_map_le_of_locally_le (φ.metric t) (SliceManifold.metric F t n)
    (fun p => (φ.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq ht hn p).imp
      fun _ ⟨hU, h⟩ => ⟨hU, fun a ha b hb => (h a ha b hb).le⟩) a b

end RegularChart

namespace SliceManifold

section Comparison

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **One link of a chain stays in the slice manifold**: if the one-chart distance at time `t`
from a point `z` of `SliceManifold F t n` to a regular point `y` is finite, then `y` lies in
`SliceManifold F t n` (one atlas chart contains both points in its time-`t` slice, and the
dimension is constant on the slice manifold). -/
theorem exists_val_eq_of_chartSliceEDist_lt_top (z : SliceManifold F t n) {y : F.regularPart}
    (h : (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t z y < ⊤) :
    ∃ w : SliceManifold F t n, (w : F.regularPart) = y := by
  obtain ⟨_, ⟨φ, rfl⟩, a, b, ⟨s, hsφ⟩, hs, ha, hb⟩ :=
    RicciFlowSpacetime.exists_chart_of_chartSliceEDist_lt_top h
  obtain rfl : s = t := hs
  have hdim : φ.dim = n := z.dim_eq_of_toSpaceTime_eq φ hsφ.1 (congrArg Subtype.val ha)
  exact ⟨φ.toSliceManifold hsφ hdim b, hb⟩

/-- **A chain of finite length stays in the slice manifold**: if `𝓢.sliceEDist t z y < ∞` for a
point `z` of `SliceManifold F t n`, then `y` lies in `SliceManifold F t n`. -/
theorem exists_val_eq_of_sliceEDist_lt_top (z : SliceManifold F t n) {y : F.regularPart}
    (h : (F.regularPartSpacetime hI hIn hcompat).sliceEDist t z y < ⊤) :
    ∃ w : SliceManifold F t n, (w : F.regularPart) = y := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 h
  clear h
  induction l generalizing z with
  | nil => exact exists_val_eq_of_chartSliceEDist_lt_top hI hIn hcompat z hl
  | cons x l ih =>
    rw [RicciFlowSpacetime.chainEDist, ENNReal.add_lt_top] at hl
    obtain ⟨w, rfl⟩ := exists_val_eq_of_chartSliceEDist_lt_top hI hIn hcompat z hl.1
    exact ih w hl.2

/-- **Direction (b) for one chart**: on the slice manifold, the distance of the slice metric is at
most the one-chart distance of the regular-part spacetime
(`RegularChart.riemannianEDistOf_sliceMetric_le` in each chart competing in its infimum). -/
theorem riemannianEDistOf_le_chartSliceEDist (z w : SliceManifold F t n) :
    riemannianEDistOf (metric F t n) z w ≤
      (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t z w := by
  refine le_iInf₂ fun φ' hφ' => le_iInf fun a => le_iInf fun b => le_iInf fun s =>
    le_iInf fun hs => le_iInf fun ha => le_iInf fun hb => ?_
  obtain ⟨φ, rfl⟩ := hφ'
  obtain ⟨s, hsφ⟩ := s
  obtain rfl : s = t := hs
  have hdim : φ.dim = n := z.dim_eq_of_toSpaceTime_eq φ hsφ.1 (congrArg Subtype.val ha)
  obtain rfl : φ.toSliceManifold hsφ hdim a = z := ext ha
  obtain rfl : φ.toSliceManifold hsφ hdim b = w := ext hb
  exact φ.riemannianEDistOf_sliceMetric_le hsφ hdim a b

/-- **Direction (b) along a chain**: the distance of the slice metric between two points of the
slice manifold is at most the length of every chain of the regular-part spacetime joining them. -/
theorem riemannianEDistOf_le_chainEDist (z : SliceManifold F t n) (l : List F.regularPart)
    (w : SliceManifold F t n) :
    riemannianEDistOf (metric F t n) z w ≤
      (F.regularPartSpacetime hI hIn hcompat).chainEDist t z l w := by
  induction l generalizing z with
  | nil => exact riemannianEDistOf_le_chartSliceEDist hI hIn hcompat z w
  | cons y l ih =>
    rw [RicciFlowSpacetime.chainEDist]
    rcases eq_top_or_lt_top ((F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t z y) with
      h | h
    · rw [h, top_add]
      exact le_top
    · obtain ⟨y', rfl⟩ := exists_val_eq_of_chartSliceEDist_lt_top hI hIn hcompat z h
      exact (riemannianEDistOf_triangle _ z y' w).trans
        (add_le_add (riemannianEDistOf_le_chartSliceEDist hI hIn hcompat z y') (ih y'))

/-- **Direction (b): the distance of the slice metric is at most the chain distance** (the
converse asked for by R-FB01): `d_{g_t}(z, w) ≤ 𝓢.sliceEDist t z w` on `SliceManifold F t n`. -/
theorem riemannianEDistOf_le_sliceEDist (z w : SliceManifold F t n) :
    riemannianEDistOf (metric F t n) z w ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceEDist t z w :=
  le_iInf fun l => riemannianEDistOf_le_chainEDist hI hIn hcompat z l w

/-- **Direction (a): the chain distance is at most the distance of the slice metric**
(R-FBP advisory A1; R-FBP's consumer proof): `𝓢.sliceEDist t z w ≤ d_{g_t}(z, w)` on
`SliceManifold F t n`. The inclusion into the slice space of `𝓢` is locally `1`-Lipschitz (in
an admissible chart, `sliceEDist_le` and IC-53's local isometry), hence globally
(`edist_le_riemannianEDistOf_of_locally_le`). -/
theorem sliceEDist_le_riemannianEDistOf (z w : SliceManifold F t n) :
    (F.regularPartSpacetime hI hIn hcompat).sliceEDist t (z : F.regularPart) (w : F.regularPart) ≤
      riemannianEDistOf (metric F t n) z w := by
  let f : SliceManifold F t n → (F.regularPartSpacetime hI hIn hcompat).SliceSpace t :=
    fun z => (F.regularPartSpacetime hI hIn hcompat).toSliceSpace
      (toSpacetimeSlice hI hIn hcompat z)
  refine edist_le_riemannianEDistOf_of_locally_le (metric F t n) (f := f) (fun p => ?_) z w
  obtain ⟨φ, h, a, rfl⟩ := p.exists_eq_toSliceManifold
  obtain ⟨U₁, hU₁, hd⟩ := φ.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq h.1 h.2 a
  refine ⟨φ.toSliceManifold h.1 h.2 '' U₁, ?_, ?_⟩
  · rw [← (φ.isOpenEmbedding_toSliceManifold h.1 h.2).map_nhds_eq a]
    exact image_mem_map hU₁
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [hd b hb c hc]
    exact (F.regularPartSpacetime hI hIn hcompat).sliceEDist_le (φ := φ.toRegularPartChart)
      ⟨φ, rfl⟩ b c ⟨t, h.1⟩ rfl

/-- **The chain distance of the regular-part spacetime is the distance of the slice metric**
(lane FB-6): `𝓢.sliceEDist t z w = d_{g_t}(z, w)` for all points `z, w` of `SliceManifold F t n`,
`g_t = SliceManifold.metric F t n`. -/
theorem sliceEDist_eq_riemannianEDistOf (z w : SliceManifold F t n) :
    (F.regularPartSpacetime hI hIn hcompat).sliceEDist t (z : F.regularPart) (w : F.regularPart) =
      riemannianEDistOf (metric F t n) z w :=
  le_antisymm (sliceEDist_le_riemannianEDistOf hI hIn hcompat z w)
    (riemannianEDistOf_le_sliceEDist hI hIn hcompat z w)

end Comparison

/-- **`d_t ≤ d_{g_t}` on the slice manifold**, with no hypothesis: the distance of the metric flow
between the slice points of `z, w` is at most the distance of the slice metric. IC-53's local
equality (`exists_mem_nhds_edist_toSlice_eq`) globalizes to this inequality
(`edist_le_riemannianEDistOf_of_locally_le`). -/
theorem edist_toSlice_le_riemannianEDistOf (ht : t ∈ I) (z w : SliceManifold F t n) :
    edist (toSlice ht z) (toSlice ht w) ≤ riemannianEDistOf (metric F t n) z w :=
  edist_le_riemannianEDistOf_of_locally_le _
    (fun p => (exists_mem_nhds_edist_toSlice_eq ht p).imp
      fun _ ⟨hU, h⟩ => ⟨hU, fun a ha b hb => (h a ha b hb).le⟩) z w

/-- **The slice point of a point of the slice manifold** (R-FBP advisory A5; R-FBP's consumer
proof): `toSlice ht z = y` exactly when the space-time point of `z` is `(t, y)`. -/
theorem toSlice_eq_iff (ht : t ∈ I) (z : SliceManifold F t n) (y : F.Slice ⟨t, ht⟩) :
    toSlice ht z = y ↔ ((z : F.regularPart) : F.SpaceTime) = ⟨⟨t, ht⟩, y⟩ := by
  rw [← mk_toSlice ht z]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact eq_of_heq (SpaceTime.mk.inj h).2

section SliceBall

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The slice ball `B(x, A)` of the regular-part spacetime as an open subset of the slice
manifold** of the time of `x`, in dimension `n` (open by `isOpen_preimage_sliceBall`). This is the
carrier `U` of the flow box at the time of `x`. -/
def sliceBallOpens (n : ℕ) (x : F.regularPart) (A : ℝ) :
    TopologicalSpace.Opens (SliceManifold F ((x : F.SpaceTime).time : ℝ) n) :=
  ⟨val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
    isOpen_preimage_sliceBall hI hIn hcompat x A⟩

/-- The points of `sliceBallOpens` are the points of the slice manifold in the slice ball. -/
@[simp] theorem coe_sliceBallOpens (n : ℕ) (x : F.regularPart) (A : ℝ) :
    (sliceBallOpens hI hIn hcompat n x A : Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) =
      val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x A :=
  rfl

/-- **The slice ball read in the slice manifold is the ball of the slice metric** (lane FB-6): for
a point `x₀` of `SliceManifold F t(x) n` over `x`, the points of the slice manifold in `B(x, A)`
are the points of the `g_t`-ball `B_{g_t}(x₀, A)` (`sliceEDist_eq_riemannianEDistOf`). -/
theorem preimage_sliceBall_eq_riemannianBallOf {x : F.regularPart}
    (x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) (hx₀ : (x₀ : F.regularPart) = x)
    (A : ℝ) :
    (val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x A :
        Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) =
      riemannianBallOf (metric F ((x : F.SpaceTime).time : ℝ) n) x₀ A := by
  ext z
  have h := sliceEDist_eq_riemannianEDistOf hI hIn hcompat x₀ z
  rw [hx₀] at h
  constructor
  · rintro ⟨-, hz⟩
    exact h.symm.trans_lt hz
  · intro hz
    exact ⟨z.time_val, h.trans_lt hz⟩

/-- The centre lies in `sliceBallOpens` when `A > 0`. -/
theorem mem_sliceBallOpens_self {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A : ℝ} (hA : 0 < A) : x₀ ∈ sliceBallOpens hI hIn hcompat n x A := by
  rw [← SetLike.mem_coe, coe_sliceBallOpens, mem_preimage, hx₀]
  exact (F.regularPartSpacetime hI hIn hcompat).mem_sliceBall_self hA

/-- **Restricted distances from the centre** (lane FB-6, toward `IsChartOver.cover`): on
`U = sliceBallOpens hI hIn hcompat n x A` with the restriction of the slice metric, every point is
at distance `< A` from the centre `x₀` over `x`. A near-minimizing curve of `g_t` from the centre
to a point of `B_{g_t}(x₀, A) = U` stays in `U` (DG's
`riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset`). -/
theorem riemannianEDistOf_restrictOpen_sliceBallOpens_lt {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A : ℝ} (p q : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀) :
    riemannianEDistOf ((metric F ((x : F.SpaceTime).time : ℝ) n).restrictOpen
      (sliceBallOpens hI hIn hcompat n x A)) p q < ENNReal.ofReal A := by
  have heq := preimage_sliceBall_eq_riemannianBallOf hI hIn hcompat x₀ hx₀ A
  have hq : (q : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) ∈
      (val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x A :
        Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) := q.2
  rw [heq] at hq
  refine Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset _ _ p q
    ?_ ?_
  · rw [hp, ← heq]
    exact subset_rfl
  · rw [hp]
    exact hq

/-- **The `cover` field of `IsChartOver`, read in `U`** (lane FB-6): every point `z` of the slice
ball `B(x, A)` of the regular-part spacetime is a point of `U = sliceBallOpens hI hIn hcompat n x A`
at restricted distance `< A` from the centre. -/
theorem exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A : ℝ} (p : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀) :
    ∀ z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
      ∃ w ∈ riemannianBallOf ((metric F ((x : F.SpaceTime).time : ℝ) n).restrictOpen
          (sliceBallOpens hI hIn hcompat n x A)) p A,
        ((w : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) : F.regularPart) = z := by
  intro z hz
  have hfin : (F.regularPartSpacetime hI hIn hcompat).sliceEDist ((x : F.SpaceTime).time : ℝ)
      (x₀ : F.regularPart) z < ⊤ := by
    rw [hx₀]
    exact hz.2.trans ENNReal.ofReal_lt_top
  obtain ⟨w, hw⟩ := exists_val_eq_of_sliceEDist_lt_top hI hIn hcompat x₀ hfin
  have hwU : w ∈ sliceBallOpens hI hIn hcompat n x A := by
    rw [← SetLike.mem_coe, coe_sliceBallOpens, mem_preimage, hw]
    exact hz
  exact ⟨⟨w, hwU⟩, riemannianEDistOf_restrictOpen_sliceBallOpens_lt hI hIn hcompat hx₀ p _ hp, hw⟩

/-- **The `isCompact_closure` field of `IsChartOver`, read in `U`** (lane FB-6): if
`P(x; A, -T⁻, T⁺)` is unscathed in the regular-part spacetime and `a < A`, the ball of radius `a`
about the centre for the restricted metric on `U = sliceBallOpens hI hIn hcompat n x A` has compact
closure in `U`. It lies in the slice ball `B(x, a)` (restriction does not decrease distances, and
`B(x, a)` is the `g_t`-ball), whose closure in the slice is compact and inside `B(x, A)`
(`IsUnscathed.isCompact_closure_of_lt`), hence inside `U`. -/
theorem isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens {x : F.regularPart}
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x)
    {A Tm Tp : ℝ} (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp)
    (p : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀) {a : ℝ} (ha : a < A) :
    IsCompact (closure (riemannianBallOf ((metric F ((x : F.SpaceTime).time : ℝ) n).restrictOpen
      (sliceBallOpens hI hIn hcompat n x A)) p a)) := by
  obtain ⟨hK, hKA⟩ := h.isCompact_closure_of_lt ha
  have hι := isOpenEmbedding_toSpacetimeSlice (F := F) (t := ((x : F.SpaceTime).time : ℝ))
    (n := n) hI hIn hcompat
  -- the closure of the smaller ball lies in the image of the slice manifold
  have hKr : closure (((↑) : (F.regularPartSpacetime hI hIn hcompat).slice
      ((F.regularPartSpacetime hI hIn hcompat).time x) → F.regularPart) ⁻¹'
        (F.regularPartSpacetime hI hIn hcompat).sliceBall x a) ⊆
      range (toSpacetimeSlice (F := F) (t := ((x : F.SpaceTime).time : ℝ)) (n := n) hI hIn
        hcompat) := by
    intro y hy
    have hfin : (F.regularPartSpacetime hI hIn hcompat).sliceEDist ((x : F.SpaceTime).time : ℝ)
        (x₀ : F.regularPart) y < ⊤ := by
      rw [hx₀]
      exact (hKA hy).2.trans ENNReal.ofReal_lt_top
    obtain ⟨w, hw⟩ := exists_val_eq_of_sliceEDist_lt_top hI hIn hcompat x₀ hfin
    exact ⟨w, Subtype.ext hw⟩
  have hK' := hι.isInducing.isCompact_preimage' hK hKr
  have hKU : ∀ w ∈ toSpacetimeSlice hI hIn hcompat ⁻¹' closure (((↑) :
      (F.regularPartSpacetime hI hIn hcompat).slice
        ((F.regularPartSpacetime hI hIn hcompat).time x) → F.regularPart) ⁻¹'
          (F.regularPartSpacetime hI hIn hcompat).sliceBall x a),
      w ∈ sliceBallOpens hI hIn hcompat n x A := fun w hw => hKA hw
  -- its trace on `U` is compact and closed in `U`, and contains the restricted ball
  have hK'' := (IsInducing.subtypeVal (t := (sliceBallOpens hI hIn hcompat n x A :
    Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)))).isCompact_preimage' hK'
      fun w hw => ⟨⟨w, hKU w hw⟩, rfl⟩
  refine hK''.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (IsClosed.preimage continuous_subtype_val
      (IsClosed.preimage hι.continuous isClosed_closure)))
  intro q hq
  have h1 : riemannianEDistOf (metric F ((x : F.SpaceTime).time : ℝ) n) x₀ q <
      ENNReal.ofReal a := by
    rw [← hp]
    exact (riemannianEDistOf_le_restrictOpen _ _ p q).trans_lt hq
  have h2 : (q : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) ∈
      (val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x a :
        Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) := by
    rw [preimage_sliceBall_eq_riemannianBallOf hI hIn hcompat x₀ hx₀ a]
    exact h1
  exact subset_closure h2

end SliceBall

end SliceManifold

end Bamler.MetricFlow

end
