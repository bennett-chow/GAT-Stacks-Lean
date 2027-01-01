/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceManifold
import DifferentialGeometry.Geometry.Metric.Pullback.LocalDistance

/-!
# The time-`t` metric on the slice manifold

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
journal Theorem 9.12(a): the time slice `R_t` of the regular part is a smooth Riemannian
manifold, whose metric pulls back to `g'_{φ,t}` along the slice map of every regular chart `φ`.

Let `F` be a metric flow, `t ∈ ℝ` and `n ∈ ℕ`. For a regular chart `φ` with `t ∈ φ.openTimes` and
`dim φ = n`, write `ι_φ = φ.toSliceManifold ht hn : M'_φ → SliceManifold F t n` for its slice map
(a smooth local diffeomorphism, `RegularChart.isLocalDiffeomorph_toSliceManifold`).

## Main definitions

- `RegularChart.sliceInner φ ht hn a`: the inner product `g'_{φ,t}(a)` transported to the tangent
  space of the slice manifold at `ι_φ(a)` by the inverse of the differential `Dι_φ(a)`.
- `SliceManifold.metric F t n`: the Riemannian metric of `SliceManifold F t n`, defined at `z` by
  the transported inner product of the regular chart chosen at `z`
  (`SliceManifold.regularChartAt`, `SliceManifold.pointAt`).

## Main results

- `RegularChart.sliceInner_eq_sliceInner`: **chart independence**, the transported inner products
  of two regular charts through the same point agree (slice transitions are isometries,
  `RegularChart.exists_eqOn_sliceTransition`, and the chain rule).
- `RegularChart.inner_sliceMetric_toSliceManifold`: **the pullback identity**
  `ι_φ^* g_t = g'_{φ,t}`, for every admissible regular chart, not only the chosen ones;
  `RegularChart.localPullMetric_sliceMetric`: the same as an equality of metrics, so every slice
  map is a local isometry onto its open image.
- `SliceManifold.eq_metric_of_inner_toSliceManifold` and
  `SliceManifold.eq_metric_of_localPullMetric_eq`: the metric is the only smooth Riemannian metric
  with the pullback identity.
- `RegularChart.exists_riemannianEDistOf_sliceMetric_eq`: on a slice-metric ball inside the image
  of a slice map, slice-metric distances from the centre are chart distances.
- `RegularChart.inner_localPullMetric_sliceMetric_of_eventuallyEq`: the pullback of the slice
  metric by a local diffeomorphism `f` with `f = ι_ψ ∘ θ` near `x` is `θ^* g'_{ψ,t}` at `x`.

## Encoding notes

- The metric is defined pointwise through the chosen chart and its smoothness is read in every
  slice map (`SliceManifold.contMDiff_iff_comp_toSliceManifold`): along `ι_φ` the metric applied
  to two smooth vector fields is `g'_{φ,t}` applied to their pullbacks
  (`VectorField.mpullback`), which are smooth because `ι_φ` has invertible differentials. No
  gluing of local metrics over open sets and no inverse of a slice map off its image are used.
- No compatibility of charts (`hcompat`) is used: only the slice transitions at the single time
  `t`, which are smooth isometries by the local Myers–Steenrod theorem.
-/

open Set Filter Topology Manifold Bundle
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

namespace RegularChart

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- The differential of a slice map is invertible at every point (`ι_φ` is a local
diffeomorphism). -/
theorem isInvertible_mfderiv_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) :
    (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).IsInvertible :=
  (φ.isLocalDiffeomorph_toSliceManifold ht hn).isInvertible_mfderiv (by simp) a

/-- **The inner product of `g'_{φ,t}` at `a` transported to the slice manifold** at `ι_φ(a)`:
`(u, u') ↦ g'_{φ,t}(a)(Dι_φ(a)⁻¹ u, Dι_φ(a)⁻¹ u')`. -/
def sliceInner (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier) :
    TangentSpace (𝓡 n) (φ.toSliceManifold ht hn a) →L[ℝ]
      TangentSpace (𝓡 n) (φ.toSliceManifold ht hn a) →L[ℝ] ℝ :=
  ((φ.metric t).inner a).bilinearComp
    (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse
    (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse

/-- The transported inner product, evaluated. -/
theorem sliceInner_apply (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (a : φ.Carrier) (u u' : TangentSpace (𝓡 n) (φ.toSliceManifold ht hn a)) :
    φ.sliceInner ht hn a u u' = (φ.metric t).inner a
      ((mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse u)
      ((mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse u') :=
  rfl

/-- **Chart independence, pullback form.** If `ι_φ(a) = ι_ψ(b)`, the transported inner product of
`ψ` at `b` pulls back by `Dι_φ(a)` to `g'_{φ,t}(a)`. On a neighbourhood of `a`, `ι_φ = ι_ψ ∘ χ`
for an isometric slice transition `χ` with `χ(a) = b`, so `Dι_φ(a) = Dι_ψ(b) ∘ Dχ(a)`. -/
theorem sliceInner_mfderiv_toSliceManifold (φ ψ : F.RegularChart) (htφ : t ∈ φ.openTimes)
    (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n) {a : φ.Carrier} {b : ψ.Carrier}
    (h : φ.toSliceManifold htφ hφ a = ψ.toSliceManifold htψ hψ b)
    (v w : TangentSpace (𝓡 φ.dim) a) :
    ψ.sliceInner htψ hψ b (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold htφ hφ) a v)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold htφ hφ) a w) = (φ.metric t).inner a v w := by
  have : Nonempty ψ.Carrier := ⟨b⟩
  obtain ⟨χ, U, hU, haU, hι, -, hdiff, hiso⟩ :=
    exists_eqOn_sliceTransition φ ψ htφ htψ hφ hψ (a := a) ⟨b, h.symm⟩
  obtain rfl : χ a = b := ψ.injective_toSliceManifold htψ hψ ((hι a haU).symm.trans h)
  have hev : φ.toSliceManifold htφ hφ =ᶠ[𝓝 a] ψ.toSliceManifold htψ hψ ∘ χ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds haU) hι
  have hD : ∀ v : TangentSpace (𝓡 φ.dim) a,
      mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold htφ hφ) a v =
        mfderiv (𝓡 ψ.dim) (𝓡 n) (ψ.toSliceManifold htψ hψ) (χ a)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v) := by
    intro v
    rw [hev.mfderiv_eq, mfderiv_comp a
      ((ψ.contMDiff_toSliceManifold htψ hψ).mdifferentiableAt (by simp))
      ((hdiff ⟨a, haU⟩).contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  have hinv := ψ.isInvertible_mfderiv_toSliceManifold htψ hψ (χ a)
  have e : ∀ v : TangentSpace (𝓡 φ.dim) a,
      (mfderiv (𝓡 ψ.dim) (𝓡 n) (ψ.toSliceManifold htψ hψ) (χ a)).inverse
        (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold htφ hφ) a v) =
          mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a v :=
    fun v => (congrArg _ (hD v)).trans (hinv.inverse_apply_self _)
  exact (congrArg₂ (fun x y : TangentSpace (𝓡 ψ.dim) (χ a) => (ψ.metric t).inner (χ a) x y)
    (e v) (e w)).trans (hiso a haU v w)

/-- **Chart independence.** The transported inner products of two admissible regular charts
through the same point of the slice manifold agree. -/
theorem sliceInner_eq_sliceInner (φ ψ : F.RegularChart) (htφ : t ∈ φ.openTimes)
    (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n) {a : φ.Carrier} {b : ψ.Carrier}
    (h : φ.toSliceManifold htφ hφ a = ψ.toSliceManifold htψ hψ b)
    (u u' : TangentSpace (𝓡 n) (φ.toSliceManifold htφ hφ a)) :
    φ.sliceInner htφ hφ a u u' = ψ.sliceInner htψ hψ b u u' := by
  have hinv := φ.isInvertible_mfderiv_toSliceManifold htφ hφ a
  set L := mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold htφ hφ) a
  calc φ.sliceInner htφ hφ a u u' = (φ.metric t).inner a (L.inverse u) (L.inverse u') := rfl
    _ = ψ.sliceInner htψ hψ b (L (L.inverse u)) (L (L.inverse u')) :=
      (sliceInner_mfderiv_toSliceManifold φ ψ htφ htψ hφ hψ h _ _).symm
    _ = ψ.sliceInner htψ hψ b u u' :=
      congrArg₂ (fun x y : TangentSpace (𝓡 n) (ψ.toSliceManifold htψ hψ b) =>
        ψ.sliceInner htψ hψ b x y) (hinv.self_apply_inverse u) (hinv.self_apply_inverse u')

end RegularChart

namespace SliceManifold

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- The inner product of the slice metric at `z`: the transported inner product of the regular
chart chosen at `z`, at the chosen chart point. -/
def metricInner (z : SliceManifold F t n) :
    TangentSpace (𝓡 n) z →L[ℝ] TangentSpace (𝓡 n) z →L[ℝ] ℝ :=
  z.regularChartAt.sliceInner z.mem_openTimes_regularChartAt z.dim_regularChartAt z.pointAt

/-- **The inner product of the slice metric in any admissible chart**: if `ι_φ(a) = z`, it is the
transported inner product of `φ` at `a`. -/
theorem metricInner_eq_sliceInner (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    {a : φ.Carrier} {z : SliceManifold F t n} (hz : φ.toSliceManifold ht hn a = z)
    (u u' : TangentSpace (𝓡 n) z) : metricInner z u u' = φ.sliceInner ht hn a u u' :=
  z.regularChartAt.sliceInner_eq_sliceInner φ _ ht _ hn (z.toSliceManifold_pointAt.trans hz.symm)
    u u'

/-- The inner product of the slice metric is symmetric. -/
theorem metricInner_symm (z : SliceManifold F t n) (u u' : TangentSpace (𝓡 n) z) :
    metricInner z u u' = metricInner z u' u :=
  (z.regularChartAt.metric t).symm _ _ _

/-- The inner product of the slice metric is positive definite. -/
theorem metricInner_pos (z : SliceManifold F t n) (u : TangentSpace (𝓡 n) z) (hu : u ≠ 0) :
    0 < metricInner z u u := by
  have hinv := z.regularChartAt.isInvertible_mfderiv_toSliceManifold
    z.mem_openTimes_regularChartAt z.dim_regularChartAt z.pointAt
  exact (z.regularChartAt.metric t).pos _ _ fun h0 =>
    hu ((hinv.self_apply_inverse u).symm.trans ((congrArg _ h0).trans (map_zero _)))

/-- **Smoothness of the slice metric.** It suffices to test on two smooth vector fields, and to
read the result in every slice map, where it is `g'_{φ,t}` applied to the pulled-back vector
fields. -/
theorem contMDiff_metricInner :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun z : SliceManifold F t n => TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z (metricInner z)) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun z : SliceManifold F t n => TangentSpace (𝓡 n) z →L[ℝ] ℝ) (φ := metricInner)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply (V₂ := fun _ : SliceManifold F t n => ℝ)
    (φ := fun z => metricInner z (Y z))
  intro W
  have hscalar : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => metricInner z (Y z) (W z)) := by
    refine contMDiff_iff_comp_toSliceManifold.2 fun φ ht hn => ?_
    have hφ := φ.contMDiff_toSliceManifold ht hn
    have hinv := φ.isInvertible_mfderiv_toSliceManifold ht hn
    have hY := Y.contMDiff.mpullback_vectorField hφ hinv (by simp)
    have hW := W.contMDiff.mpullback_vectorField hφ hinv (by simp)
    have heq : (fun z => metricInner z (Y z) (W z)) ∘ φ.toSliceManifold ht hn =
        fun y => (φ.metric t).inner y
          (VectorField.mpullback (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (fun z => Y z) y)
          (VectorField.mpullback (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) (fun z => W z) y) :=
      funext fun y => metricInner_eq_sliceInner φ ht hn rfl _ _
    rw [heq]
    exact fun y =>
      Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt _ (hY y) (hW y) le_rfl
  intro z
  rw [contMDiffAt_section]
  refine hscalar.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  rfl

/-- **The Riemannian metric of the slice manifold** `R_t ∩ {dim = n}` (journal Theorem 9.12(a)):
at `z`, the inner product `g'_{φ,t}` of any admissible regular chart `φ` through `z`, transported
by the differential of its slice map (chart independence:
`RegularChart.sliceInner_eq_sliceInner`). -/
def metric (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) :
    SmoothRiemannianMetric (𝓡 n) (SliceManifold F t n) where
  inner := metricInner
  symm := metricInner_symm
  pos := metricInner_pos
  isVonNBounded z :=
    Geometry.posDef_isVonNBounded (E := EuclideanSpace ℝ (Fin n)) (metricInner z)
      (metricInner_pos z)
  contMDiff := contMDiff_metricInner

/-- The inner product of the slice metric. -/
theorem metric_inner : (metric F t n).inner = metricInner :=
  rfl

/-- **The slice metric in any admissible chart**: if `ι_φ(a) = z`, then
`g_t(z)(u, u') = g'_{φ,t}(a)(Dι_φ(a)⁻¹ u, Dι_φ(a)⁻¹ u')`. -/
theorem inner_metric_eq (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    {a : φ.Carrier} {z : SliceManifold F t n} (hz : φ.toSliceManifold ht hn a = z)
    (u u' : TangentSpace (𝓡 n) z) :
    (metric F t n).inner z u u' = (φ.metric t).inner a
      ((mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse u)
      ((mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse u') :=
  metricInner_eq_sliceInner φ ht hn hz u u'

end SliceManifold

namespace RegularChart

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **The pullback identity** `ι_φ^* g_t = g'_{φ,t}` (journal Theorem 9.12(a)): for every regular
chart `φ` with `t ∈ φ.openTimes` and `dim φ = n`, the slice metric pulled back by the slice map
of `φ` is the chart metric at time `t`. -/
theorem inner_sliceMetric_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) a) :
    (SliceManifold.metric F t n).inner (φ.toSliceManifold ht hn a)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a v)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a w) = (φ.metric t).inner a v w := by
  rw [SliceManifold.metric_inner, SliceManifold.metricInner_eq_sliceInner φ ht hn rfl]
  exact sliceInner_mfderiv_toSliceManifold φ φ ht ht hn hn rfl v w

/-- **Slice maps are local isometries**: the slice metric pulled back by the slice map of `φ`
(DG's `localPullMetric` along the local diffeomorphism `ι_φ`) is the chart metric `g'_{φ,t}`. -/
theorem localPullMetric_sliceMetric (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) :
    localPullMetric (SliceManifold.metric F t n) (φ.toSliceManifold ht hn)
      (φ.isLocalDiffeomorph_toSliceManifold ht hn) = φ.metric t :=
  SmoothRiemannianMetric.ext_inner fun a v w => by
    rw [localPullMetric_inner, inner_sliceMetric_toSliceManifold]

/-- **Distances of the slice metric near a chart point** (for FB-6): if the slice-metric ball of
radius `ρ` about `ι_φ(a)` lies in the image of `ι_φ`, every point `p` within distance `ρ` of
`ι_φ(a)` is `ι_φ(w)` for a chart point `w` with `d_{g'_{φ,t}}(a, w) = d_{g_t}(ι_φ(a), p)`. -/
theorem exists_riemannianEDistOf_sliceMetric_eq (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) {ρ : ℝ}
    (hball : riemannianBallOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) ρ ⊆
      range (φ.toSliceManifold ht hn))
    {p : SliceManifold F t n}
    (hp : riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) p <
      ENNReal.ofReal ρ) :
    ∃ w : φ.Carrier, φ.toSliceManifold ht hn w = p ∧
      riemannianEDistOf (φ.metric t) a w =
        riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) p := by
  have h := exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range
    (SliceManifold.metric F t n) (φ.isLocalDiffeomorph_toSliceManifold ht hn)
    (φ.injective_toSliceManifold ht hn) a hball hp
  rwa [localPullMetric_sliceMetric] at h

section Factor

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- **The slice metric pulled back by a map that factors locally through a slice map** (for
FB-5b): if `f = ι_ψ ∘ θ` near `x` and `θ` is differentiable at `x`, then `f^* g_t = θ^* g'_{ψ,t}`
at `x`. -/
theorem inner_sliceMetric_mfderiv_of_eventuallyEq (ψ : F.RegularChart) (ht : t ∈ ψ.openTimes)
    (hn : ψ.dim = n) {f : M → SliceManifold F t n} {θ : M → ψ.Carrier} {x : M}
    (hfθ : f =ᶠ[𝓝 x] ψ.toSliceManifold ht hn ∘ θ) (hθ : MDifferentiableAt I' (𝓡 ψ.dim) θ x)
    (v w : TangentSpace I' x) :
    (SliceManifold.metric F t n).inner (f x) (mfderiv I' (𝓡 n) f x v)
      (mfderiv I' (𝓡 n) f x w) =
        (ψ.metric t).inner (θ x) (mfderiv I' (𝓡 ψ.dim) θ x v) (mfderiv I' (𝓡 ψ.dim) θ x w) := by
  have hx : ψ.toSliceManifold ht hn (θ x) = f x := hfθ.eq_of_nhds.symm
  have hD : ∀ v : TangentSpace I' x, mfderiv I' (𝓡 n) f x v =
      mfderiv (𝓡 ψ.dim) (𝓡 n) (ψ.toSliceManifold ht hn) (θ x) (mfderiv I' (𝓡 ψ.dim) θ x v) := by
    intro v
    rw [hfθ.mfderiv_eq, mfderiv_comp x
      ((ψ.contMDiff_toSliceManifold ht hn).mdifferentiableAt (by simp)) hθ]
    rfl
  have hinv := ψ.isInvertible_mfderiv_toSliceManifold ht hn (θ x)
  have e : ∀ v : TangentSpace I' x,
      (mfderiv (𝓡 ψ.dim) (𝓡 n) (ψ.toSliceManifold ht hn) (θ x)).inverse
        (mfderiv I' (𝓡 n) f x v) = mfderiv I' (𝓡 ψ.dim) θ x v :=
    fun v => (congrArg _ (hD v)).trans (hinv.inverse_apply_self _)
  rw [SliceManifold.inner_metric_eq ψ ht hn hx]
  exact congrArg₂ (fun a b : TangentSpace (𝓡 ψ.dim) (θ x) => (ψ.metric t).inner (θ x) a b)
    (e v) (e w)

/-- **The pullback of the slice metric by a local diffeomorphism that factors locally through a
slice map** (the form of FB-5b's `g'_r = Φ_r^* g_r`): at `x`, it is `θ^* g'_{ψ,t}`. -/
theorem inner_localPullMetric_sliceMetric_of_eventuallyEq [FiniteDimensional ℝ E']
    [IsManifold I' ∞ M] [T2Space M] (ψ : F.RegularChart) (ht : t ∈ ψ.openTimes)
    (hn : ψ.dim = n) {f : M → SliceManifold F t n} (hf : IsLocalDiffeomorph I' (𝓡 n) ∞ f)
    {θ : M → ψ.Carrier} {x : M} (hfθ : f =ᶠ[𝓝 x] ψ.toSliceManifold ht hn ∘ θ)
    (hθ : MDifferentiableAt I' (𝓡 ψ.dim) θ x) (v w : TangentSpace I' x) :
    (localPullMetric (SliceManifold.metric F t n) f hf).inner x v w =
      (ψ.metric t).inner (θ x) (mfderiv I' (𝓡 ψ.dim) θ x v) (mfderiv I' (𝓡 ψ.dim) θ x w) := by
  rw [localPullMetric_inner]
  exact inner_sliceMetric_mfderiv_of_eventuallyEq ψ ht hn hfθ hθ v w

end Factor

end RegularChart

namespace SliceManifold

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Uniqueness of the slice metric**: a smooth Riemannian metric on the slice manifold whose
pullback by the slice map of every admissible regular chart `φ` is `g'_{φ,t}` is the slice
metric. -/
theorem eq_metric_of_inner_toSliceManifold (g : SmoothRiemannianMetric (𝓡 n) (SliceManifold F t n))
    (hg : ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
      (v w : TangentSpace (𝓡 φ.dim) a),
      g.inner (φ.toSliceManifold ht hn a)
        (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a v)
        (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a w) = (φ.metric t).inner a v w) :
    g = metric F t n := by
  refine SmoothRiemannianMetric.ext_inner fun z u u' => ?_
  have key : ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
      (z : SliceManifold F t n) (_ : φ.toSliceManifold ht hn a = z)
      (u u' : TangentSpace (𝓡 n) z), g.inner z u u' = φ.sliceInner ht hn a u u' := by
    rintro φ ht hn a _ rfl u u'
    have hinv := φ.isInvertible_mfderiv_toSliceManifold ht hn a
    rw [RegularChart.sliceInner_apply, ← hg, hinv.self_apply_inverse, hinv.self_apply_inverse]
  exact key _ _ _ _ z z.toSliceManifold_pointAt u u'

/-- **Uniqueness, local isometry form**: a smooth Riemannian metric on the slice manifold whose
pullback (`localPullMetric`) by every admissible slice map is the chart metric is the slice
metric. -/
theorem eq_metric_of_localPullMetric_eq (g : SmoothRiemannianMetric (𝓡 n) (SliceManifold F t n))
    (hg : ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n),
      localPullMetric g (φ.toSliceManifold ht hn) (φ.isLocalDiffeomorph_toSliceManifold ht hn) =
        φ.metric t) :
    g = metric F t n :=
  eq_metric_of_inner_toSliceManifold g fun φ ht hn a v w => by
    have h := localPullMetric_inner g _ (φ.isLocalDiffeomorph_toSliceManifold ht hn) a v w
    rw [hg] at h
    exact h.symm

end SliceManifold

end Bamler.MetricFlow

end
