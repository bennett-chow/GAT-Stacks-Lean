/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-!
# The slice `R_t` of the regular part as a smooth manifold

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
journal Theorem 9.12(a), the smooth structure of the time slices `R_t` of the regular part.

Let `F` be a metric flow over `I`, `t ∈ ℝ` and `n ∈ ℕ`. A regular chart `φ` (journal Definition
9.11, `RegularChart`) with `t` in the relative interior of its interval (`t ∈ φ.openTimes`) has a
slice map `ι_φ : M'_φ → R`, `y ↦ φ(y, t)` (`RegularChart.toSliceManifold`).

## Main definitions

- `SliceManifold F t n`: the points of `R` at time `t` in the image of an `n`-dimensional
  restricted regular chart (an atlas chart of `regularPartSpacetime`), with the subspace topology
  of `R`. The union over `n` is `R_t`, and different `n` give disjoint pieces
  (`SliceManifold.dim_eq_of_toSpaceTime_eq`).
- `RegularChart.toSliceManifold φ ht hn`: the slice map of `φ` at `t`, for `dim φ = n`.
- `RegularChart.sliceManifoldChart φ ht hn a`: the chart `ι_φ⁻¹`, then a chart of `M'_φ` at `a`,
  then the linear isometry `ℝ^{dim φ} ≃ ℝⁿ` (`SliceManifold.euclideanCast`).

## Main results

- Instances: `TopologicalSpace`, `T2Space`, `ChartedSpace (EuclideanSpace ℝ (Fin n))` (the
  atlas is the set of all slice charts of all admissible regular charts of dimension `n`),
  `IsManifold (𝓡 n) ∞` and `LocallyCompactSpace`, all without hypotheses.
- `RegularChart.isOpenEmbedding_toSliceManifold`, `RegularChart.contMDiff_toSliceManifold`,
  `RegularChart.isLocalDiffeomorph_toSliceManifold`: slice maps are open embeddings and smooth
  local diffeomorphisms; `RegularChart.sliceManifoldPartialDiffeomorph`: with its inverse on the
  open range, `ι_φ` is a partial diffeomorphism with source `M'_φ`.
- `RegularChart.exists_eqOn_sliceTransition`: `ι_ψ⁻¹ ∘ ι_φ` agrees on an open set with a smooth
  isometric slice transition (`exists_sliceTransition_isometry`, local Myers–Steenrod).
- `SliceManifold.secondCountableTopology`, `SliceManifold.sigmaCompactSpace`: under
  `I.OrdConnected` and `I.Nontrivial`, from the second countability of `R` (IC-15).

## Encoding notes

- No compatibility of charts (`hcompat` of `regularPartSpacetime`) is used: the smooth structure
  of one slice only needs slice transitions at the single time `t`, which are smooth isometries
  by the local Myers–Steenrod theorem. Time independence of transitions (Claim 9.12.1) concerns
  the time direction.
- Membership in the range of `φ.toRegularPartChart` forces the chart time into `openTimes`, so
  only charts with relatively open times are used (the restricted charts of
  `RegularPartSpacetime`).
- Dimension `0` needs no special case: `ℝ⁰` is a point and the slice transitions in dimension `0`
  are constant near isolated points.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

/-- **The `n`-dimensional part of the slice `R_t` of the regular part** (journal Theorem
9.12(a)): the points of `R` at time `t` that lie in the image of an `n`-dimensional restricted
regular chart, with the subspace topology of `R`. -/
def SliceManifold (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) : Type u :=
  {z : F.regularPart // ((z : F.SpaceTime).time : ℝ) = t ∧
    ∃ φ : F.RegularChart, φ.dim = n ∧ z ∈ range φ.toRegularPartChart}

namespace SliceManifold

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- The subspace topology of the regular part. -/
instance instTopologicalSpace : TopologicalSpace (SliceManifold F t n) :=
  instTopologicalSpaceSubtype

/-- The point of the regular part underlying a point of the slice manifold. -/
@[coe] def val (z : SliceManifold F t n) : F.regularPart :=
  Subtype.val z

/-- The coercion of the slice manifold to the regular part. -/
instance instCoeOut : CoeOut (SliceManifold F t n) F.regularPart :=
  ⟨val⟩

/-- The coercion to the regular part is injective. -/
theorem val_injective : Function.Injective (val : SliceManifold F t n → F.regularPart) :=
  Subtype.val_injective

/-- Two points of the slice manifold with the same point of the regular part are equal. -/
theorem ext {z w : SliceManifold F t n} (h : (z : F.regularPart) = w) : z = w :=
  Subtype.ext h

/-- The coercion to the regular part is an embedding (subspace topology). -/
theorem isEmbedding_val : IsEmbedding (val : SliceManifold F t n → F.regularPart) :=
  IsEmbedding.subtypeVal

/-- The coercion to the regular part is continuous. -/
theorem continuous_val : Continuous (val : SliceManifold F t n → F.regularPart) :=
  continuous_subtype_val

/-- The slice manifold is Hausdorff, as a subspace of the Hausdorff space `R`. -/
instance instT2Space : T2Space (SliceManifold F t n) :=
  isEmbedding_val.t2Space

/-- Every point of the slice manifold lies at time `t`. -/
@[simp] theorem time_val (z : SliceManifold F t n) :
    (((z : F.regularPart) : F.SpaceTime).time : ℝ) = t :=
  z.2.1

/-- Every point of the slice manifold lies in the range of an `n`-dimensional restricted regular
chart. -/
theorem exists_mem_range (z : SliceManifold F t n) :
    ∃ φ : F.RegularChart, φ.dim = n ∧ (z : F.regularPart) ∈ range φ.toRegularPartChart :=
  z.2.2

/-- The image of the slice manifold in `R`: the points at time `t` in the range of an
`n`-dimensional restricted regular chart. -/
theorem range_val : range (val : SliceManifold F t n → F.regularPart) =
    {z : F.regularPart | ((z : F.SpaceTime).time : ℝ) = t ∧
      ∃ φ : F.RegularChart, φ.dim = n ∧ z ∈ range φ.toRegularPartChart} :=
  Subtype.range_coe_subtype

/-- **The slice manifold is open in the time slice of `R`**: its image is `U ∩ {𝔱 = t}` for an
open set `U` of `R` (the union of the ranges of the `n`-dimensional restricted regular
charts). -/
theorem exists_isOpen_range_val_eq : ∃ U : Set F.regularPart, IsOpen U ∧
    range (val : SliceManifold F t n → F.regularPart) =
      U ∩ {z : F.regularPart | ((z : F.SpaceTime).time : ℝ) = t} := by
  refine ⟨⋃ (φ : F.RegularChart) (_ : φ.dim = n), range φ.toRegularPartChart,
    isOpen_iUnion fun φ => isOpen_iUnion fun _ => φ.toRegularPartChart.isOpen_range, ?_⟩
  rw [range_val]
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
  exact ⟨fun ⟨h, φ, hn, hz⟩ => ⟨⟨φ, hn, hz⟩, h⟩, fun ⟨⟨φ, hn, hz⟩, h⟩ => ⟨h, φ, hn, hz⟩⟩

/-- The linear isometry `ℝᵐ ≃ ℝⁿ` given by an equality of dimensions `m = n`. -/
def euclideanCast {m k : ℕ} (h : m = k) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

/-- The dimension cast is smooth. -/
theorem contMDiff_euclideanCast {m k : ℕ} (h : m = k) :
    ContMDiff (𝓡 m) (𝓡 k) ∞ (euclideanCast h) :=
  (euclideanCast h).contDiff.contMDiff

/-- The inverse of the dimension cast is smooth. -/
theorem contMDiff_euclideanCast_symm {m k : ℕ} (h : m = k) :
    ContMDiff (𝓡 k) (𝓡 m) ∞ (euclideanCast h).symm :=
  (euclideanCast h).symm.contDiff.contMDiff

end SliceManifold

namespace RegularChart

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **The slice map of a regular chart into the slice manifold**: for `t` in the relative
interior of the chart interval and `dim φ = n`, `y ↦ φ(y, t)`. -/
def toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (y : φ.Carrier) : SliceManifold F t n :=
  ⟨φ.toRegularPartChart (y, ⟨t, ht⟩), rfl, φ, hn, _, rfl⟩

/-- The point of the regular part underlying a slice point: the restricted chart at
`(y, t)`. -/
theorem val_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (y : φ.Carrier) :
    (φ.toSliceManifold ht hn y : F.regularPart) = φ.toRegularPartChart (y, ⟨t, ht⟩) :=
  rfl

/-- **Membership of a regular-chart slice point**: `φ(y, t)` is a point of `SliceManifold F t n`
whenever `t ∈ φ.openTimes` and `dim φ = n`. -/
@[simp] theorem coe_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (y : φ.Carrier) :
    ((φ.toSliceManifold ht hn y : F.regularPart) : F.SpaceTime) = φ.toSpaceTime (y, ⟨t, ht.1⟩) :=
  rfl

/-- The range of a slice map: the points of the slice manifold in the range of the restricted
chart. -/
theorem range_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) :
    range (φ.toSliceManifold ht hn) =
      SliceManifold.val ⁻¹' range φ.toRegularPartChart := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨⟨a, s⟩, hz⟩
    have hs : (s : ℝ) = t :=
      (congrArg (fun w : F.regularPart => ((w : F.SpaceTime).time : ℝ)) hz).trans z.time_val
    obtain rfl : s = ⟨t, ht⟩ := Subtype.ext hs
    exact ⟨a, SliceManifold.ext hz⟩

/-- Slice maps are injective. -/
theorem injective_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) : Function.Injective (φ.toSliceManifold ht hn) := fun _ _ hab =>
  congrArg Prod.fst (φ.toRegularPartChart.injective (congrArg SliceManifold.val hab))

/-- Slice maps are continuous. -/
theorem continuous_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) : Continuous (φ.toSliceManifold ht hn) :=
  (φ.toRegularPartChart.continuous.comp (Continuous.prodMk_left _)).subtype_mk _

/-- **Slice maps are open embeddings into the slice manifold.** -/
theorem isOpenEmbedding_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) : IsOpenEmbedding (φ.toSliceManifold ht hn) := by
  have he : IsEmbedding (SliceManifold.val ∘ φ.toSliceManifold ht hn) :=
    φ.toRegularPartChart.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)
  refine ⟨he.of_comp (φ.continuous_toSliceManifold ht hn) SliceManifold.continuous_val, ?_⟩
  rw [range_toSliceManifold]
  exact φ.toRegularPartChart.isOpen_range.preimage SliceManifold.continuous_val

/-- The range of a slice map is open in the slice manifold. -/
theorem isOpen_range_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) : IsOpen (range (φ.toSliceManifold ht hn)) :=
  (φ.isOpenEmbedding_toSliceManifold ht hn).isOpen_range

/-- The slice map as an open partial homeomorphism with source `M'_φ` and target its open
range. -/
def sliceManifoldPartialHomeomorph (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    [Nonempty φ.Carrier] : OpenPartialHomeomorph φ.Carrier (SliceManifold F t n) :=
  (φ.isOpenEmbedding_toSliceManifold ht hn).toOpenPartialHomeomorph _

section PartialHomeomorph

variable (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) [Nonempty φ.Carrier]

/-- The partial homeomorphism of a slice map is the slice map. -/
@[simp] theorem coe_sliceManifoldPartialHomeomorph :
    ⇑(φ.sliceManifoldPartialHomeomorph ht hn) = φ.toSliceManifold ht hn :=
  rfl

/-- The source of the partial homeomorphism of a slice map is `M'_φ`. -/
@[simp] theorem sliceManifoldPartialHomeomorph_source :
    (φ.sliceManifoldPartialHomeomorph ht hn).source = univ :=
  rfl

/-- The target of the partial homeomorphism of a slice map is its range. -/
@[simp] theorem sliceManifoldPartialHomeomorph_target :
    (φ.sliceManifoldPartialHomeomorph ht hn).target = range (φ.toSliceManifold ht hn) :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

/-- The inverse of a slice map undoes the slice map. -/
@[simp] theorem sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold (y : φ.Carrier) :
    (φ.sliceManifoldPartialHomeomorph ht hn).symm (φ.toSliceManifold ht hn y) = y :=
  (φ.isOpenEmbedding_toSliceManifold ht hn).toOpenPartialHomeomorph_left_inv _

/-- The slice map undoes its inverse on its range. -/
theorem toSliceManifold_sliceManifoldPartialHomeomorph_symm_apply {z : SliceManifold F t n}
    (hz : z ∈ range (φ.toSliceManifold ht hn)) :
    φ.toSliceManifold ht hn ((φ.sliceManifoldPartialHomeomorph ht hn).symm z) = z :=
  (φ.isOpenEmbedding_toSliceManifold ht hn).toOpenPartialHomeomorph_right_inv _ hz

end PartialHomeomorph

/-- **The slice chart of a regular chart at a chart point `a`**: `ι_φ⁻¹` on the open range of the
slice map, then the chart of `M'_φ` at `a`, then the linear isometry `ℝ^{dim φ} ≃ ℝⁿ`. -/
def sliceManifoldChart (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (a : φ.Carrier) : OpenPartialHomeomorph (SliceManifold F t n) (EuclideanSpace ℝ (Fin n)) :=
  haveI : Nonempty φ.Carrier := ⟨a⟩
  (φ.sliceManifoldPartialHomeomorph ht hn).symm ≫ₕ
    ((chartAt (EuclideanSpace ℝ (Fin φ.dim)) a) ≫ₕ
      (SliceManifold.euclideanCast hn).toHomeomorph.toOpenPartialHomeomorph)

/-- The slice point `ι_φ(a)` lies in the source of the slice chart at `a`. -/
theorem mem_sliceManifoldChart_source (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) :
    φ.toSliceManifold ht hn a ∈ (φ.sliceManifoldChart ht hn a).source := by
  have : Nonempty φ.Carrier := ⟨a⟩
  rw [sliceManifoldChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_source, sliceManifoldPartialHomeomorph_target]
  refine ⟨mem_range_self a, ?_, ?_⟩
  · rw [sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold]
    exact mem_chart_source _ a
  · simp

/-- The slice chart at `a` in terms of the slice map: `C(ι_φ(y)) = cast(chart_a(y))`. -/
theorem sliceManifoldChart_apply_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a y : φ.Carrier) :
    φ.sliceManifoldChart ht hn a (φ.toSliceManifold ht hn y) =
      SliceManifold.euclideanCast hn (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a y) := by
  have : Nonempty φ.Carrier := ⟨a⟩
  simp only [sliceManifoldChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold]
  rfl

/-- **Slice transitions in the slice manifold.** If `ι_φ(a)` lies in the range of `ι_ψ`, then on
an open neighbourhood `U` of `a` the map `ι_ψ⁻¹ ∘ ι_φ` agrees with a slice transition `χ`
(`exists_sliceTransition_isometry`): `ι_φ = ι_ψ ∘ χ` on `U`, `χ` is a `C^∞` local
diffeomorphism on `U`, and `χ^* g'_{ψ,t} = g'_{φ,t}` on `U`. Only the slice at time `t` is used,
so no compatibility of charts is needed. -/
theorem exists_eqOn_sliceTransition (φ ψ : F.RegularChart) (htφ : t ∈ φ.openTimes)
    (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n) [Nonempty ψ.Carrier]
    {a : φ.Carrier} (ha : φ.toSliceManifold htφ hφ a ∈ range (ψ.toSliceManifold htψ hψ)) :
    ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier), IsOpen U ∧ a ∈ U ∧
      (∀ a' ∈ U, φ.toSliceManifold htφ hφ a' = ψ.toSliceManifold htψ hψ (χ a')) ∧
      EqOn ((ψ.sliceManifoldPartialHomeomorph htψ hψ).symm ∘ φ.toSliceManifold htφ hφ) χ U ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      ∀ a' ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) a',
        (ψ.metric t).inner (χ a') (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a' v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ a' w) = (φ.metric t).inner a' v w := by
  obtain ⟨b, hb⟩ := ha
  have hyz : φ.toSpaceTime (a, ⟨t, htφ.1⟩) = ψ.toSpaceTime (b, ⟨t, htψ.1⟩) :=
    (congrArg (fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) hb).symm
  obtain ⟨-, χ, U, hU, haU, -, hχ, hdiff, hiso⟩ :=
    exists_sliceTransition_isometry φ ψ htφ.1 htψ.1 hyz
  have hι : ∀ a' ∈ U, φ.toSliceManifold htφ hφ a' = ψ.toSliceManifold htψ hψ (χ a') :=
    fun a' ha' => SliceManifold.ext (Subtype.ext (hχ a' ha'))
  refine ⟨χ, U, hU, haU, hι, fun a' ha' => ?_, hdiff, hiso⟩
  rw [Function.comp_apply, hι a' ha', sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold]

/-- `ι_ψ⁻¹ ∘ ι_φ` is smooth at every point `a` with `ι_φ(a)` in the range of `ι_ψ`. -/
theorem contMDiffAt_symm_comp_toSliceManifold (φ ψ : F.RegularChart) (htφ : t ∈ φ.openTimes)
    (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n) [Nonempty ψ.Carrier]
    {a : φ.Carrier} (ha : φ.toSliceManifold htφ hφ a ∈ range (ψ.toSliceManifold htψ hψ)) :
    ContMDiffAt (𝓡 φ.dim) (𝓡 ψ.dim) ∞
      ((ψ.sliceManifoldPartialHomeomorph htψ hψ).symm ∘ φ.toSliceManifold htφ hφ) a := by
  obtain ⟨χ, U, hU, haU, -, heq, hdiff, -⟩ := exists_eqOn_sliceTransition φ ψ htφ htψ hφ hψ ha
  exact (hdiff ⟨a, haU⟩).contMDiffAt.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (hU.mem_nhds haU))

/-- In a slice chart, a slice map is smooth: `C ∘ ι_φ` is smooth at every point `a` with `ι_φ(a)`
in the source of the slice chart `C` of `ψ`. -/
theorem contMDiffAt_sliceManifoldChart_comp_toSliceManifold (φ ψ : F.RegularChart)
    (htφ : t ∈ φ.openTimes) (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n)
    (b : ψ.Carrier) {a : φ.Carrier}
    (ha : φ.toSliceManifold htφ hφ a ∈ (ψ.sliceManifoldChart htψ hψ b).source) :
    ContMDiffAt (𝓡 φ.dim) (𝓡 n) ∞
      (ψ.sliceManifoldChart htψ hψ b ∘ φ.toSliceManifold htφ hφ) a := by
  have : Nonempty ψ.Carrier := ⟨b⟩
  rw [sliceManifoldChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_source, sliceManifoldPartialHomeomorph_target] at ha
  obtain ⟨hrange, hsrc, -⟩ := ha
  have h1 := φ.contMDiffAt_symm_comp_toSliceManifold ψ htφ htψ hφ hψ hrange
  have h2 : ContMDiffAt (𝓡 ψ.dim) (𝓡 ψ.dim) ∞ (chartAt (EuclideanSpace ℝ (Fin ψ.dim)) b)
      (((ψ.sliceManifoldPartialHomeomorph htψ hψ).symm ∘ φ.toSliceManifold htφ hφ) a) :=
    contMDiffOn_chart.contMDiffAt ((chartAt _ b).open_source.mem_nhds hsrc)
  exact (SliceManifold.contMDiff_euclideanCast hψ _).comp a (h2.comp a h1)

/-- In a slice chart, the inverse of a slice map is smooth: `ι_φ⁻¹ ∘ C⁻¹` is smooth at every
point `x` of the target of the slice chart `C` of `ψ` with `C⁻¹(x)` in the range of `ι_φ`. -/
theorem contMDiffAt_symm_comp_sliceManifoldChart_symm (φ ψ : F.RegularChart)
    (htφ : t ∈ φ.openTimes) (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n)
    (b : ψ.Carrier) [Nonempty φ.Carrier] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (ψ.sliceManifoldChart htψ hψ b).target)
    (hφx : (ψ.sliceManifoldChart htψ hψ b).symm x ∈ range (φ.toSliceManifold htφ hφ)) :
    ContMDiffAt (𝓡 n) (𝓡 φ.dim) ∞
      ((φ.sliceManifoldPartialHomeomorph htφ hφ).symm ∘ (ψ.sliceManifoldChart htψ hψ b).symm)
      x := by
  have : Nonempty ψ.Carrier := ⟨b⟩
  obtain ⟨⟨-, hct⟩, -⟩ := hx
  have h1 := SliceManifold.contMDiff_euclideanCast_symm hψ x
  have h2 : ContMDiffAt (𝓡 ψ.dim) (𝓡 ψ.dim) ∞ (chartAt (EuclideanSpace ℝ (Fin ψ.dim)) b).symm
      ((SliceManifold.euclideanCast hψ).symm x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt _ b).open_target.mem_nhds hct)
  have h3 := ψ.contMDiffAt_symm_comp_toSliceManifold φ htψ htφ hψ hφ
    (a := (chartAt (EuclideanSpace ℝ (Fin ψ.dim)) b).symm ((SliceManifold.euclideanCast hψ).symm x))
    hφx
  have h := h3.comp x (h2.comp x h1)
  exact h

/-- **Chart transitions of the slice manifold are smooth.** -/
theorem contMDiffAt_sliceManifoldChart_symm_trans (φ ψ : F.RegularChart)
    (htφ : t ∈ φ.openTimes) (htψ : t ∈ ψ.openTimes) (hφ : φ.dim = n) (hψ : ψ.dim = n)
    (a : φ.Carrier) (b : ψ.Carrier) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ((φ.sliceManifoldChart htφ hφ a).symm ≫ₕ ψ.sliceManifoldChart htψ hψ b).source) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞
      ((φ.sliceManifoldChart htφ hφ a).symm ≫ₕ ψ.sliceManifoldChart htψ hψ b) x := by
  have : Nonempty φ.Carrier := ⟨a⟩
  obtain ⟨⟨⟨-, hct⟩, -⟩, hxs⟩ := hx
  have h1 := SliceManifold.contMDiff_euclideanCast_symm hφ x
  have h2 : ContMDiffAt (𝓡 φ.dim) (𝓡 φ.dim) ∞ (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a).symm
      ((SliceManifold.euclideanCast hφ).symm x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt _ a).open_target.mem_nhds hct)
  have h3 := φ.contMDiffAt_sliceManifoldChart_comp_toSliceManifold ψ htφ htψ hφ hψ b
    (a := (chartAt (EuclideanSpace ℝ (Fin φ.dim)) a).symm ((SliceManifold.euclideanCast hφ).symm x))
    hxs
  have h := h3.comp x (h2.comp x h1)
  exact h

end RegularChart

namespace SliceManifold

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Every point of the slice manifold is a regular-chart slice point**: `z = ι_φ(a)` for a
regular chart `φ` with `t ∈ φ.openTimes`, `dim φ = n`, and a chart point `a`. -/
theorem exists_eq_toSliceManifold (z : SliceManifold F t n) :
    ∃ φ : F.RegularChart, ∃ h : t ∈ φ.openTimes ∧ φ.dim = n, ∃ a : φ.Carrier,
      φ.toSliceManifold h.1 h.2 a = z := by
  obtain ⟨φ, hn, ⟨a, s⟩, hz⟩ := z.exists_mem_range
  have hs : (s : ℝ) = t :=
    (congrArg (fun w : F.regularPart => ((w : F.SpaceTime).time : ℝ)) hz).trans z.time_val
  have ht : t ∈ φ.openTimes := hs ▸ s.2
  obtain ⟨y, hy⟩ : z ∈ range (φ.toSliceManifold ht hn) := by
    rw [RegularChart.range_toSliceManifold]
    exact ⟨_, hz⟩
  exact ⟨φ, ⟨ht, hn⟩, y, hy⟩

/-- A space-time point is (the image of) a point of the slice manifold exactly when it is a slice
point `φ(a, t)` of an `n`-dimensional regular chart with `t` in the relative interior of its
interval. -/
theorem mem_range_coe_iff {x : F.SpaceTime} :
    x ∈ range (fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) ↔
      ∃ φ : F.RegularChart, ∃ h : t ∈ φ.openTimes ∧ φ.dim = n, ∃ a : φ.Carrier,
        φ.toSpaceTime (a, ⟨t, h.1.1⟩) = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨φ, h, a, rfl⟩ := z.exists_eq_toSliceManifold
    exact ⟨φ, h, a, rfl⟩
  · rintro ⟨φ, h, a, rfl⟩
    exact ⟨φ.toSliceManifold h.1 h.2 a, rfl⟩

/-- The regular chart chosen at a point of the slice manifold. -/
def regularChartAt (z : SliceManifold F t n) : F.RegularChart :=
  z.exists_eq_toSliceManifold.choose

/-- The chosen regular chart has `t` in the relative interior of its interval. -/
theorem mem_openTimes_regularChartAt (z : SliceManifold F t n) :
    t ∈ z.regularChartAt.openTimes :=
  z.exists_eq_toSliceManifold.choose_spec.fst.1

/-- The chosen regular chart has dimension `n`. -/
theorem dim_regularChartAt (z : SliceManifold F t n) : z.regularChartAt.dim = n :=
  z.exists_eq_toSliceManifold.choose_spec.fst.2

/-- The chart point chosen at a point of the slice manifold. -/
def pointAt (z : SliceManifold F t n) : z.regularChartAt.Carrier :=
  z.exists_eq_toSliceManifold.choose_spec.snd.choose

/-- The chosen chart point is mapped to the given point by the slice map of the chosen
chart. -/
@[simp] theorem toSliceManifold_pointAt (z : SliceManifold F t n) :
    z.regularChartAt.toSliceManifold z.mem_openTimes_regularChartAt z.dim_regularChartAt
      z.pointAt = z :=
  z.exists_eq_toSliceManifold.choose_spec.snd.choose_spec

/-- **The dimension is constant on the slice manifold**: every regular chart through a point of
`SliceManifold F t n` at time `t` has dimension `n` (`dim_eq_of_toSpaceTime_eq`; the time `t`
need only lie in the chart interval). In particular the slice manifolds of different dimensions
are disjoint. -/
theorem dim_eq_of_toSpaceTime_eq (z : SliceManifold F t n) (ψ : F.RegularChart)
    (ht : t ∈ ψ.times) {b : ψ.Carrier}
    (h : ψ.toSpaceTime (b, ⟨t, ht⟩) = ((z : F.regularPart) : F.SpaceTime)) : ψ.dim = n := by
  have hz := congrArg (fun w : SliceManifold F t n => ((w : F.regularPart) : F.SpaceTime))
    z.toSliceManifold_pointAt
  simp only [RegularChart.coe_toSliceManifold] at hz
  rw [RegularChart.dim_eq_of_toSpaceTime_eq ψ z.regularChartAt ht
    z.mem_openTimes_regularChartAt.1 (h.trans hz.symm), z.dim_regularChartAt]

/-- **The charted space structure**: the atlas consists of all slice charts of all regular charts
of dimension `n` with `t` in the relative interior of their interval. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) (SliceManifold F t n) where
  atlas := {e | ∃ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier),
    e = φ.sliceManifoldChart ht hn a}
  chartAt z := z.regularChartAt.sliceManifoldChart z.mem_openTimes_regularChartAt
    z.dim_regularChartAt z.pointAt
  mem_chart_source z := by
    have h := z.regularChartAt.mem_sliceManifoldChart_source z.mem_openTimes_regularChartAt
      z.dim_regularChartAt z.pointAt
    rwa [toSliceManifold_pointAt] at h
  chart_mem_atlas z := ⟨_, _, _, _, rfl⟩

/-- The preferred chart at `z` is the slice chart of the chosen regular chart at the chosen chart
point. -/
theorem chartAt_eq (z : SliceManifold F t n) :
    chartAt (EuclideanSpace ℝ (Fin n)) z = z.regularChartAt.sliceManifoldChart
      z.mem_openTimes_regularChartAt z.dim_regularChartAt z.pointAt :=
  rfl

/-- Every slice chart of an admissible regular chart of dimension `n` is in the atlas. -/
theorem sliceManifoldChart_mem_atlas (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) :
    φ.sliceManifoldChart ht hn a ∈ atlas (EuclideanSpace ℝ (Fin n)) (SliceManifold F t n) :=
  ⟨φ, ht, hn, a, rfl⟩

/-- **The slice manifold is a smooth manifold** (journal Theorem 9.12(a), the smooth structure of
`R_t`): chart transitions are smooth because slice transitions of regular charts are (local
Myers–Steenrod, `exists_sliceTransition_isometry`). No compatibility of charts is used. -/
instance instIsManifold : IsManifold (𝓡 n) ∞ (SliceManifold F t n) := by
  refine isManifold_of_contDiffOn (𝓡 n) ∞ (SliceManifold F t n) ?_
  rintro _ _ ⟨φ, htφ, hφ, a, rfl⟩ ⟨ψ, htψ, hψ, b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  exact fun x hx =>
    (φ.contMDiffAt_sliceManifoldChart_symm_trans ψ htφ htψ hφ hψ a b hx).contDiffAt.contDiffWithinAt

/-- The slice manifold is locally compact (a manifold modelled on `ℝⁿ`). -/
instance instLocallyCompactSpace : LocallyCompactSpace (SliceManifold F t n) :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡 n)

/-- **Second countability of the slice manifold** (journal Theorem 9.12(a)), as a subspace of the
regular part, which is second countable when `I` is an interval with at least two times (IC-15,
`secondCountableTopology_regularPart_of_ordConnected`). A theorem, not an instance: `hI` and
`hIn` cannot be found by instance search. -/
theorem secondCountableTopology (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    SecondCountableTopology (SliceManifold F t n) :=
  have := secondCountableTopology_regularPart_of_ordConnected (F := F) hI hIn
  isEmbedding_val.secondCountableTopology

/-- **σ-compactness of the slice manifold**: second countable and locally compact. -/
theorem sigmaCompactSpace (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    SigmaCompactSpace (SliceManifold F t n) :=
  have := secondCountableTopology (F := F) (t := t) (n := n) hI hIn
  inferInstance

end SliceManifold

namespace RegularChart

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Slice maps are smooth.** -/
theorem contMDiff_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) :
    ContMDiff (𝓡 φ.dim) (𝓡 n) ∞ (φ.toSliceManifold ht hn) := by
  intro a
  set z := φ.toSliceManifold ht hn a
  rw [contMDiffAt_iff_target_of_mem_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) z)]
  refine ⟨(φ.continuous_toSliceManifold ht hn).continuousAt, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact φ.contMDiffAt_sliceManifoldChart_comp_toSliceManifold z.regularChartAt ht
    z.mem_openTimes_regularChartAt hn z.dim_regularChartAt z.pointAt (mem_chart_source _ z)

/-- **The inverse of a slice map is smooth on its open range.** -/
theorem contMDiffOn_sliceManifoldPartialHomeomorph_symm (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) [Nonempty φ.Carrier] :
    ContMDiffOn (𝓡 n) (𝓡 φ.dim) ∞ (φ.sliceManifoldPartialHomeomorph ht hn).symm
      (range (φ.toSliceManifold ht hn)) := by
  rintro _ ⟨a, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  set z := φ.toSliceManifold ht hn a
  set C := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hC : z ∈ C.source := mem_chart_source _ z
  have key : ContMDiffAt (𝓡 n) (𝓡 φ.dim) ∞ ((φ.sliceManifoldPartialHomeomorph ht hn).symm ∘ C.symm)
      (C z) := by
    refine φ.contMDiffAt_symm_comp_sliceManifoldChart_symm z.regularChartAt ht
      z.mem_openTimes_regularChartAt hn z.dim_regularChartAt z.pointAt (C.map_source hC) ?_
    change C.symm (C z) ∈ _
    rw [C.left_inv hC]
    exact mem_range_self a
  refine (key.comp z (contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hC)))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [C.open_source.mem_nhds hC] with w hw
  simp only [Function.comp_apply, C.left_inv hw]

/-- **A slice map with its inverse on the open range is a partial diffeomorphism** with source
`M'_φ`. -/
def sliceManifoldPartialDiffeomorph (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    [Nonempty φ.Carrier] :
    PartialDiffeomorph (𝓡 φ.dim) (𝓡 n) φ.Carrier (SliceManifold F t n) ∞ where
  toPartialEquiv := (φ.sliceManifoldPartialHomeomorph ht hn).toPartialEquiv
  open_source := (φ.sliceManifoldPartialHomeomorph ht hn).open_source
  open_target := (φ.sliceManifoldPartialHomeomorph ht hn).open_target
  contMDiffOn_toFun := (φ.contMDiff_toSliceManifold ht hn).contMDiffOn
  contMDiffOn_invFun := by
    have h := φ.contMDiffOn_sliceManifoldPartialHomeomorph_symm ht hn
    rwa [← sliceManifoldPartialHomeomorph_target] at h

section PartialDiffeomorph

variable (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) [Nonempty φ.Carrier]

/-- The partial diffeomorphism of a slice map is the slice map. -/
@[simp] theorem coe_sliceManifoldPartialDiffeomorph :
    ⇑(φ.sliceManifoldPartialDiffeomorph ht hn) = φ.toSliceManifold ht hn :=
  rfl

/-- The source of the partial diffeomorphism of a slice map is `M'_φ`. -/
@[simp] theorem sliceManifoldPartialDiffeomorph_source :
    (φ.sliceManifoldPartialDiffeomorph ht hn).source = univ :=
  rfl

/-- The target of the partial diffeomorphism of a slice map is its range. -/
@[simp] theorem sliceManifoldPartialDiffeomorph_target :
    (φ.sliceManifoldPartialDiffeomorph ht hn).target = range (φ.toSliceManifold ht hn) :=
  φ.sliceManifoldPartialHomeomorph_target ht hn

end PartialDiffeomorph

/-- **Slice maps are local diffeomorphisms** into the slice manifold. -/
theorem isLocalDiffeomorph_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ (φ.toSliceManifold ht hn) :=
  fun a =>
    have : Nonempty φ.Carrier := ⟨a⟩
    ⟨φ.sliceManifoldPartialDiffeomorph ht hn, mem_univ a, fun _ _ => rfl⟩

/-- **The scout's combined form** (S-FLOWBOX, FB-3): every map `f : M'_φ → SliceManifold F t n`
with `f(y) = φ(y, t)` is an open embedding and a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_sliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (f : φ.Carrier → SliceManifold F t n)
    (hf : ∀ y, ((f y : F.regularPart) : F.SpaceTime) = φ.toSpaceTime (y, ⟨t, ht.1⟩)) :
    IsOpenEmbedding f ∧ IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ f := by
  obtain rfl : f = φ.toSliceManifold ht hn :=
    funext fun y => SliceManifold.ext (Subtype.ext (hf y))
  exact ⟨φ.isOpenEmbedding_toSliceManifold ht hn, φ.isLocalDiffeomorph_toSliceManifold ht hn⟩

end RegularChart

namespace SliceManifold

variable {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M']

/-- **Smoothness on the slice manifold is read in slice maps**: if `f ∘ ι_φ` is smooth at `a`,
then `f` is smooth at `ι_φ(a)`. -/
theorem contMDiffAt_of_comp_toSliceManifold {f : SliceManifold F t n → M'} (φ : F.RegularChart)
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) {a : φ.Carrier}
    (hf : ContMDiffAt (𝓡 φ.dim) I' ∞ (f ∘ φ.toSliceManifold ht hn) a) :
    ContMDiffAt (𝓡 n) I' ∞ f (φ.toSliceManifold ht hn a) := by
  have : Nonempty φ.Carrier := ⟨a⟩
  have hopen := φ.isOpen_range_toSliceManifold ht hn
  have hmem : φ.toSliceManifold ht hn a ∈ range (φ.toSliceManifold ht hn) := mem_range_self a
  have he : ContMDiffAt (𝓡 n) (𝓡 φ.dim) ∞ (φ.sliceManifoldPartialHomeomorph ht hn).symm
      (φ.toSliceManifold ht hn a) :=
    (φ.contMDiffOn_sliceManifoldPartialHomeomorph_symm ht hn).contMDiffAt (hopen.mem_nhds hmem)
  have hf' : ContMDiffAt (𝓡 φ.dim) I' ∞ (f ∘ φ.toSliceManifold ht hn)
      ((φ.sliceManifoldPartialHomeomorph ht hn).symm (φ.toSliceManifold ht hn a)) := by
    rwa [RegularChart.sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold]
  refine (hf'.comp _ he).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hmem] with z hz
  simp only [Function.comp_apply,
    RegularChart.toSliceManifold_sliceManifoldPartialHomeomorph_symm_apply φ ht hn hz]

/-- **A map on the slice manifold is smooth if and only if its pullbacks by all slice maps are
smooth.** -/
theorem contMDiff_iff_comp_toSliceManifold {f : SliceManifold F t n → M'} :
    ContMDiff (𝓡 n) I' ∞ f ↔ ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n),
      ContMDiff (𝓡 φ.dim) I' ∞ (f ∘ φ.toSliceManifold ht hn) := by
  refine ⟨fun hf φ ht hn => hf.comp (φ.contMDiff_toSliceManifold ht hn), fun h z => ?_⟩
  have := contMDiffAt_of_comp_toSliceManifold z.regularChartAt z.mem_openTimes_regularChartAt
    z.dim_regularChartAt (h _ _ _ z.pointAt)
  rwa [toSliceManifold_pointAt] at this

end SliceManifold

end Bamler.MetricFlow

end
