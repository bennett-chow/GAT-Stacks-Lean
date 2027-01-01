/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path

/-! # A shortest path can be missing: the punctured plane

Source: page `metric-geometry/foundations/`, section `#puncture` ("Can a shortest path be
missing?"), with the length of a path from section `#distance`.

Let `E = ℝ²` with the Euclidean distance and let `X = E ∖ {0}` carry the restricted distance.
Put `A = (-1, 0)` and `B = (1, 0)`. The *length* of a continuous path `γ : [0, 1] → X` is the
supremum, over all finite partitions `0 ≤ t₀ ≤ ⋯ ≤ tₙ ≤ 1`, of `∑ dist (γ tᵢ) (γ tᵢ₊₁)`. In
Mathlib this is `eVariationOn γ Set.univ`, a value in `[0, ∞]`. Qin's `DifferentialGeometry`
library defines the intrinsic distance by the same formula,
`Metric.intrinsicEDist x y := ⨅ γ : Path x y, eVariationOn γ univ`
(`DifferentialGeometry/Topology/MetricSpace/IntrinsicEDist.lean`); this file uses only Mathlib
and writes the infimum out.

Proved here:

* `two_lt_length`: every path from `A` to `B` in `X` has length `> 2`. The first coordinate of
  `γ` runs from `-1` to `1`, so it vanishes at some time `t` (intermediate value theorem). The
  point `γ t = (0, y)` has `y ≠ 0` because it avoids the origin, so it lies at distance
  `√(1 + y²) > 1` from both `A` and `B`. The length is at least the sum of these two distances.
* `tentPath_length_le`: for `r > 0` the tent path
  `t ↦ (2t - 1, r (1 - |2t - 1|))` avoids the origin and has length `≤ 2 √(1 + r²)`, because it is
  `2 √(1 + r²)`-Lipschitz in `t`.
* `iInf_length_eq_two`: the infimum of the lengths is exactly `2`, so the intrinsic distance
  from `A` to `B` in `X` is `2`.
* `not_exists_length_eq_two`: no path from `A` to `B` in `X` has length `2`.
* `detour_length_eq`, `two_lt_detour_length`, `tendsto_detour_length`: the page's number
  `2 (1 - r) + π r = 2 + (π - 2) r`; it exceeds `2` for `r > 0` and tends to `2` as `r → 0⁺`.

The page's detours (two segments of length `1 - r` joined by a semicircle of radius `r`) are not
constructed here, and their length `2 + (π - 2) r` is not proved here as a length of a path: the
arc length of a semicircle as an `eVariationOn` is out of scope. Only the scalar identity is
checked. The tent paths play their role in `iInf_length_eq_two`: any family of paths whose
lengths tend to `2` computes the infimum.
-/

namespace RicciFlow.MetricGeometry.PuncturedPlaneLength

open scoped ENNReal

/-- The punctured plane `X = ℝ² ∖ {0}`, the points `p ≠ 0` of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, with the restricted (Euclidean) distance. -/
abbrev PuncturedPlane : Type := {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}

/-- The point `A = (-1, 0)` of the punctured plane, one unit left of the origin. -/
def leftPoint : PuncturedPlane := ⟨!₂[-1, 0], fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0⟩

/-- The point `B = (1, 0)` of the punctured plane, one unit right of the origin. -/
def rightPoint : PuncturedPlane := ⟨!₂[1, 0], fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0⟩

/-- For any map `f` from a linearly ordered set to a (pseudo-e)metric space and any
`x ≤ y ≤ z`, the two-step sum `edist (f x) (f y) + edist (f y) (f z)` is at most the total
variation of `f`, that is, at most the length of `f` (partition `x ≤ y ≤ z`). -/
theorem edist_add_edist_le_eVariationOn {α E' : Type*} [LinearOrder α] [PseudoEMetricSpace E']
    (f : α → E') {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z) :
    edist (f x) (f y) + edist (f y) (f z) ≤ eVariationOn f Set.univ := by
  calc edist (f x) (f y) + edist (f y) (f z)
      ≤ eVariationOn f (Set.univ ∩ Set.Icc x y) + eVariationOn f (Set.univ ∩ Set.Icc y z) := by
        gcongr
        · exact eVariationOn.edist_le f ⟨trivial, le_rfl, hxy⟩ ⟨trivial, hxy, le_rfl⟩
        · exact eVariationOn.edist_le f ⟨trivial, le_rfl, hyz⟩ ⟨trivial, hyz, le_rfl⟩
    _ = eVariationOn f (Set.univ ∩ Set.Icc x z) :=
        eVariationOn.Icc_add_Icc f hxy hyz (Set.mem_univ y)
    _ ≤ eVariationOn f Set.univ := eVariationOn.mono f Set.inter_subset_left

/-- A point `p = (0, y)` of the punctured plane on the vertical axis lies more than one unit from
`A = (-1, 0)`: its distance is `√(1 + y²)` and `y ≠ 0` because `p ≠ 0`. -/
theorem one_lt_dist_left (p : PuncturedPlane) (hp : (p : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    1 < dist leftPoint p := by
  have hy : (p : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    intro hy; apply p.2; ext i; fin_cases i <;> simp [hp, hy]
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp only [leftPoint, Fin.sum_univ_two, hp, Real.dist_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub,
    abs_neg, abs_one, sq_abs, one_pow]
  rw [Real.lt_sqrt zero_le_one]
  have := pow_pos (abs_pos.2 hy) 2
  rw [sq_abs] at this
  linarith

/-- A point `p = (0, y)` of the punctured plane on the vertical axis lies more than one unit from
`B = (1, 0)`: its distance is `√(1 + y²)` and `y ≠ 0` because `p ≠ 0`. -/
theorem one_lt_dist_right (p : PuncturedPlane) (hp : (p : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    1 < dist p rightPoint := by
  have hy : (p : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    intro hy; apply p.2; ext i; fin_cases i <;> simp [hp, hy]
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp only [rightPoint, Fin.sum_univ_two, hp, Real.dist_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub,
    abs_neg, abs_one, sq_abs, one_pow]
  rw [Real.lt_sqrt zero_le_one]
  have := pow_pos (abs_pos.2 hy) 2
  rw [sq_abs] at this
  linarith

/-- **Every path from `A` to `B` in `ℝ² ∖ {0}` has length greater than `2`.** Here the length of
`γ` is its total variation `eVariationOn γ Set.univ` over `[0, 1]`. Proof: the first coordinate
of `γ` is continuous, equal to `-1` at `0` and `1` at `1`, so it vanishes at some `t`; the point
`γ t` is more than one unit from `A` and from `B` (`one_lt_dist_left`, `one_lt_dist_right`, which
use `γ t ≠ 0`), and the length is at least `dist A (γ t) + dist (γ t) B`. -/
theorem two_lt_length (γ : Path leftPoint rightPoint) :
    (2 : ℝ≥0∞) < eVariationOn γ Set.univ := by
  have hc : Continuous fun t : unitInterval => ((γ t : PuncturedPlane) :
      EuclideanSpace ℝ (Fin 2)) 0 := by fun_prop
  have h0 : ((γ 0 : PuncturedPlane) : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by
    rw [γ.source]; simp [leftPoint]
  have h1 : ((γ 1 : PuncturedPlane) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    rw [γ.target]; simp [rightPoint]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h0, h1]; norm_num)
  have h := edist_add_edist_le_eVariationOn (⇑γ) (unitInterval.nonneg' (t := t))
    (unitInterval.le_one' (t := t))
  rw [γ.source, γ.target, edist_dist, edist_dist] at h
  refine lt_of_lt_of_le ?_ h
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; norm_num
  refine h2.trans_lt ?_
  exact ENNReal.add_lt_add
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [one_lt_dist_left _ ht])).2
      (one_lt_dist_left _ ht))
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [one_lt_dist_right _ ht])).2
      (one_lt_dist_right _ ht))

/-- The point `(2t - 1, r (1 - |2t - 1|))` of the tent curve of height `r > 0` at time `t ∈ ℝ`.
It is never the origin: the first coordinate vanishes only at `t = 1/2`, where the second
coordinate equals `r ≠ 0` (this uses `0 < r`). -/
def tentPoint (r : ℝ) (hr : 0 < r) (t : ℝ) : PuncturedPlane :=
  ⟨!₂[2 * t - 1, r * (1 - |2 * t - 1|)], fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
      at h0 h1
    rw [h0, abs_zero, sub_zero, mul_one] at h1
    exact hr.ne' h1⟩

/-- The tent curve `t ↦ (2t - 1, r (1 - |2t - 1|))` is Lipschitz with constant `2 √(1 + r²)`:
the first coordinate moves by `2 |s - t|`, the second by at most `2 r |s - t|`, since
`||2s - 1| - |2t - 1|| ≤ |2s - 2t|`. -/
theorem lipschitzWith_tentPoint (r : ℝ) (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (2 * √(1 + r ^ 2))) (tentPoint r hr) := by
  refine LipschitzWith.of_dist_le' fun s t => ?_
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Real.dist_eq]
  simp only [tentPoint, Fin.sum_univ_two, Real.dist_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, sq_abs]
  have hK : 0 ≤ 2 * √(1 + r ^ 2) * |s - t| := by positivity
  rw [← Real.sqrt_sq hK]
  apply Real.sqrt_le_sqrt
  have habs : (|2 * s - 1| - |2 * t - 1|) ^ 2 ≤ (2 * s - 2 * t) ^ 2 := by
    rw [← sq_abs (2 * s - 2 * t)]
    have := abs_abs_sub_abs_le_abs_sub (2 * s - 1) (2 * t - 1)
    rw [show 2 * s - 1 - (2 * t - 1) = 2 * s - 2 * t by ring] at this
    nlinarith [abs_nonneg (|2 * s - 1| - |2 * t - 1|), sq_abs (|2 * s - 1| - |2 * t - 1|)]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  nlinarith [sq_nonneg r]

/-- The tent path from `A` to `B` in `ℝ² ∖ {0}`: on `[0, 1]`, it rises linearly from `A` to the
apex `(0, r)` and descends linearly to `B`. It requires `0 < r` to avoid the origin. -/
def tentPath (r : ℝ) (hr : 0 < r) : Path leftPoint rightPoint where
  toFun t := tentPoint r hr t
  continuous_toFun := (lipschitzWith_tentPoint r hr).continuous.comp continuous_subtype_val
  source' := by
    apply Subtype.ext
    norm_num [tentPoint, leftPoint]
  target' := by
    apply Subtype.ext
    norm_num [tentPoint, rightPoint]

/-- For `r > 0` the tent path has length at most `2 √(1 + r²)`: it is `2 √(1 + r²)`-Lipschitz
in the parameter, and the parameter interval `[0, 1]` has length `1`. -/
theorem tentPath_length_le (r : ℝ) (hr : 0 < r) :
    eVariationOn (tentPath r hr) Set.univ ≤ ENNReal.ofReal (2 * √(1 + r ^ 2)) := by
  have hcomp : (⇑(tentPath r hr) : unitInterval → PuncturedPlane) =
      tentPoint r hr ∘ (Subtype.val : unitInterval → ℝ) := rfl
  have hval : eVariationOn (Subtype.val : unitInterval → ℝ) Set.univ = 1 := by
    have hm : MonotoneOn (Subtype.val : unitInterval → ℝ) Set.univ :=
      fun _ _ _ _ h => h
    have := hm.eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ 1)
    have hI : Set.univ ∩ Set.Icc (0 : unitInterval) 1 = Set.univ :=
      Set.eq_univ_of_forall fun t => ⟨trivial, unitInterval.nonneg', unitInterval.le_one'⟩
    rw [hI] at this
    rw [this]; simp
  rw [hcomp]
  calc eVariationOn (tentPoint r hr ∘ Subtype.val) Set.univ
      ≤ (Real.toNNReal (2 * √(1 + r ^ 2)) : ℝ≥0∞) *
          eVariationOn (Subtype.val : unitInterval → ℝ) Set.univ :=
        ((lipschitzWith_tentPoint r hr).lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
          (Set.mapsTo_univ _ _)
    _ = ENNReal.ofReal (2 * √(1 + r ^ 2)) := by rw [hval, mul_one]; rfl

/-- **The intrinsic distance from `A` to `B` in `ℝ² ∖ {0}` equals `2`.** The infimum over paths
of the length is `≥ 2` by `two_lt_length`, and `≤ 2 + ε` for every `ε > 0` using the tent path
of height `r = √ε`, since `2 √(1 + ε) ≤ 2 + ε`. -/
theorem iInf_length_eq_two :
    ⨅ γ : Path leftPoint rightPoint, eVariationOn γ Set.univ = 2 := by
  refine le_antisymm ?_ (le_iInf fun γ => (two_lt_length γ).le)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hr : 0 < √(ε : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 hε)
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  calc ⨅ γ : Path leftPoint rightPoint, eVariationOn γ Set.univ
      ≤ eVariationOn (tentPath _ hr) Set.univ := iInf_le _ _
    _ ≤ ENNReal.ofReal (2 * √(1 + √(ε : ℝ) ^ 2)) := tentPath_length_le _ hr
    _ ≤ ENNReal.ofReal (2 + ε) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.sq_sqrt hε0]
        have : √(1 + (ε : ℝ)) ≤ 1 + ε / 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, by nlinarith⟩
        linarith
    _ = 2 + ε := by
        rw [ENNReal.ofReal_add (by norm_num) hε0]
        simp

/-- **No shortest path:** no path from `A` to `B` in `ℝ² ∖ {0}` has length `2`, although `2` is
the infimum of the lengths (`iInf_length_eq_two`). -/
theorem not_exists_length_eq_two :
    ¬ ∃ γ : Path leftPoint rightPoint, eVariationOn γ Set.univ = 2 := by
  rintro ⟨γ, h⟩
  exact (two_lt_length γ).ne' h

/-- The page's length count for the detour of radius `r`: two segments of length `1 - r` and a
semicircle of length `π r` give `2 (1 - r) + π r = 2 + (π - 2) r`. Only this identity of real
numbers is proved; the detour itself is not constructed here. -/
theorem detour_length_eq (r : ℝ) : 2 * (1 - r) + Real.pi * r = 2 + (Real.pi - 2) * r := by
  ring

/-- For `r > 0` the detour number `2 (1 - r) + π r` exceeds `2`, because `π > 3 > 2`. -/
theorem two_lt_detour_length {r : ℝ} (hr : 0 < r) : 2 < 2 * (1 - r) + Real.pi * r := by
  have := Real.pi_gt_three
  nlinarith

/-- The detour number `2 (1 - r) + π r` tends to `2` as `r → 0` from the right. -/
theorem tendsto_detour_length :
    Filter.Tendsto (fun r : ℝ => 2 * (1 - r) + Real.pi * r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 2) := by
  have hc : Continuous fun r : ℝ => 2 * (1 - r) + Real.pi * r := by fun_prop
  have := hc.tendsto 0
  simp only [sub_zero, mul_one, mul_zero, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

end RicciFlow.MetricGeometry.PuncturedPlaneLength
