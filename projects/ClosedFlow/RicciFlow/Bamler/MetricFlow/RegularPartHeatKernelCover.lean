/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity

/-!
# Chart cylinders cover the regular part before a time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 9.12(f): "`K(x_i;·) → K(x_∞;·)` in `C^∞_loc`". The encoding of `C^∞_loc` continuity in
`IsRegularPartHeatKernel` (module `RegularPartHeatKernelDef`, fields `cinftyLoc` and
`cinftyLocZeroDim`) is chart-wise: every mixed jet of the chart representation converges
uniformly on every chart cylinder (`ChartCylinder`) whose window ends before `𝔱(x₀)`. Its module
docstring reduces `C^∞_loc` convergence on compact subsets of `R_{<𝔱(x₀)}` to this by a covering
step. This file states the covering step (review R-912f of IC-30, advisory A2); the per-point
construction is the one used inside the proof of `continuousAt_regularPartHeatKernel`.

## Main results

- `ChartCylinder.core`: the open core of a chart cylinder at an inner radius `r`: the points
  `φ(q, s)` with `s` in the open window `(τ₀, τ₁)` and Euclidean chart coordinates of `q` in the
  open ball `B(x₀', r)`. It is open in the natural topology (`ChartCylinder.isOpen_core`), and at
  each of its points `K(x;·)` is the reflected chart representation at a point of the cylinder
  `[-τ₁, -τ₀] × B̄(x₀', r)` on which `cinftyLoc` gives uniform convergence of every mixed jet
  (`ChartCylinder.exists_rep_eq_of_mem_core`).
- `exists_chartCylinder_nhds`: every point `y₀` of positive local dimension with `𝔱(y₀) < T`,
  `T ∈ I`, has a neighbourhood that is the core of a chart cylinder with `τ₂ < T`.
- `exists_finite_chartCylinder_cover`: hence finitely many such cores cover every compact set of
  points of positive local dimension before `T`.

Zero-dimensional regular points are not covered by chart cylinders (`ChartCylinder.dim_pos`);
there the encoding uses admissible time windows of zero-dimensional charts (`cinftyLocZeroDim`).
-/

open Set Filter Topology Manifold Metric
open scoped Manifold

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace ChartCylinder

variable (C : F.ChartCylinder)

/-- **The open core of a chart cylinder** at the inner radius `r`: the points `φ(q, s)` of the
chart `φ` with `s ∈ (τ₀, τ₁)`, `q` in the source of the extended chart `c` at the center and
`c(q)` (in `Coord` coordinates) in the open ball `B(x₀', r)`. -/
def core (r : ℝ) : Set F.SpaceTime :=
  C.chart.toSpaceTime '' {p | (p.2 : ℝ) ∈ Ioo C.τ₀ C.τ₁ ∧
    p.1 ∈ (extChartAt (𝓡 C.chart.dim) C.center).source ∧
    toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center p.1) ∈ ball C.ballCenter r}

/-- The core of a chart cylinder is open in the natural topology: it is the image of an open set
under the open embedding `φ`. -/
theorem isOpen_core (r : ℝ) : IsOpen (C.core r) := by
  refine C.chart.isOpenEmbedding_toSpaceTime.isOpenMap _ ?_
  have h1 : IsOpen {p : C.chart.Carrier × C.chart.times | (p.2 : ℝ) ∈ Ioo C.τ₀ C.τ₁} :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  have h2 : IsOpen ((extChartAt (𝓡 C.chart.dim) C.center).source ∩
      (fun q => toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
        (extChartAt (𝓡 C.chart.dim) C.center q)) ⁻¹' ball C.ballCenter r) :=
    ((toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).continuous.comp_continuousOn
      (continuousOn_extChartAt C.center)).isOpen_inter_preimage
      (isOpen_extChartAt_source C.center) isOpen_ball
  exact h1.inter (h2.preimage continuous_fst)

/-- **On the core, `K(x;·)` is the cylinder representation.** Every point `y` of the core at
radius `r` has reflected chart coordinates `(t, w) ∈ [-τ₁, -τ₀] × B̄(x₀', r)`, the set on which
`IsRegularPartHeatKernel.cinftyLoc` asserts uniform convergence, with `K(x; y) = rep x t w` for
every `x`. -/
theorem exists_rep_eq_of_mem_core {r : ℝ} {y : F.SpaceTime} (hy : y ∈ C.core r) :
    ∃ p ∈ Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r,
      ∀ x, F.regularPartHeatKernel x y = C.rep x p.1 p.2 := by
  obtain ⟨⟨q, s⟩, ⟨hs, hq, hball⟩, rfl⟩ := hy
  refine ⟨(-(s : ℝ), toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center q)),
    ⟨⟨neg_le_neg hs.2.le, neg_le_neg hs.1.le⟩, ball_subset_closedBall hball⟩, fun x => ?_⟩
  change _ = C.chart.reflectedKernelChart C.center x (-(s : ℝ))
    (toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim)) (extChartAt (𝓡 C.chart.dim) C.center q))
  rw [RegularChart.reflectedKernelChart_apply, neg_neg, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt (𝓡 C.chart.dim) C.center).left_inv hq]
  exact (C.chart.chartValue_of_mem _ s.2 q).symm

end ChartCylinder

/-- **Chart cylinders around a regular point (the covering step of Theorem 9.12(f)).** Let `I` be
a left-open interval, `T ∈ I`, and `y₀` a regular point of positive local dimension with
`𝔱(y₀) < T`. Then some chart cylinder `C` with `τ₂ < T` (so `cinftyLoc` applies to it for every
`x₀` with `𝔱(x₀) ≥ T`) and some radius `0 < r < R` have a core that is a neighbourhood of `y₀`.
The construction is the one inside the proof of `continuousAt_regularPartHeatKernel`. -/
theorem exists_chartCylinder_nhds (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {y₀ : F.SpaceTime} {n : ℕ} (hn : 0 < n) (hy₀ : F.HasLocalDimension y₀ n) {T : ℝ}
    (hT : T ∈ I) (hyT : (y₀.time : ℝ) < T) :
    ∃ (C : F.ChartCylinder) (r : ℝ), 0 < r ∧ r < C.radius ∧ C.τ₂ < T ∧ C.core r ∈ 𝓝 y₀ := by
  obtain ⟨φ, hφdim, hφ, ⟨q₀, s₀⟩, rfl⟩ := hy₀
  have hs₀O : (s₀ : ℝ) ∈ φ.openTimes := ⟨s₀.2, hφ⟩
  -- a time window around `s₀` before `T`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openTimes_inter_Iio hI hIl φ T hT) s₀
    ⟨hs₀O, hyT⟩
  have hmem : ∀ z : ℝ, |z - s₀| < ε → z ∈ φ.openTimes ∧ z < T := fun z hz =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
  have h₀ := hmem ((s₀ : ℝ) - ε / 2) (by
    rw [show (s₀ : ℝ) - ε / 2 - s₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have h₂ := hmem ((s₀ : ℝ) + ε / 2) (by
    rw [show (s₀ : ℝ) + ε / 2 - s₀ = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith)
  -- a coordinate ball around the chart point
  set c := extChartAt (𝓡 φ.dim) q₀ with hcdef
  set Te := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim)) with hTedef
  have hW : IsOpen (Te.symm ⁻¹' c.target) :=
    (isOpen_extChartAt_target q₀).preimage Te.symm.continuous
  have hc0 : Te (c q₀) ∈ Te.symm ⁻¹' c.target := by
    change Te.symm (Te (c q₀)) ∈ c.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target q₀
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hW _ hc0
  set R := min (ρ / 2) 1 with hRdef
  have hR : 0 < R := lt_min (by linarith) one_pos
  have hRball : closedBall (Te (c q₀)) R ⊆ Te.symm ⁻¹' c.target :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))).trans hρball
  let C : F.ChartCylinder :=
    { chart := φ, dim_pos := hφdim ▸ hn, center := q₀, ballCenter := Te (c q₀), radius := R,
      radius_pos := hR, radius_le_one := min_le_right _ _, closedBall_subset := hRball,
      τ₀ := (s₀ : ℝ) - ε / 2, τ₁ := (s₀ : ℝ) + ε / 4, τ₂ := (s₀ : ℝ) + ε / 2,
      mem₀ := h₀.1, mem₂ := h₂.1, lt₀₁ := by linarith, lt₁₂ := by linarith }
  refine ⟨C, R / 2, half_pos hR, half_lt_self hR, h₂.2, (C.isOpen_core _).mem_nhds ?_⟩
  exact ⟨(q₀, s₀), ⟨⟨by change (s₀ : ℝ) - ε / 2 < s₀; linarith,
    by change (s₀ : ℝ) < s₀ + ε / 4; linarith⟩, mem_extChartAt_source q₀,
    mem_ball_self (half_pos hR)⟩, rfl⟩

/-- **Finitely many chart cylinders cover a compact part of the regular part before `T`.** Let `I`
be a left-open interval and `T ∈ I`. Every compact set `S` of points of positive local dimension
with times before `T` is covered by the cores of finitely many chart cylinders `C` with
`τ₂ < T`, at radii `0 < r < R`. With `T = 𝔱(x₀)` this is the covering step that turns the
chart-wise fields `cinftyLoc` of `IsRegularPartHeatKernel` into `C^∞_loc` convergence on `S`. -/
theorem exists_finite_chartCylinder_cover (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {S : Set F.SpaceTime} (hS : IsCompact S) {T : ℝ}
    (hT : T ∈ I) (hpos : ∀ y ∈ S, ∃ n, 0 < n ∧ F.HasLocalDimension y n)
    (hST : ∀ y ∈ S, (y.time : ℝ) < T) :
    ∃ s : Set (F.ChartCylinder × ℝ), s.Finite ∧
      (∀ p ∈ s, 0 < p.2 ∧ p.2 < p.1.radius ∧ p.1.τ₂ < T) ∧ S ⊆ ⋃ p ∈ s, p.1.core p.2 := by
  have hex : ∀ y ∈ S, ∃ (C : F.ChartCylinder) (r : ℝ),
      0 < r ∧ r < C.radius ∧ C.τ₂ < T ∧ C.core r ∈ 𝓝 y := fun y hy => by
    obtain ⟨n, hn, hyn⟩ := hpos y hy
    exact exists_chartCylinder_nhds hI hIl hn hyn hT (hST y hy)
  choose C r hr using hex
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover' (fun y hy => (C y hy).core (r y hy))
    fun y hy => (hr y hy).2.2.2
  refine ⟨(fun y : S => (C y y.2, r y y.2)) '' (t : Set S), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨(hr y y.2).1, (hr y y.2).2.1, (hr y y.2).2.2.1⟩
  · intro z hz
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨_, ⟨y, hyt, rfl⟩, hzy⟩

end Bamler.MetricFlow
