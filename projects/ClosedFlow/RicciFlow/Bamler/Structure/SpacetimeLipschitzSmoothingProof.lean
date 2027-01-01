/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffSmoothingChildren
import RicciFlow.Bamler.Structure.RegularPartPartitionOfUnityProof

/-! # The spacetime Lipschitz smoothing child, over local children

Proves `SpacetimeLipschitzSmoothingStatement` (`Thm1560CutoffSmoothingProof.lean`) by gluing
local smoothings with a partition of unity.

* Pointwise calculus: Cauchy–Schwarz for a Riemannian metric (`metric_inner_sq_le`) and the
  dual description of `|∇f|` (`abs_mvfderiv_le_of_funDerivNorm_le`,
  `funDerivNorm_le_of_abs_mvfderiv_le`).
* `HasGradientTimeBoundsAt`: the three conditions of `IsSmoothWithGradientTimeBounds` at one
  chart point; `IsSmoothWithBoundsOn`: these conditions at chart points over an open set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Function
open RicciFlow.Geometry RicciFlow.Analysis
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A nonnegative quadratic `A - 2 t B + t² C` (with `C ≥ 0`) has `B² ≤ A C`. -/
theorem sq_le_mul_of_forall_quadratic_nonneg {A B C : ℝ}
    (hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) (hC0 : 0 ≤ C) : B ^ 2 ≤ A * C := by
  rcases hC0.eq_or_lt with hC' | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hq ((A + 1) / (2 * B))
      have key : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp
      rw [← hC', key] at h1
      linarith
    rw [hB0, ← hC']
    simp
  · have hCne : C ≠ 0 := hCpos.ne'
    have h1 := hq (B / C)
    have key : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [key, sub_nonneg, div_le_iff₀ hCpos] at h1
    linarith

/-- **Cauchy–Schwarz** for a Riemannian metric at a point. -/
theorem metric_inner_sq_le [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (y : M)
    (a b : TangentSpace I y) :
    g.inner y a b ^ 2 ≤ g.inner y a a * g.inner y b b := by
  refine sq_le_mul_of_forall_quadratic_nonneg (fun t => ?_) (metric_inner_self_nonneg g y b)
  have h := metric_inner_self_nonneg g y (a - t • b)
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul] at h
  rw [g.symm y b a] at h
  nlinarith [h]

/-- `mvfderiv` depends only on the germ. -/
theorem mvfderiv_congr_of_eventuallyEq {f f' : M → ℝ} {y : M} (h : f =ᶠ[𝓝 y] f') :
    mvfderiv I f y = mvfderiv I f' y := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

/-- `|∇f| ≤ C` gives `|df(v)| ≤ C |v|`. -/
theorem abs_mvfderiv_le_of_funDerivNorm_le [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {y : M} {C : ℝ}
    (h : _root_.Bamler.StdParabolic.funDerivNorm g 1 f y ≤ C) (v : TangentSpace I y) :
    |mvfderiv I f y v| ≤ C * Real.sqrt (g.inner y v v) := by
  rw [_root_.Bamler.StdParabolic.funDerivNorm_one g hf] at h
  have hX : mvfderiv I f y v = g.inner y (Geometry.Operator.gradientFun g f y) v :=
    (Geometry.Operator.inner_gradientFun g f y v).symm
  rw [hX, ← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (g.inner y (Geometry.Operator.gradientFun g f y) v ^ 2)
      ≤ Real.sqrt (g.inner y (Geometry.Operator.gradientFun g f y)
          (Geometry.Operator.gradientFun g f y) * g.inner y v v) :=
        Real.sqrt_le_sqrt (metric_inner_sq_le g y _ v)
    _ = Real.sqrt (g.inner y (Geometry.Operator.gradientFun g f y)
          (Geometry.Operator.gradientFun g f y)) * Real.sqrt (g.inner y v v) :=
        Real.sqrt_mul (metric_inner_self_nonneg g y _) _
    _ ≤ C * Real.sqrt (g.inner y v v) := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-- `|df(v)| ≤ C |v|` for all `v` gives `|∇f| ≤ C`. -/
theorem funDerivNorm_le_of_abs_mvfderiv_le [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {y : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : TangentSpace I y, |mvfderiv I f y v| ≤ C * Real.sqrt (g.inner y v v)) :
    _root_.Bamler.StdParabolic.funDerivNorm g 1 f y ≤ C := by
  rw [_root_.Bamler.StdParabolic.funDerivNorm_one g hf]
  have h1 := h (Geometry.Operator.gradientFun g f y)
  rw [← Geometry.Operator.inner_gradientFun g f y (Geometry.Operator.gradientFun g f y),
    abs_of_nonneg (metric_inner_self_nonneg g y _)] at h1
  change Real.sqrt (g.inner y (Geometry.Operator.gradientFun g f y)
    (Geometry.Operator.gradientFun g f y)) ≤ C
  have hs2 := Real.sq_sqrt (metric_inner_self_nonneg g y (Geometry.Operator.gradientFun g f y))
  have hs0 := Real.sqrt_nonneg (g.inner y (Geometry.Operator.gradientFun g f y)
    (Geometry.Operator.gradientFun g f y))
  nlinarith [h1, hs2, hs0]

/-- The slice `y ↦ a (y, t)` of a function smooth near `(y₀, t)` is smooth near `y₀`. -/
theorem exists_slice_contMDiffOn {a : M × ℝ → ℝ} {W : Set (M × ℝ)} {y₀ : M} {t : ℝ}
    (hW : W ∈ 𝓝 (y₀, t)) (ha : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ a W) :
    ∃ U ∈ 𝓝 y₀, U ⊆ (fun y => (y, t)) ⁻¹' W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => a (y, t)) U := by
  let ℓ : M → M × ℝ := fun y => (y, t)
  have hℓ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ ℓ := contMDiff_id.prodMk contMDiff_const
  refine ⟨ℓ ⁻¹' interior W, hℓ.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hW),
    fun y (hy : ℓ y ∈ interior W) => (interior_subset hy : ℓ y ∈ W),
    fun y (hy : ℓ y ∈ interior W) => ?_⟩
  exact (((ha (ℓ y) (interior_subset hy)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hy : W ∈ 𝓝 (ℓ y))).comp y hℓ.contMDiffAt).contMDiffWithinAt

/-- The slice of a function smooth near `(y₀, t)` is differentiable at `y₀`. -/
theorem mdifferentiableAt_slice {a : M × ℝ → ℝ} {W : Set (M × ℝ)} {y₀ : M} {t : ℝ}
    (hW : W ∈ 𝓝 (y₀, t)) (ha : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ a W) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => a (y, t)) y₀ := by
  obtain ⟨U, hU, -, hsm⟩ := exists_slice_contMDiffOn hW ha
  exact ((hsm y₀ (mem_of_mem_nhds hU)).contMDiffAt hU).mdifferentiableAt (by simp)

/-- The time line `s ↦ a (y₀, s)` of a function smooth near `(y₀, t)` is differentiable at
`t`. -/
theorem differentiableAt_timeLine {a : M × ℝ → ℝ} {W : Set (M × ℝ)} {y₀ : M} {t : ℝ}
    (hW : W ∈ 𝓝 (y₀, t)) (ha : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ a W) :
    DifferentiableAt ℝ (fun s => a (y₀, s)) t := by
  let ℓ : ℝ → M × ℝ := fun s => (y₀, s)
  have hℓ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ ℓ := contMDiff_const.prodMk contMDiff_id
  exact (((ha.contMDiffAt hW).comp _ hℓ.contMDiffAt).mdifferentiableAt
    (by simp)).differentiableAt

/-- `mvfderiv` of a finite sum. -/
theorem mvfderiv_finset_sum' {ι : Type*} (T : Finset ι) (f : ι → M → ℝ) {y : M}
    (h : ∀ i ∈ T, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) y) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => ∑ i ∈ T, f i z) y ∧
      mvfderiv I (fun z => ∑ i ∈ T, f i z) y = ∑ i ∈ T, mvfderiv I (f i) y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, mvfderiv_const 0⟩
  | insert a T ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a T)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.add ih1, by rw [mvfderiv_fun_add ha' ih1, ih2]⟩

end Generic

section Pointwise

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **The conditions of `IsSmoothWithGradientTimeBounds` at one chart point** `p`: a local
smooth extension of `f ∘ φ` near `p`, the gradient bound `Cx` and the time-derivative bound
`Ct` at `p`. -/
def HasGradientTimeBoundsAt {time : 𝓜 → ℝ} (φ : SpacetimeChart I 𝓜 time)
    (p : φ.Carrier × φ.times) (f : 𝓜 → ℝ) (Cx Ct : ℝ) : Prop :=
  (∃ w : φ.Carrier × ℝ → ℝ, ∃ W ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w W ∧
      ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → w (q.1, q.2) = f (φ q)) ∧
    (∀ g : φ.Carrier → ℝ, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ g →
      g =ᶠ[𝓝 p.1] (fun y => f (φ (y, p.2))) →
      _root_.Bamler.StdParabolic.funDerivNorm (φ.metric p.2) 1 g p.1 ≤ Cx) ∧
    ∀ w : φ.Carrier × ℝ → ℝ, ∀ W ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w W →
      (∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → w (q.1, q.2) = f (φ q)) →
      |deriv (fun s => w (p.1, s)) p.2| ≤ Ct

/-- **Smoothness with gradient and time bounds over a set `O`**: the conditions of
`IsSmoothWithGradientTimeBounds` at every chart point over `O`. -/
def IsSmoothWithBoundsOn (𝓢 : RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ) (O : Set 𝓜)
    (Cx Ct : ℝ) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ p : φ.Carrier × φ.times, φ p ∈ O → HasGradientTimeBoundsAt φ p f Cx Ct

theorem isSmoothWithGradientTimeBounds_iff (𝓢 : RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ)
    (Cx Ct : ℝ) :
    IsSmoothWithGradientTimeBounds 𝓢 f Cx Ct ↔ IsSmoothWithBoundsOn 𝓢 f univ Cx Ct :=
  ⟨fun h φ hφ p _ => h φ hφ p, fun h φ hφ p => h φ hφ p (mem_univ _)⟩

theorem HasGradientTimeBoundsAt.mono {time : 𝓜 → ℝ} {φ : SpacetimeChart I 𝓜 time}
    {p : φ.Carrier × φ.times} {f : 𝓜 → ℝ} {Cx Ct Cx' Ct' : ℝ}
    (h : HasGradientTimeBoundsAt φ p f Cx Ct) (hx : Cx ≤ Cx') (ht : Ct ≤ Ct') :
    HasGradientTimeBoundsAt φ p f Cx' Ct' :=
  ⟨h.1, fun g hg hgeq => (h.2.1 g hg hgeq).trans hx,
    fun w W hW hw hwf => (h.2.2 w W hW hw hwf).trans ht⟩

/-- The bounds at a chart point depend only on the germ of `f` at its image. -/
theorem HasGradientTimeBoundsAt.congr {time : 𝓜 → ℝ} {φ : SpacetimeChart I 𝓜 time}
    {p : φ.Carrier × φ.times} {f g : 𝓜 → ℝ} {Cx Ct : ℝ}
    (h : HasGradientTimeBoundsAt φ p f Cx Ct) (hfg : f =ᶠ[𝓝 (φ p)] g) :
    HasGradientTimeBoundsAt φ p g Cx Ct := by
  obtain ⟨B, hB, hBg⟩ := chart_exists_nhds_of_mem_nhds φ p hfg
  have hBg' : ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ B → f (φ q) = g (φ q) := hBg
  obtain ⟨⟨a, W, hW, ha, haf⟩, hgrad, htime⟩ := h
  have hpre : ∀ᶠ y in 𝓝 p.1, (y, (p.2 : ℝ)) ∈ B :=
    (Continuous.prodMk continuous_id continuous_const :
      Continuous fun y : φ.Carrier => (y, (p.2 : ℝ))).continuousAt.preimage_mem_nhds hB
  refine ⟨⟨a, W ∩ B, inter_mem hW hB, ha.mono inter_subset_left,
    fun q hq => (haf q hq.1).trans (hBg' q hq.2)⟩, fun g' hg' hg'eq => ?_,
    fun w W' hW' hw hwg => ?_⟩
  · refine hgrad g' hg' ?_
    filter_upwards [hg'eq, hpre] with y h1 h2
    rw [h1]
    exact (hBg' (y, p.2) h2).symm
  · exact htime w (W' ∩ B) (inter_mem hW' hB) (hw.mono inter_subset_left)
      fun q hq => (hwg q hq.1).trans (hBg' q hq.2).symm

/-- **The slice bound of a local extension.** If the bounds hold at `p`, then the slice of
every local smooth extension `a` of `f ∘ φ` has `|da(ξ)| ≤ Cx |ξ|` at `p`. -/
theorem HasGradientTimeBoundsAt.abs_mvfderiv_le {time : 𝓜 → ℝ} {φ : SpacetimeChart I 𝓜 time}
    {p : φ.Carrier × φ.times} {f : 𝓜 → ℝ} {Cx Ct : ℝ}
    (h : HasGradientTimeBoundsAt φ p f Cx Ct) {a : φ.Carrier × ℝ → ℝ}
    {W : Set (φ.Carrier × ℝ)} (hW : W ∈ 𝓝 (p.1, (p.2 : ℝ)))
    (ha : ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ a W)
    (haf : ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → a (q.1, q.2) = f (φ q))
    (ξ : TangentSpace (𝓡 φ.dim) p.1) :
    |mvfderiv (𝓡 φ.dim) (fun y => a (y, (p.2 : ℝ))) p.1 ξ| ≤
      Cx * Real.sqrt ((φ.metric p.2).inner p.1 ξ ξ) := by
  obtain ⟨U, hU, hUW, hsm⟩ := exists_slice_contMDiffOn hW ha
  obtain ⟨g', hg', hg'eq⟩ := exists_contMDiff_eventuallyEq_of_contMDiffOn hU hsm
  have hg'f : g' =ᶠ[𝓝 p.1] fun y => f (φ (y, p.2)) := by
    filter_upwards [hg'eq, hU] with y h1 h2
    rw [h1]
    exact haf (y, p.2) (hUW h2)
  have hb := abs_mvfderiv_le_of_funDerivNorm_le _ hg' (h.2.1 g' hg' hg'f) ξ
  rwa [mvfderiv_congr_of_eventuallyEq hg'eq] at hb

/-- Two functions differentiable along the chart line through `p` that agree at the chart
points of a neighbourhood have the same time derivative at `p` (the chart times near `p.2`
form a one-sided neighbourhood with unique derivatives). -/
theorem deriv_timeLine_eq_of_eqOn (𝓢 : RicciFlowSpacetime I 𝓜)
    (φ : SpacetimeChart I 𝓜 𝓢.time) (p : φ.Carrier × φ.times) {a b : φ.Carrier × ℝ → ℝ}
    (ha : DifferentiableAt ℝ (fun s => a (p.1, s)) p.2)
    (hb : DifferentiableAt ℝ (fun s => b (p.1, s)) p.2) {N : Set (φ.Carrier × ℝ)}
    (hN : N ∈ 𝓝 (p.1, (p.2 : ℝ)))
    (hab : ∀ s : φ.times, (p.1, (s : ℝ)) ∈ N → a (p.1, s) = b (p.1, s)) :
    deriv (fun s => a (p.1, s)) p.2 = deriv (fun s => b (p.1, s)) p.2 := by
  let ℓ : ℝ → φ.Carrier × ℝ := fun s => (p.1, s)
  have hℓ : Continuous ℓ := continuous_const.prodMk continuous_id
  let S : Set ℝ := φ.times ∩ ℓ ⁻¹' N
  have heq : EqOn (fun s => a (p.1, s)) (fun s => b (p.1, s)) S :=
    fun s hs => hab ⟨s, hs.1⟩ hs.2
  have hpS : (p.2 : ℝ) ∈ S := ⟨p.2.2, (mem_of_mem_nhds hN : (p.1, (p.2 : ℝ)) ∈ N)⟩
  have hIn : I.Nontrivial := 𝓢.nontrivial ⟨φ p⟩
  have huniq : UniqueDiffWithinAt ℝ S p.2 :=
    (uniqueDiffWithinAt_of_mem_nhdsWithin 𝓢.ordConnected hIn (φ.times_subset p.2.2)
      (φ.times_mem_nhdsWithin _ p.2.2)).inter (hℓ.continuousAt.preimage_mem_nhds hN)
  exact huniq.eq_deriv S ha.hasDerivAt.hasDerivWithinAt
    (hb.hasDerivAt.hasDerivWithinAt.congr heq (heq hpS))

/-- **The bounds from one local extension.** A local smooth extension `a` of `f ∘ φ` near `p`
whose slice has `|da(ξ)| ≤ Cx |ξ|` and whose time derivative is at most `Ct` gives the bounds
at `p` (for every other extension and every global smooth slice representative). -/
theorem hasGradientTimeBoundsAt_of_extension (𝓢 : RicciFlowSpacetime I 𝓜)
    {φ : SpacetimeChart I 𝓜 𝓢.time} {p : φ.Carrier × φ.times} {f : 𝓜 → ℝ} {Cx Ct : ℝ}
    (hCx : 0 ≤ Cx) {a : φ.Carrier × ℝ → ℝ} {W : Set (φ.Carrier × ℝ)}
    (hW : W ∈ 𝓝 (p.1, (p.2 : ℝ))) (ha : ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ a W)
    (haf : ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ W → a (q.1, q.2) = f (φ q))
    (hx : ∀ ξ : TangentSpace (𝓡 φ.dim) p.1,
      |mvfderiv (𝓡 φ.dim) (fun y => a (y, (p.2 : ℝ))) p.1 ξ| ≤
        Cx * Real.sqrt ((φ.metric p.2).inner p.1 ξ ξ))
    (ht : |deriv (fun s => a (p.1, s)) p.2| ≤ Ct) :
    HasGradientTimeBoundsAt φ p f Cx Ct := by
  refine ⟨⟨a, W, hW, ha, haf⟩, fun g hg hgeq => ?_, fun w W' hW' hw hwf => ?_⟩
  · have hpre : ∀ᶠ y in 𝓝 p.1, (y, (p.2 : ℝ)) ∈ W :=
      (Continuous.prodMk continuous_id continuous_const :
        Continuous fun y : φ.Carrier => (y, (p.2 : ℝ))).continuousAt.preimage_mem_nhds hW
    have hga : g =ᶠ[𝓝 p.1] fun y => a (y, (p.2 : ℝ)) := by
      filter_upwards [hgeq, hpre] with y h1 h2
      rw [h1]
      exact (haf (y, p.2) h2).symm
    refine funDerivNorm_le_of_abs_mvfderiv_le _ hg hCx fun ξ => ?_
    rw [mvfderiv_congr_of_eventuallyEq hga]
    exact hx ξ
  · rw [deriv_timeLine_eq_of_eqOn 𝓢 φ p (differentiableAt_timeLine hW' hw)
      (differentiableAt_timeLine hW ha) (inter_mem hW hW')
      fun s hs => (hwf (p.1, s) hs.2).trans (haf (p.1, s) hs.1).symm]
    exact ht

/-- Constants have bounds `0`. -/
theorem hasGradientTimeBoundsAt_const (𝓢 : RicciFlowSpacetime I 𝓜)
    (φ : SpacetimeChart I 𝓜 𝓢.time) (p : φ.Carrier × φ.times) (c : ℝ) :
    HasGradientTimeBoundsAt φ p (fun _ => c) 0 0 :=
  hasGradientTimeBoundsAt_of_extension 𝓢 le_rfl (a := fun _ => c) univ_mem contMDiffOn_const
    (fun _ _ => rfl) (fun ξ => by simp [mvfderiv_const]) (by simp)

/-- **Finite sums of products.** If `A n` and `C n` have bounds at `p`, then `∑ A n * C n` has
the bounds `∑ (|A n| Cx n + |C n| Ax n)` (spatial) and `∑ (|A n| Ct n + |C n| At n)` (time),
with values taken at `φ p`. -/
theorem hasGradientTimeBoundsAt_sum_mul (𝓢 : RicciFlowSpacetime I 𝓜)
    {φ : SpacetimeChart I 𝓜 𝓢.time} {p : φ.Carrier × φ.times} {ι : Type*} (T : Finset ι)
    {A C : ι → 𝓜 → ℝ} {Ax At Cx Ct : ι → ℝ}
    (hA : ∀ n ∈ T, HasGradientTimeBoundsAt φ p (A n) (Ax n) (At n))
    (hC : ∀ n ∈ T, HasGradientTimeBoundsAt φ p (C n) (Cx n) (Ct n))
    (hAx : ∀ n ∈ T, 0 ≤ Ax n) (hCx : ∀ n ∈ T, 0 ≤ Cx n) :
    HasGradientTimeBoundsAt φ p (fun z => ∑ n ∈ T, A n z * C n z)
      (∑ n ∈ T, (|A n (φ p)| * Cx n + |C n (φ p)| * Ax n))
      (∑ n ∈ T, (|A n (φ p)| * Ct n + |C n (φ p)| * At n)) := by
  classical
  choose! a Wa hWa ha haA using fun n (hn : n ∈ T) => (hA n hn).1
  choose! c Wc hWc hc hcC using fun n (hn : n ∈ T) => (hC n hn).1
  set N : Set (φ.Carrier × ℝ) := ⋂ n ∈ T, (Wa n ∩ Wc n) with hNdef
  have hN : N ∈ 𝓝 (p.1, (p.2 : ℝ)) :=
    (Filter.biInter_finset_mem T).2 fun n hn => inter_mem (hWa n hn) (hWc n hn)
  have hNa : ∀ n ∈ T, N ⊆ Wa n := fun n hn r hr => (mem_iInter₂.1 hr n hn).1
  have hNc : ∀ n ∈ T, N ⊆ Wc n := fun n hn r hr => (mem_iInter₂.1 hr n hn).2
  have hF : ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun r => ∑ n ∈ T, a n r * c n r) N :=
    contMDiffOn_finsetSum fun n hn =>
      ((ha n hn).mono (hNa n hn)).mul ((hc n hn).mono (hNc n hn))
  have hFv : ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ N →
      (fun r => ∑ n ∈ T, a n r * c n r) (q.1, q.2) = ∑ n ∈ T, A n (φ q) * C n (φ q) :=
    fun q hq => Finset.sum_congr rfl fun n hn => by
      rw [haA n hn q (hNa n hn hq), hcC n hn q (hNc n hn hq)]
  have hpN : (p.1, (p.2 : ℝ)) ∈ N := mem_of_mem_nhds hN
  have hap : ∀ n ∈ T, a n (p.1, p.2) = A n (φ p) := fun n hn => haA n hn p (hNa n hn hpN)
  have hcp : ∀ n ∈ T, c n (p.1, p.2) = C n (φ p) := fun n hn => hcC n hn p (hNc n hn hpN)
  refine hasGradientTimeBoundsAt_of_extension 𝓢 (Finset.sum_nonneg fun n hn =>
    add_nonneg (mul_nonneg (abs_nonneg _) (hCx n hn)) (mul_nonneg (abs_nonneg _) (hAx n hn)))
    hN hF hFv (fun ξ => ?_) ?_
  · have hda : ∀ n ∈ T, MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ, ℝ)
        (fun y => a n (y, (p.2 : ℝ))) p.1 := fun n hn =>
      mdifferentiableAt_slice (hWa n hn) (ha n hn)
    have hdc : ∀ n ∈ T, MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ, ℝ)
        (fun y => c n (y, (p.2 : ℝ))) p.1 := fun n hn =>
      mdifferentiableAt_slice (hWc n hn) (hc n hn)
    obtain ⟨-, hsum⟩ := mvfderiv_finset_sum' T
      (fun n y => a n (y, (p.2 : ℝ)) * c n (y, (p.2 : ℝ))) fun n hn => (hda n hn).mul (hdc n hn)
    have hval : mvfderiv (𝓡 φ.dim)
        (fun y => ∑ n ∈ T, a n (y, (p.2 : ℝ)) * c n (y, (p.2 : ℝ))) p.1 ξ =
        ∑ n ∈ T, (a n (p.1, p.2) * mvfderiv (𝓡 φ.dim) (fun y => c n (y, (p.2 : ℝ))) p.1 ξ +
          c n (p.1, p.2) * mvfderiv (𝓡 φ.dim) (fun y => a n (y, (p.2 : ℝ))) p.1 ξ) := by
      rw [hsum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [mvfderiv_fun_mul (hda n hn) (hdc n hn)]
      rfl
    change |mvfderiv (𝓡 φ.dim)
      (fun y => ∑ n ∈ T, a n (y, (p.2 : ℝ)) * c n (y, (p.2 : ℝ))) p.1 ξ| ≤ _
    rw [hval, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have h1 := (hC n hn).abs_mvfderiv_le (hWc n hn) (hc n hn) (hcC n hn) ξ
    have h2 := (hA n hn).abs_mvfderiv_le (hWa n hn) (ha n hn) (haA n hn) ξ
    rw [hap n hn, hcp n hn]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (A n (φ p))),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (C n (φ p)))]
  · have hta : ∀ n ∈ T, HasDerivAt (fun s => a n (p.1, s))
        (deriv (fun s => a n (p.1, s)) p.2) p.2 := fun n hn =>
      (differentiableAt_timeLine (hWa n hn) (ha n hn)).hasDerivAt
    have htc : ∀ n ∈ T, HasDerivAt (fun s => c n (p.1, s))
        (deriv (fun s => c n (p.1, s)) p.2) p.2 := fun n hn =>
      (differentiableAt_timeLine (hWc n hn) (hc n hn)).hasDerivAt
    have hD : HasDerivAt (fun s => ∑ n ∈ T, a n (p.1, s) * c n (p.1, s))
        (∑ n ∈ T, (deriv (fun s => a n (p.1, s)) p.2 * c n (p.1, p.2) +
          a n (p.1, p.2) * deriv (fun s => c n (p.1, s)) p.2)) p.2 :=
      HasDerivAt.fun_sum fun n hn => (hta n hn).mul (htc n hn)
    change |deriv (fun s => ∑ n ∈ T, a n (p.1, s) * c n (p.1, s)) p.2| ≤ _
    rw [hD.deriv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have h1 := (hC n hn).2.2 (c n) (Wc n) (hWc n hn) (hc n hn) (hcC n hn)
    have h2 := (hA n hn).2.2 (a n) (Wa n) (hWa n hn) (ha n hn) (haA n hn)
    rw [hap n hn, hcp n hn]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (A n (φ p))),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (C n (φ p)))]

/-- Two products. -/
theorem hasGradientTimeBoundsAt_mul_add_mul (𝓢 : RicciFlowSpacetime I 𝓜)
    {φ : SpacetimeChart I 𝓜 𝓢.time} {p : φ.Carrier × φ.times} {A C A' C' : 𝓜 → ℝ}
    {Ax At Cx Ct Ax' At' Cx' Ct' : ℝ}
    (hA : HasGradientTimeBoundsAt φ p A Ax At) (hC : HasGradientTimeBoundsAt φ p C Cx Ct)
    (hA' : HasGradientTimeBoundsAt φ p A' Ax' At')
    (hC' : HasGradientTimeBoundsAt φ p C' Cx' Ct')
    (hAx : 0 ≤ Ax) (hCx : 0 ≤ Cx) (hAx' : 0 ≤ Ax') (hCx' : 0 ≤ Cx') :
    HasGradientTimeBoundsAt φ p (fun z => A z * C z + A' z * C' z)
      (|A (φ p)| * Cx + |C (φ p)| * Ax + (|A' (φ p)| * Cx' + |C' (φ p)| * Ax'))
      (|A (φ p)| * Ct + |C (φ p)| * At + (|A' (φ p)| * Ct' + |C' (φ p)| * At')) := by
  have h := hasGradientTimeBoundsAt_sum_mul 𝓢 (Finset.univ : Finset Bool)
    (A := fun b => if b then A else A') (C := fun b => if b then C else C')
    (Ax := fun b => if b then Ax else Ax') (At := fun b => if b then At else At')
    (Cx := fun b => if b then Cx else Cx') (Ct := fun b => if b then Ct else Ct')
    (fun b _ => by cases b <;> simpa) (fun b _ => by cases b <;> simpa)
    (fun b _ => by cases b <;> simpa) (fun b _ => by cases b <;> simpa)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  exact h

/-- Adding a constant does not change the bounds. -/
theorem HasGradientTimeBoundsAt.add_const (𝓢 : RicciFlowSpacetime I 𝓜)
    {φ : SpacetimeChart I 𝓜 𝓢.time} {p : φ.Carrier × φ.times} {f : 𝓜 → ℝ} {Cx Ct : ℝ}
    (h : HasGradientTimeBoundsAt φ p f Cx Ct) (hCx : 0 ≤ Cx) (c : ℝ) :
    HasGradientTimeBoundsAt φ p (fun z => f z + c) Cx Ct := by
  obtain ⟨a, W, hW, ha, haf⟩ := h.1
  refine hasGradientTimeBoundsAt_of_extension 𝓢 hCx (a := fun r => a r + c) hW
    (ha.add contMDiffOn_const) (fun q hq => by simp only [haf q hq]) (fun ξ => ?_) ?_
  · have hda := mdifferentiableAt_slice hW ha
    change |mvfderiv (𝓡 φ.dim) (fun y => a (y, (p.2 : ℝ)) + c) p.1 ξ| ≤ _
    rw [mvfderiv_fun_add hda mdifferentiableAt_const, mvfderiv_const, add_zero]
    exact h.abs_mvfderiv_le hW ha haf ξ
  · rw [deriv_add_const]
    exact h.2.2 a W hW ha haf

end Pointwise

section LocalClass

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **Locally bounded smoothness at `z`**: near `z`, `f` is bounded by `C` and smooth with
gradient and time-derivative bounds `C`. -/
def IsLocallyBoundedSmooth (𝓢 : RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ) (z : 𝓜) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 z, (∀ x ∈ N, |f x| ≤ C) ∧ IsSmoothWithBoundsOn 𝓢 f N C C

/-- **Locally bounded smoothness is a local function class.** -/
theorem isLocallyBoundedSmooth_localFunctionClass (𝓢 : RicciFlowSpacetime I 𝓜) :
    LocalFunctionClass (IsLocallyBoundedSmooth 𝓢) where
  congr := by
    intro f g z hfg hf
    obtain ⟨C, hC, N, hN, hb, hs⟩ := hf
    refine ⟨C, hC, N ∩ interior {x | f x = g x}, inter_mem hN (interior_mem_nhds.2 hfg),
      fun x hx => ?_, fun φ hφ p hp => (hs φ hφ p hp.1).congr
        (mem_interior_iff_mem_nhds.1 hp.2)⟩
    have hxe : x ∈ {x | f x = g x} := interior_subset hx.2
    rw [← show f x = g x from hxe]
    exact hb x hx.1
  const := fun c z => ⟨|c|, abs_nonneg c, univ, univ_mem, fun _ _ => le_rfl,
    fun φ _ p _ => (hasGradientTimeBoundsAt_const 𝓢 φ p c).mono (abs_nonneg c) (abs_nonneg c)⟩
  add := by
    intro f g z hf hg
    obtain ⟨C₁, hC₁, N₁, hN₁, hb₁, hs₁⟩ := hf
    obtain ⟨C₂, hC₂, N₂, hN₂, hb₂, hs₂⟩ := hg
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, N₁ ∩ N₂, inter_mem hN₁ hN₂, fun x hx => ?_,
      fun φ hφ p hp => ?_⟩
    · rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add (hb₁ x hx.1) (hb₂ x hx.2))
    · have h := hasGradientTimeBoundsAt_mul_add_mul 𝓢 (hasGradientTimeBoundsAt_const 𝓢 φ p 1)
        (hs₁ φ hφ p hp.1) (hasGradientTimeBoundsAt_const 𝓢 φ p 1) (hs₂ φ hφ p hp.2) le_rfl hC₁
        le_rfl hC₂
      refine (h.congr (Eventually.of_forall fun y => ?_)).mono ?_ ?_
      · simp
      · simp
      · simp
  sub := by
    intro f g z hf hg
    obtain ⟨C₁, hC₁, N₁, hN₁, hb₁, hs₁⟩ := hf
    obtain ⟨C₂, hC₂, N₂, hN₂, hb₂, hs₂⟩ := hg
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, N₁ ∩ N₂, inter_mem hN₁ hN₂, fun x hx => ?_,
      fun φ hφ p hp => ?_⟩
    · rw [Pi.sub_apply]
      refine (abs_sub_le (f x) 0 (g x)).trans ?_
      simp only [sub_zero, zero_sub, abs_neg]
      exact add_le_add (hb₁ x hx.1) (hb₂ x hx.2)
    · have h := hasGradientTimeBoundsAt_mul_add_mul 𝓢 (hasGradientTimeBoundsAt_const 𝓢 φ p 1)
        (hs₁ φ hφ p hp.1) (hasGradientTimeBoundsAt_const 𝓢 φ p (-1)) (hs₂ φ hφ p hp.2) le_rfl
        hC₁ le_rfl hC₂
      refine (h.congr (Eventually.of_forall fun y => ?_)).mono ?_ ?_
      · simp [sub_eq_add_neg]
      · simp
      · simp
  mul := by
    intro f g z hf hg
    obtain ⟨C₁, hC₁, N₁, hN₁, hb₁, hs₁⟩ := hf
    obtain ⟨C₂, hC₂, N₂, hN₂, hb₂, hs₂⟩ := hg
    refine ⟨2 * (C₁ * C₂), by positivity, N₁ ∩ N₂, inter_mem hN₁ hN₂, fun x hx => ?_,
      fun φ hφ p hp => ?_⟩
    · rw [Pi.mul_apply, abs_mul]
      nlinarith [mul_le_mul (hb₁ x hx.1) (hb₂ x hx.2) (abs_nonneg _) hC₁, mul_nonneg hC₁ hC₂]
    · have h := hasGradientTimeBoundsAt_mul_add_mul 𝓢 (hs₁ φ hφ p hp.1) (hs₂ φ hφ p hp.2)
        (hasGradientTimeBoundsAt_const 𝓢 φ p 0) (hasGradientTimeBoundsAt_const 𝓢 φ p 0) hC₁ hC₂
        le_rfl le_rfl
      have k₁ := mul_le_mul_of_nonneg_right (hb₁ _ hp.1) hC₂
      have k₂ := mul_le_mul_of_nonneg_right (hb₂ _ hp.2) hC₁
      refine (h.congr (Eventually.of_forall fun y => ?_)).mono ?_ ?_
      · simp
      · simp only [abs_zero, mul_zero, add_zero]
        nlinarith
      · simp only [abs_zero, mul_zero, add_zero]
        nlinarith

/-- A function with global bounds and values in `[0, 1]` is locally bounded smooth. -/
theorem isLocallyBoundedSmooth_of_bounds (𝓢 : RicciFlowSpacetime I 𝓜) {b : 𝓜 → ℝ} {M : ℝ}
    (h0 : ∀ z, 0 ≤ b z) (h1 : ∀ z, b z ≤ 1) (hM : IsSmoothWithGradientTimeBounds 𝓢 b M M)
    (z : 𝓜) : IsLocallyBoundedSmooth 𝓢 b z :=
  ⟨max M 1, zero_le_one.trans (le_max_right _ _), univ, univ_mem,
    fun x _ => (abs_le.2 ⟨by linarith [h0 x], h1 x⟩).trans (le_max_right _ _),
    fun φ hφ p _ => HasGradientTimeBoundsAt.mono (hM φ hφ p) (le_max_left _ _)
      (le_max_left _ _)⟩

/-- **Global bounds from compact support.** A locally bounded smooth function whose support has
closure inside a compact set has global gradient and time-derivative bounds. -/
theorem exists_global_bounds_of_isCompact (𝓢 : RicciFlowSpacetime I 𝓜) {f : 𝓜 → ℝ}
    (hP : ∀ z, IsLocallyBoundedSmooth 𝓢 f z) {K : Set 𝓜} (hK : IsCompact K)
    (hKs : closure (support f) ⊆ K) :
    ∃ M : ℝ, 0 ≤ M ∧ IsSmoothWithGradientTimeBounds 𝓢 f M M := by
  choose C hC0 N hN _ hNs using hP
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover (fun z => interior (N z))
    fun z _ => interior_mem_nhds.2 (hN z)
  have hM0 : 0 ≤ ∑ z ∈ t, C z := Finset.sum_nonneg fun z _ => hC0 z
  refine ⟨∑ z ∈ t, C z, hM0, fun φ hφ p => ?_⟩
  by_cases hp : φ p ∈ closure (support f)
  · obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (htK (hKs hp))
    exact (hNs z φ hφ p (interior_subset hpz)).mono
      (Finset.single_le_sum (fun z _ => hC0 z) hz) (Finset.single_le_sum (fun z _ => hC0 z) hz)
  · have hf0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 (φ p)] f := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with y hy
      exact (notMem_support.1 fun h => hy (subset_closure h)).symm
    exact ((hasGradientTimeBoundsAt_const 𝓢 φ p 0).congr hf0).mono hM0 hM0

end LocalClass

/-! ## Chart invariance -/

section Transfer

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **Chart invariance of the bounds.** If the bounds hold at a chart point `q` of `φ`, they
hold at every chart point `p` of a compatible chart `ψ` with the same image: near `p` the
transition is `(y, s) ↦ (χ y, s)` with `χ` a `g'_s`-isometry, so the slice differential is
`da ∘ dχ` and the time derivative is unchanged. -/
theorem HasGradientTimeBoundsAt.transfer (𝓢 : RicciFlowSpacetime I 𝓜)
    {φ ψ : SpacetimeChart I 𝓜 𝓢.time} (hψφ : ψ.Compatible φ) {p : ψ.Carrier × ψ.times}
    {q : φ.Carrier × φ.times} (hpq : ψ p = φ q) {f : 𝓜 → ℝ} {Cx Ct : ℝ} (hCx : 0 ≤ Cx)
    (h : HasGradientTimeBoundsAt φ q f Cx Ct) : HasGradientTimeBoundsAt ψ p f Cx Ct := by
  obtain ⟨χ, U, J, hU, hpU, hχp, hJ, -, hJφ, hχ, hiso, htrans⟩ := hψφ p q hpq
  rcases q with ⟨q1, q2, hq2⟩
  have hpq2 : (p.2 : ℝ) = q2 := by
    have h1 := 𝓢.time_chart_apply ψ p
    rw [hpq, 𝓢.time_chart_apply] at h1
    exact h1.symm
  change χ p.1 = q1 at hχp
  subst hχp hpq2
  have hpJ : (p.2 : ℝ) ∈ J := mem_of_mem_nhdsWithin (ψ.times_subset p.2.2) hJ
  obtain ⟨O, hO, hpO, hOJ⟩ := mem_nhdsWithin.1 hJ
  obtain ⟨a, W, hW, ha, haf⟩ := h.1
  have hW' : W ∈ 𝓝 (χ p.1, (p.2 : ℝ)) := hW
  let Φ : ψ.Carrier × ℝ → φ.Carrier × ℝ := fun r => (χ r.1, r.2)
  have hΦ : ContMDiffOn ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) ∞ Φ
      (U ×ˢ univ) :=
    (hχ.contMDiffOn.comp contMDiff_fst.contMDiffOn fun r hr => hr.1).prodMk
      contMDiff_snd.contMDiffOn
  have hUp : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (p.1, (p.2 : ℝ)) :=
    prod_mem_nhds (hU.mem_nhds hpU) univ_mem
  have hpre : Φ ⁻¹' W ∈ 𝓝 (p.1, (p.2 : ℝ)) :=
    (hΦ.continuousOn.continuousAt hUp).preimage_mem_nhds hW'
  set W₂ : Set (ψ.Carrier × ℝ) := (U ×ˢ O) ∩ Φ ⁻¹' W with hW₂def
  have hW₂ : W₂ ∈ 𝓝 (p.1, (p.2 : ℝ)) :=
    inter_mem (prod_mem_nhds (hU.mem_nhds hpU) (hO.mem_nhds hpO)) hpre
  have ha₂ : ContMDiffOn ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun r => a (χ r.1, r.2)) W₂ :=
    ha.comp (hΦ.mono fun r hr => ⟨hr.1.1, mem_univ _⟩) fun r hr => hr.2
  have haf₂ : ∀ r : ψ.Carrier × ψ.times, (r.1, (r.2 : ℝ)) ∈ W₂ →
      a (χ r.1, r.2) = f (ψ r) := by
    intro r hr
    have hrJ : (r.2 : ℝ) ∈ J := hOJ ⟨hr.1.2, ψ.times_subset r.2.2⟩
    have h1 : ψ r = φ (χ r.1, ⟨r.2, hJφ hrJ⟩) := htrans r.1 hr.1.1 r.2 r.2.2 (hJφ hrJ) hrJ
    rw [h1]
    exact haf (χ r.1, ⟨r.2, hJφ hrJ⟩) hr.2
  have hdχ : MDifferentiableAt (𝓡 ψ.dim) (𝓡 φ.dim) χ p.1 :=
    (hχ ⟨p.1, hpU⟩).mdifferentiableAt (by simp)
  have hda : MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ, ℝ) (fun y => a (y, (p.2 : ℝ))) (χ p.1) :=
    mdifferentiableAt_slice hW' ha
  refine hasGradientTimeBoundsAt_of_extension 𝓢 hCx hW₂ ha₂ haf₂ (fun ξ => ?_) ?_
  · change |mvfderiv (𝓡 ψ.dim) ((fun y => a (y, (p.2 : ℝ))) ∘ χ) p.1 ξ| ≤ _
    rw [mvfderiv_comp_apply p.1 hda hdχ ξ]
    have hb := h.abs_mvfderiv_le hW ha haf (mfderiv (𝓡 ψ.dim) (𝓡 φ.dim) χ p.1 ξ)
    have hi := hiso p.2 hpJ p.1 hpU ξ ξ
    refine hb.trans (le_of_eq ?_)
    change Cx * Real.sqrt ((φ.metric p.2).inner (χ p.1) (mfderiv (𝓡 ψ.dim) (𝓡 φ.dim) χ p.1 ξ)
      (mfderiv (𝓡 ψ.dim) (𝓡 φ.dim) χ p.1 ξ)) = _
    rw [hi]
  · exact h.2.2 a W hW ha haf

end Transfer

/-! ## The children -/

/-- **Child (local smoothing).** Under the hypotheses of `SpacetimeLipschitzSmoothingStatement`
(without second countability), every point `x` has an open neighbourhood `O`, fixed before the
tolerance, such that for every `ε > 0` some `w` is `ε`-close to `u` on `O` and smooth over `O`
with `|∇w| ≤ Lx + ε` and `|∂_𝔱 w| ≤ Lt + ε`.

*Why true.* Take a coordinate ball `B` of `M'` around the chart point of `x` in an atlas chart
`φ` and a compact time interval `J` around its time, small enough that `g'_s(y)` is within a
factor `1 + ε'` of the constant coefficient metric `g'_{t₀}(y₀)` on `B × J`
(`IsRicciFlowOn.locallySmooth`). A locally `Lx`-Lipschitz function of a length space is
`Lx`-Lipschitz for the length distance, so in these coordinates `u ∘ φ` satisfies
`|u(a, s) - u(b, s')| ≤ Lx (1 + ε') |a - b|_{g'_{t₀}(y₀)} + Lt |s - s'|` on `B × J`; extend it
to `ℝⁿ × ℝ` with the same gauge (McShane) and mollify
(`GaugeLipschitz.abs_normed_convolution_sub_le`). The spatial differential is at most
`Lx (1 + ε')²` in `g'_s` and the time derivative at most `Lt`; in other atlas charts the
same bounds hold because transitions are `(y, s) ↦ (χ y, s)` with `χ` a `g'_s`-isometry
(`SpacetimeChart.Compatible`). -/
def SpacetimeLocalLipschitzSmoothingStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (u : 𝓜 → ℝ) (Lx Lt : ℝ), 0 ≤ Lx → 0 ≤ Lt → Continuous u →
    (∀ φ ∈ 𝓢.atlas, ∀ (t : φ.times) (y : φ.Carrier), ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      ENNReal.ofReal |u (φ (a, t)) - u (φ (b, t))| ≤
        ENNReal.ofReal Lx * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b) →
    (∀ φ ∈ 𝓢.atlas, ∀ (y : φ.Carrier) (s t : φ.times),
      |u (φ (y, s)) - u (φ (y, t))| ≤ Lt * |(s : ℝ) - t|) →
    ∀ x : 𝓜, ∃ O : Set 𝓜, IsOpen O ∧ x ∈ O ∧ ∀ ε : ℝ, 0 < ε → ∃ w : 𝓜 → ℝ,
      (∀ z ∈ O, |w z - u z| ≤ ε) ∧ IsSmoothWithBoundsOn 𝓢 w O (Lx + ε) (Lt + ε)

/-- **Child (bumps with bounded derivatives).** Every point `x` of an open set `V` of a Ricci
flow spacetime carries a bump `b : 𝓜 → [0, 1]`, equal to `1` near `x`, whose support has
compact closure inside `V`, and which is smooth with global gradient and time-derivative
bounds.

*Why true.* The bump of `exists_chartBump`: `b(φ(y, s)) = f(y) c(s)` for a smooth bump `f`
on `M'` and a bump `c` in time, extended by zero; its support lies in `φ(K)`, `K` compact,
which is closed in the Hausdorff spacetime. Its spatial gradient in `φ` is `c(s) df(y)`,
bounded on `K` since `g'_s` depends continuously on `(y, s)` up to the ends of `I'`
(`IsRicciFlowOn.locallySmooth`); its time derivative is `f(y) c'(s)`. In another atlas chart
the transition is `(y, s) ↦ (χ y, s)` with `χ` a `g'_s`-isometry, so both bounds are the same;
off `φ(K)` the bump vanishes near the point. -/
def SpacetimeBoundedBumpStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    {V : Set 𝓜}, IsOpen V → ∀ x ∈ V,
    ∃ b : 𝓜 → ℝ, (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ 1) ∧ b =ᶠ[𝓝 x] 1 ∧
      IsCompact (closure (support b)) ∧ closure (support b) ⊆ V ∧
      ∃ M : ℝ, IsSmoothWithGradientTimeBounds 𝓢 b M M

/-- **Child (local smoothing in one chart).** Under the hypotheses of
`SpacetimeLipschitzSmoothingStatement` (without second countability), every point `x` lies in
an open set `O` inside the image of one atlas chart `φ`, fixed before the tolerance, such that
for every `ε > 0` some `w` is `ε`-close to `u` on `O` and has, at every chart point of `φ` over
`O`, the bounds `|∇w| ≤ Lx + ε`, `|∂_𝔱 w| ≤ Lt + ε` in `φ`.

*Why true.* As for `SpacetimeLocalLipschitzSmoothingStatement`, without the chart change:
mollify `u ∘ φ` in a coordinate patch `B × J` on which `g'_s(y)` is within a factor `1 + ε'` of
`g'_{t₀}(y₀)`, after extending it from the patch with the same anisotropic Lipschitz gauge. -/
def SpacetimeChartLipschitzSmoothingStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (u : 𝓜 → ℝ) (Lx Lt : ℝ), 0 ≤ Lx → 0 ≤ Lt → Continuous u →
    (∀ φ ∈ 𝓢.atlas, ∀ (t : φ.times) (y : φ.Carrier), ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      ENNReal.ofReal |u (φ (a, t)) - u (φ (b, t))| ≤
        ENNReal.ofReal Lx * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b) →
    (∀ φ ∈ 𝓢.atlas, ∀ (y : φ.Carrier) (s t : φ.times),
      |u (φ (y, s)) - u (φ (y, t))| ≤ Lt * |(s : ℝ) - t|) →
    ∀ x : 𝓜, ∃ φ ∈ 𝓢.atlas, ∃ O : Set 𝓜, IsOpen O ∧ x ∈ O ∧ O ⊆ range φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : 𝓜 → ℝ, (∀ z ∈ O, |w z - u z| ≤ ε) ∧
        ∀ q : φ.Carrier × φ.times, φ q ∈ O → HasGradientTimeBoundsAt φ q w (Lx + ε) (Lt + ε)

/-- **Child (a bump in one chart with bounded derivatives).** Every point `x` of an open set
`V` carries, for some atlas chart `φ`, a bump `b : 𝓜 → [0, 1]`, equal to `1` near `x`, whose
support has compact closure inside `V ∩ range φ`, with bounds `M` at every chart point of `φ`.

*Why true.* `b(φ(y, s)) = f(y) c(s)` for a smooth bump `f` on `M'` and a bump `c` in time,
extended by zero, as in `exists_chartBump`; its support lies in `φ(K)` with `K` compact. In
`φ`, the slice differential is `c(s) df(y)`, bounded on `K` because `g'_s` depends continuously
on `(y, s)` up to the ends of `I'` (`IsRicciFlowOn.locallySmooth`), and the time derivative is
`f(y) c'(s)`. -/
def SpacetimeChartBumpStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    {V : Set 𝓜}, IsOpen V → ∀ x ∈ V, ∃ φ ∈ 𝓢.atlas,
    ∃ b : 𝓜 → ℝ, (∀ z, 0 ≤ b z) ∧ (∀ z, b z ≤ 1) ∧ b =ᶠ[𝓝 x] 1 ∧
      IsCompact (closure (support b)) ∧ closure (support b) ⊆ V ∩ range φ ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ q : φ.Carrier × φ.times, HasGradientTimeBoundsAt φ q b M M

/-- The local smoothing child from its one-chart form, by chart invariance. -/
theorem spacetimeLocalLipschitzSmoothing_of_chart
    (h : SpacetimeChartLipschitzSmoothingStatement.{u}) :
    SpacetimeLocalLipschitzSmoothingStatement.{u} := by
  intro I 𝓜 _ 𝓢 u Lx Lt hLx hLt hu hsp htm x
  obtain ⟨φ, hφ, O, hO, hxO, hOφ, hw⟩ := h 𝓢 u Lx Lt hLx hLt hu hsp htm x
  refine ⟨O, hO, hxO, fun ε hε => ?_⟩
  obtain ⟨w, hwu, hwb⟩ := hw ε hε
  refine ⟨w, hwu, fun ψ hψ p hp => ?_⟩
  obtain ⟨q, hq⟩ := hOφ hp
  have hqO : φ q ∈ O := by rw [hq]; exact hp
  exact (hwb q hqO).transfer 𝓢 (𝓢.compatible ψ hψ φ hφ) hq.symm (by linarith)

/-- The bump child from its one-chart form, by chart invariance. -/
theorem spacetimeBoundedBump_of_chart (h : SpacetimeChartBumpStatement.{u}) :
    SpacetimeBoundedBumpStatement.{u} := by
  intro I 𝓜 _ 𝓢 V hV x hx
  obtain ⟨φ, hφ, b, hb0, hb1, hb1x, hbK, hbV, M, hM0, hM⟩ := h 𝓢 hV x hx
  refine ⟨b, hb0, hb1, hb1x, hbK, fun z hz => (hbV hz).1, M, fun ψ hψ p => ?_⟩
  by_cases hp : ψ p ∈ closure (support b)
  · obtain ⟨q, hq⟩ := (hbV hp).2
    exact (hM q).transfer 𝓢 (𝓢.compatible ψ hψ φ hφ) hq.symm hM0
  · have hb0' : (fun _ => (0 : ℝ)) =ᶠ[𝓝 (ψ p)] b := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with y hy
      exact (notMem_support.1 fun h => hy (subset_closure h)).symm
    exact ((hasGradientTimeBoundsAt_const 𝓢 ψ p 0).congr hb0').mono hM0 hM0

/-! ## The gluing -/

/-- **`SpacetimeLipschitzSmoothingStatement` over the local smoothing and bump children.**
Choose a local smoothing neighbourhood `O x` and a bump `b x` at every point, a countable
subfamily `b (e n)` whose sets `{b = 1}°` cover `𝓜`, and the partition of unity `wt n` built
from these bumps (`exists_partition_of_localBumps`); `wt n` has compact support and global
bounds `Mw n`. With `ε n = (δ / 4) 2⁻ⁿ / (Mw n + 1)` and `w n` an `ε n`-smoothing on
`O (e n)`, `v = ∑ wt n * w n` satisfies, near each point `z` where only `n ∈ T` matter,
`v = ∑_{n ∈ T} wt n * (w n - u z) + u z`, and the finite product rule gives
`|∇v| ≤ ∑ wt n (Lx + ε n) + ∑ ε n Mw n ≤ Lx + δ` and likewise in time. -/
theorem spacetimeLipschitzSmoothing_of_local
    (hloc : SpacetimeLocalLipschitzSmoothingStatement.{u})
    (hbump : SpacetimeBoundedBumpStatement.{u}) : SpacetimeLipschitzSmoothingStatement.{u} := by
  classical
  intro I 𝓜 _ _ 𝓢 u Lx Lt hLx hLt hu hsp htm δ hδ
  choose O hOo hxO hw using hloc 𝓢 u Lx Lt hLx hLt hu hsp htm
  choose b hb0 hb1 hb1x hbK hbO M hM using fun x => hbump 𝓢 (hOo x) x (hxO x)
  rcases isEmpty_or_nonempty 𝓜 with h𝓜 | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun z => isEmptyElim z, fun φ _ p => isEmptyElim (φ p)⟩
  obtain ⟨s, hsc, hsU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x => {z : 𝓜 | b x =ᶠ[𝓝 z] 1}) fun x => (hb1x x).eventuallyEq_nhds
  have hsne : s.Nonempty := by
    have hx : x₀ ∈ ⋃ y ∈ s, {z : 𝓜 | b y =ᶠ[𝓝 z] 1} := by rw [hsU]; exact mem_univ _
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 hx
    exact ⟨y, hy⟩
  obtain ⟨e, rfl⟩ := hsc.exists_eq_range hsne
  -- the partition of unity
  obtain ⟨wt, hwt0, hwtcl, hwtlf, hwtsum, hwtP⟩ :=
    exists_partition_of_localBumps (isLocallyBoundedSmooth_localFunctionClass 𝓢)
      (S := univ) (ι := ℕ) (fun n => closure (support (b (e n)))) fun z _ => by
        have hz : z ∈ ⋃ y ∈ range e, {z : 𝓜 | b y =ᶠ[𝓝 z] 1} := by rw [hsU]; exact mem_univ _
        obtain ⟨y, ⟨n, rfl⟩, hzy⟩ := mem_iUnion₂.1 hz
        exact ⟨n, b (e n), hb0 _, hb1 _,
          isLocallyBoundedSmooth_of_bounds 𝓢 (hb0 _) (hb1 _) (hM _), hzy, subset_rfl⟩
  have hsupp : ∀ n, support (wt n) ⊆ O (e n) := fun n z hz =>
    hbO (e n) (hwtcl n (subset_closure
      (show (⟨z, mem_univ z⟩ : (univ : Set 𝓜)) ∈ {x : (univ : Set 𝓜) | wt n x ≠ 0} from hz)))
  have hcl : ∀ n, closure (support (wt n)) ⊆ closure (support (b (e n))) := fun n =>
    closure_minimal (fun z hz => hwtcl n (subset_closure
      (show (⟨z, mem_univ z⟩ : (univ : Set 𝓜)) ∈ {x : (univ : Set 𝓜) | wt n x ≠ 0} from hz)))
      isClosed_closure
  choose Mw hMw0 hMw using fun n =>
    exists_global_bounds_of_isCompact 𝓢 (fun z => hwtP n z (mem_univ z)) (hbK (e n)) (hcl n)
  have hlf : LocallyFinite fun n => support (wt n) :=
    hwtlf.preimage_continuous (g := fun x : 𝓜 => (⟨x, mem_univ x⟩ : (univ : Set 𝓜)))
      (continuous_id.subtype_mk fun x => mem_univ x)
  -- the tolerances
  set ε : ℕ → ℝ := fun n => δ / 4 * (1 / 2) ^ n / (Mw n + 1) with hεdef
  have hq : ∀ n : ℕ, 0 < δ / 4 * (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hε : ∀ n, 0 < ε n := fun n => div_pos (hq n) (by linarith [hMw0 n])
  have hεδ : ∀ n, ε n ≤ δ / 2 := fun n => by
    have h1 : ε n ≤ δ / 4 * (1 / 2) ^ n := div_le_self (hq n).le (by linarith [hMw0 n])
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hεM : ∀ n, ε n * Mw n ≤ δ / 4 * (1 / 2) ^ n := fun n => by
    have hM1 : 0 < Mw n + 1 := by linarith [hMw0 n]
    calc ε n * Mw n = δ / 4 * (1 / 2) ^ n * (Mw n / (Mw n + 1)) := by
          simp only [hεdef]
          ring
      _ ≤ δ / 4 * (1 / 2) ^ n * 1 := by
          gcongr
          exact (div_le_one hM1).2 (by linarith)
      _ = _ := mul_one _
  -- the local smoothings
  choose ws hws1 hws2 using hw
  set w : ℕ → 𝓜 → ℝ := fun n => ws (e n) (ε n) (hε n) with hwdef
  have hwu : ∀ n, ∀ z ∈ O (e n), |w n z - u z| ≤ ε n := fun n => hws1 _ _ _
  have hwb : ∀ n, IsSmoothWithBoundsOn 𝓢 (w n) (O (e n)) (Lx + ε n) (Lt + ε n) :=
    fun n => hws2 _ _ _
  -- the local form of the partition near a point
  have hloc' : ∀ z : 𝓜, ∃ N ∈ 𝓝 z, ∃ T : Finset ℕ, ∀ y ∈ N, ∀ n, wt n y ≠ 0 → n ∈ T := by
    intro z
    obtain ⟨N, hN, hfin⟩ := hlf z
    exact ⟨N, hN, hfin.toFinset, fun y hy n hn => hfin.mem_toFinset.2 ⟨y, hn, hy⟩⟩
  have hsumT : ∀ (T : Finset ℕ) (y : 𝓜), (∀ n, wt n y ≠ 0 → n ∈ T) →
      (∑ᶠ n, wt n y * w n y) = ∑ n ∈ T, wt n y * w n y ∧ ∑ n ∈ T, wt n y = 1 := by
    intro T y hT
    refine ⟨finsum_eq_sum_of_support_subset (fun n => wt n y * w n y) fun n hn =>
      Finset.mem_coe.2 (hT n (left_ne_zero_of_mul hn)), ?_⟩
    rw [← finsum_eq_sum_of_support_subset (fun n => wt n y) fun n hn =>
      Finset.mem_coe.2 (hT n hn)]
    exact hwtsum y (mem_univ y)
  refine ⟨fun z => ∑ᶠ n, wt n z * w n z, fun z => ?_, ?_⟩
  · -- uniform closeness
    obtain ⟨N, hN, T, hT⟩ := hloc' z
    obtain ⟨hv, h1⟩ := hsumT T z (hT z (mem_of_mem_nhds hN))
    change |(∑ᶠ n, wt n z * w n z) - u z| ≤ δ
    have e1 : ∑ n ∈ T, wt n z * (w n z - u z) =
        ∑ n ∈ T, wt n z * w n z - (∑ n ∈ T, wt n z) * u z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => mul_sub _ _ _
    rw [h1, one_mul] at e1
    rw [hv, ← e1]
    have hterm : ∀ n ∈ T, |wt n z * (w n z - u z)| ≤ wt n z * (δ / 2) := by
      intro n _
      rw [abs_mul, abs_of_nonneg (hwt0 n z)]
      by_cases hn : wt n z = 0
      · simp [hn]
      · exact mul_le_mul_of_nonneg_left ((hwu n z (hsupp n hn)).trans (hεδ n)) (hwt0 n z)
    calc |∑ n ∈ T, wt n z * (w n z - u z)| ≤ ∑ n ∈ T, |wt n z * (w n z - u z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ T, wt n z * (δ / 2) := Finset.sum_le_sum hterm
      _ = δ / 2 := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ δ := by linarith
  · -- smoothness with bounds
    intro φ hφ p
    obtain ⟨N, hN, T, hT⟩ := hloc' (φ p)
    set z := φ p with hzdef
    set T' := T.filter fun n => z ∈ closure (support (wt n)) with hT'def
    have hev : ∀ᶠ y in 𝓝 z, ∀ n ∈ T, n ∉ T' → wt n y = 0 := by
      refine (Filter.eventually_all_finset T).2 fun n hn => ?_
      by_cases hn' : n ∈ T'
      · exact Eventually.of_forall fun y h => absurd hn' h
      · have hzn : z ∉ closure (support (wt n)) := fun h =>
          hn' (Finset.mem_filter.2 ⟨hn, h⟩)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzn] with y hy _
        exact notMem_support.1 fun h => hy (subset_closure h)
    have hloc'' : ∀ᶠ y in 𝓝 z, (∑ᶠ n, wt n y * w n y) = ∑ n ∈ T', wt n y * w n y ∧
        ∑ n ∈ T', wt n y = 1 := by
      filter_upwards [hN, hev] with y hyN hy
      obtain ⟨hv, h1⟩ := hsumT T y (hT y hyN)
      have hsub : ∀ g : ℕ → ℝ, ∑ n ∈ T', wt n y * g n = ∑ n ∈ T, wt n y * g n := fun g =>
        Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' => by
          rw [hy n hn hn', zero_mul]
      refine ⟨hv.trans (hsub fun n => w n y).symm, ?_⟩
      rw [← h1]
      simpa using hsub fun _ => 1
    have hvloc : (fun y => ∑ n ∈ T', wt n y * (w n y + -u z) + u z) =ᶠ[𝓝 z]
        fun y => ∑ᶠ n, wt n y * w n y := by
      filter_upwards [hloc''] with y hy
      rw [hy.1]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy.2]
      ring
    have h1z : ∑ n ∈ T', wt n z = 1 := hloc''.self_of_nhds.2
    have hzO : ∀ n ∈ T', z ∈ O (e n) := fun n hn =>
      hbO (e n) (hcl n (Finset.mem_filter.1 hn).2)
    have hpieces := hasGradientTimeBoundsAt_sum_mul 𝓢 T' (A := wt)
      (C := fun n y => w n y + -u z) (Ax := Mw) (At := Mw)
      (Cx := fun n => Lx + ε n) (Ct := fun n => Lt + ε n)
      (fun n _ => hMw n φ hφ p)
      (fun n hn => (hwb n φ hφ p (hzO n hn)).add_const 𝓢 (by linarith [hε n]) _)
      (fun n _ => hMw0 n) (fun n _ => by linarith [hε n])
    have hgeo : ∑ n ∈ T', (1 / 2 : ℝ) ^ n ≤ 2 :=
      (summable_geometric_two.sum_le_tsum T' fun n _ => by positivity).trans_eq
        tsum_geometric_two
    have hkey : ∀ L : ℝ, ∑ n ∈ T', (|wt n z| * (L + ε n) + |w n z + -u z| * Mw n) ≤ L + δ := by
      intro L
      calc ∑ n ∈ T', (|wt n z| * (L + ε n) + |w n z + -u z| * Mw n)
          ≤ ∑ n ∈ T', (wt n z * (L + δ / 2) + δ / 4 * (1 / 2) ^ n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [abs_of_nonneg (hwt0 n z)]
            have a1 : wt n z * (L + ε n) ≤ wt n z * (L + δ / 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hεδ n]) (hwt0 n z)
            have a2 : |w n z + -u z| * Mw n ≤ ε n * Mw n := by
              refine mul_le_mul_of_nonneg_right ?_ (hMw0 n)
              rw [← sub_eq_add_neg]
              exact hwu n z (hzO n hn)
            linarith [hεM n]
        _ = (∑ n ∈ T', wt n z) * (L + δ / 2) + δ / 4 * ∑ n ∈ T', (1 / 2 : ℝ) ^ n := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ ≤ L + δ := by
            rw [h1z]
            nlinarith [hgeo]
    have hC0 : 0 ≤ ∑ n ∈ T', (|wt n z| * (Lx + ε n) + |w n z + -u z| * Mw n) :=
      Finset.sum_nonneg fun n _ => add_nonneg
        (mul_nonneg (abs_nonneg _) (by linarith [hε n])) (mul_nonneg (abs_nonneg _) (hMw0 n))
    exact ((hpieces.add_const 𝓢 hC0 (u z)).congr hvloc).mono (hkey Lx) (hkey Lt)

/-- **`SpacetimeLipschitzSmoothingStatement`, over the two one-chart children**
`SpacetimeChartLipschitzSmoothingStatement` (local mollification in one chart) and
`SpacetimeChartBumpStatement` (a bump in one chart with bounded derivatives). -/
theorem spacetimeLipschitzSmoothing_of_children
    (hloc : SpacetimeChartLipschitzSmoothingStatement.{u})
    (hbump : SpacetimeChartBumpStatement.{u}) : SpacetimeLipschitzSmoothingStatement.{u} :=
  spacetimeLipschitzSmoothing_of_local (spacetimeLocalLipschitzSmoothing_of_chart hloc)
    (spacetimeBoundedBump_of_chart hbump)

end RicciFlow.Bamler.Structure
