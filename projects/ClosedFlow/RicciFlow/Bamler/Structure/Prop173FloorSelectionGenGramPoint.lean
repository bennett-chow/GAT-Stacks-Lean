/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramFloor
import RicciFlow.Bamler.Structure.SliceChartGramPoint
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-! # The pointwise Gram bound on the fiber ball, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_almost_eucl_slice_loc` (b),
lines 6493–6506, with `ε = η`, `r = h`, `(x₀, t₀) = (x, t)`.

This file proves the frozen `SplitFiberGramPointStatementGen E n`
(`Prop173FloorSelectionGenGramFloor`) from two named children
(`splitFiberGramPointGen_of_children`), the general-dimension analogues of the
dimension-four `SliceChartGramPointOscillationStatement` and
`SliceChartGramPointKernelMassStatement` (`SliceChartGramPointChildren`), with the pole ball
`B_t(q, s/5)` replaced by the ambient ball `B_t(x, .9h)`:

* `SplitFiberGramPointOscillationGen`: on `B_t(x, .9h)` the Gram pairing of `y' = B(y - y(x))`
  is Lipschitz at scale `h` in space and `h²` in time;
* `SplitFiberGramPointKernelMassGen`: the conjugate kernel of `(x, t)` gives each ball
  `B_t(z, ρh)`, `z ∈ B_t(x, .9h)`, mass `≥ c(Y, ρ, θ)` at times `[t - θh², t - θh²/2]`.

Proved here:

* **Fiber ball in ambient ball.** A `C¹` fiber curve bounds the ambient distance, so
  `B^Σ(x, r) ⊆ B_t(x, r)` (`splitFiberIntrinsicBallGen_subset`).
* **Assembly.** If `|G_ij(z, t) - δ_ij| > β`, the oscillation child keeps the Gram error above
  `β/2` on `B_t(z, ρh) × [t - θh², t - θh²/2]`, a window in the splitting band; the
  kernel-mass child and `splittingGramError_lower_of_window` bound the integrated Gram error
  below by `β c θ / 4 > η`, contradicting the strong splitting bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Child: Gram oscillation on `B_t(x, .9h)`.** Bamler III, `Lem_almost_eucl_slice_loc` (b),
lines 6493–6506 (the compactness step). For an entropy floor `Y` there are `C, h₁, η₁ > 0` such
that for `η ≤ η₁`, under the source hypotheses, writing `G_ij(z, s)` for the time-`s` gradient
pairing of `y' = B(y - y(x))`, for `z ∈ B_t(x, .9h)`, `ρ ≤ 1/40`, `d_t(z, z') < ρh` and
`t' ∈ [t - h₁h², t]`: `|G_ij(z', t') - G_ij(z, t)| ≤ C (ρ + (t - t')/h²)`.

Why true: `y'` solves the heat equation on `[t - η⁻¹h², t + h²]` (a constant matrix applied to
`y - y(x)`, and `y` solves it on `[-δ⁻¹, -δ]`, which contains that interval by the window
hypotheses). `Lem_splitting_map_HE_control_beyond` bounds `|y'| ≤ C(Y) h` on `P(x, t; h)` for
small `η`, since `y'` is a strong `(k, η, h)`-splitting map, `N_{x,t}(η⁻¹h²) ≥ -Y`, and
`|Rm| ≤ h⁻²` on `P(x, t; h)`. Points of `B_t(z, ρh)` lie in `B_t(x, .925h)`, so interior
parabolic estimates on cylinders of radius `h/40` (inside `P(x, t; h)` for `t - t' ≤ h₁h²`
small, by bounded distance distortion) give `|∇y'| ≤ C`, `|∇²y'| ≤ C/h`, `|∂_t ∇y'| ≤ C/h²`
there, which integrate to the bound. This is the dimension-four
`SliceChartGramPointOscillationStatement` in general dimension, on the larger ball; the
staticity and fiber hypotheses are not used.

Size: 600–1200 lines (the dimension-four chain `SliceChartGramPointOscillation`,
`SliceChartInteriorDerivative*`, `SliceChartGramTimeDerivative`, which still rests on the
open `StdParabolicInteriorModelAt 2` and `3`). -/
def SplitFiberGramPointOscillationGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y : ℝ,
  ∃ C h₁ η₁ : ℝ, 0 < C ∧ 0 < h₁ ∧ 0 < η₁ ∧ ∀ η ∈ Ioc (0 : ℝ) η₁,
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
    X.time = 0 → δ ∈ Ioc (0 : ℝ) (1 / 4) → X.kernelStart ≤ splittingStart 0 δ 1 →
    Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    splittingStart 0 δ 1 ≤ splittingStart t η h →
    t + h ^ 2 ≤ splittingEnd 0 δ 1 →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    ∀ B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ,
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η h x
      (splittingLinearAction B (poleShiftedCoordinates y t x)) →
    ∀ z : X.data.M,
    riemannianEDistOf (X.data.S.base.metric t) x z < ENNReal.ofReal (9 * h / 10) →
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 40), ∀ z' : X.data.M,
    riemannianEDistOf (X.data.S.base.metric t) z z' < ENNReal.ofReal (ρ * h) →
    ∀ t' ∈ Icc (t - h₁ * h ^ 2) t, ∀ i j : Fin (n - 2),
      |(X.data.S.base.metric t').inner z'
        (gradientFun (X.data.S.base.metric t')
          (splittingLinearAction B (poleShiftedCoordinates y t x) i t') z')
        (gradientFun (X.data.S.base.metric t')
          (splittingLinearAction B (poleShiftedCoordinates y t x) j t') z') -
       (X.data.S.base.metric t).inner z
        (gradientFun (X.data.S.base.metric t)
          (splittingLinearAction B (poleShiftedCoordinates y t x) i t) z)
        (gradientFun (X.data.S.base.metric t)
          (splittingLinearAction B (poleShiftedCoordinates y t x) j t) z)| ≤
        C * (ρ + (t - t') / h ^ 2)

/-- **Child: conjugate kernel mass of balls in `B_t(x, .9h)`.** Bamler III,
`Lem_almost_eucl_slice_loc` (b) (positivity of the limit kernel). For `Y`, `ρ ≤ 1/40` and
`θ ≤ 1/2` there are `c, η₂ > 0` such that for `η ≤ η₂`, if `h ≤ r_Rm(x, t)` and
`N_{x,t}(η⁻¹h²) ≥ -Y`, then for every `z ∈ B_t(x, .9h)` and `t' ∈ [t - θh², t - θh²/2]` the
conjugate heat kernel measure `ν_{x,t; t'}` of `B_t(z, ρh)` is at least `c`.

Why true: on `P(x, t; h)` we have `|Rm| ≤ h⁻²`, and `N_{x,t}(θh²) ≥ N_{x,t}(η⁻¹h²) ≥ -Y` by
monotonicity once `θ ≤ η⁻¹`; this gives volume noncollapsing `|B_{t'}(w, ρh/2)| ≥ c (ρh)ⁿ`
and the Gaussian lower bound `K(x, t; w, t') ≥ c(Y, θ) h⁻ⁿ` for `d_t(x, w) ≤ h`, `t - t' ∈
[θh²/2, θh²]`; the time-`t` and time-`t'` distances are comparable on `P(x, t; h)`. This is the
dimension-four `SliceChartGramPointKernelMassStatement` (proved there) in general dimension, on
the larger ball `B_t(x, .9h)` instead of `B_t(x, s/5)`.

Size: 400–900 lines (port of `SliceChartGramPointKernelMass*` and
`SliceChartKernelPointwiseLower` from `n = 4` to general `n`). -/
def SplitFiberGramPointKernelMassGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y ρ θ : ℝ, ρ ∈ Ioc (0 : ℝ) (1 / 40) →
  θ ∈ Ioc (0 : ℝ) (1 / 2) →
  ∃ c η₂ : ℝ, 0 < c ∧ 0 < η₂ ∧ ∀ η ∈ Ioc (0 : ℝ) η₂,
  ∀ (X : ClosedUnitRicciSource.{u} E),
    X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    X.kernelStart ≤ splittingStart t η h →
    h ≤ (curvatureRadius X.data.S x t).toReal →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η h) t x →
    ∀ z : X.data.M,
    riemannianEDistOf (X.data.S.base.metric t) x z < ENNReal.ofReal (9 * h / 10) →
    ∀ t' ∈ Icc (t - θ * h ^ 2) (t - θ * h ^ 2 / 2),
      ENNReal.ofReal c ≤ conjugateKernelMeasure X.data.S.base.metric X.kernel t x t'
        {w | riemannianEDistOf (X.data.S.base.metric t) z w < ENNReal.ofReal (ρ * h)}

/-! ## Fiber ball in ambient ball -/

/-- The intrinsic fiber ball lies in the ambient time-`t` ball of the same radius. -/
theorem splitFiberIntrinsicBallGen_subset {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) (x : X.data.M) (r : ℝ) :
    splitFiberIntrinsicBallGen X y t a x r ⊆
      {z | riemannianEDistOf (X.data.S.base.metric t) x z < ENNReal.ofReal r} := by
  intro z hz
  refine lt_of_le_of_lt ?_ hz.2
  unfold subsetPathEDist
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun _ => ?_
  subst h0 h1
  exact riemannianEDistOf_le_riemannianPathELength _ γ
    (Analysis.Calculus.PiecewiseContMDiffOn.of_contMDiffOn hγ.contMDiffOn) zero_le_one

/-! ## Assembly -/

/-- **`SplitFiberGramPointStatementGen` from the oscillation and kernel-mass children.** -/
theorem splitFiberGramPointGen_of_children {n : ℕ}
    (hOsc : SplitFiberGramPointOscillationGen.{u} E n)
    (hMass : SplitFiberGramPointKernelMassGen.{u} E n) :
    SplitFiberGramPointStatementGen.{u} E n := by
  intro hE hn Y β hβ
  obtain ⟨C, h₁, η₁, hC, hh₁, hη₁, hO⟩ := hOsc hE hn Y
  set ρ : ℝ := min (1 / 40) (β / (4 * C)) with hρdef
  set θ : ℝ := min (min (1 / 2) h₁) (β / (4 * C)) with hθdef
  have hβC : 0 < β / (4 * C) := by positivity
  have hρpos : 0 < ρ := lt_min (by norm_num) hβC
  have hθpos : 0 < θ := lt_min (lt_min (by norm_num) hh₁) hβC
  have hρ : ρ ∈ Ioc (0 : ℝ) (1 / 40) := ⟨hρpos, min_le_left _ _⟩
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hθpos, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨c, η₂, hc, hη₂, hM⟩ := hMass hE hn Y ρ θ hρ hθ
  refine ⟨min (min η₁ η₂) (min (θ / 2) (β * c * θ / 8)), by positivity, ?_⟩
  intro η hη X δ y hX hδ hks hreg hy _ t ht a _ x _ h hh hk1 hk2 hk3 hrm hY B hB _ z hz i j
  refine le_of_not_gt fun hne => ?_
  have hηpos : 0 < η := hη.1
  have hηη₁ : η ≤ η₁ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηη₂ : η ≤ η₂ := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηθ : η ≤ θ / 2 := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ β * c * θ / 8 := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh2 : 0 < h ^ 2 := by have := hh.1; positivity
  have hxz := splitFiberIntrinsicBallGen_subset X y t a x (9 * h / 10) hz
  -- The window `[t - θ h², t - θ h²/2]` lies in the splitting band.
  have hθinv : θ ≤ η⁻¹ := by
    have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hηpos).2 (by linarith [hθ.2])
    linarith [hθ.2]
  have hwin : Icc (t - θ * h ^ 2) (t - θ * h ^ 2 / 2) ⊆
      Icc (splittingStart t η h) (splittingEnd t η h) := by
    intro t' ht'
    have ha : θ * h ^ 2 ≤ η⁻¹ * h ^ 2 := mul_le_mul_of_nonneg_right hθinv hh2.le
    have hb : η * h ^ 2 ≤ θ / 2 * h ^ 2 := mul_le_mul_of_nonneg_right hηθ hh2.le
    unfold splittingStart splittingEnd
    constructor <;> nlinarith [ht'.1, ht'.2]
  -- The ball about `z` is open.
  have hSopen : IsOpen {w : X.data.M |
      riemannianEDistOf (X.data.S.base.metric t) z w < ENNReal.ofReal (ρ * h)} :=
    isOpen_lt
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (X.data.S.base.metric t) z) continuous_const
  have aux : ∀ p p' d : ℝ, β < |p - d| → |p' - p| ≤ β / 2 → β / 2 ≤ |p' - d| := by
    intro p p' d h1 h2
    have h3 := abs_sub_abs_le_abs_sub (p - d) (p' - d)
    rw [sub_sub_sub_cancel_right, abs_sub_comm p p'] at h3
    linarith
  have key := splittingGramError_lower_of_window X.data.S.base.metric X.kernel t η h x
    (splittingLinearAction B (poleShiftedCoordinates y t x)) i j
    (a := t - θ * h ^ 2) (b := t - θ * h ^ 2 / 2) (c := c) (e := β / 2) _ hSopen
    (by positivity) hc.le hwin
    (fun t' ht' => hM η ⟨hηpos, hηη₂⟩ X hX hreg t ht x h hh hk1 hrm hY z hxz t' ht')
    (fun t' ht' z' hz' => by
      have ht'' : t' ∈ Icc (t - h₁ * h ^ 2) t := by
        have hθ1 : θ ≤ h₁ := (min_le_left _ _).trans (min_le_right _ _)
        have := mul_le_mul_of_nonneg_right hθ1 hh2.le
        constructor <;> nlinarith [ht'.1, ht'.2]
      have ho := hO η ⟨hηpos, hηη₁⟩ X δ y hX hδ hks hreg hy t ht x h hh hk1 hk2 hk3 hrm hY
        B hB z hxz ρ hρ z' hz' t' ht'' i j
      have htt : (t - t') / h ^ 2 ≤ θ := by
        rw [div_le_iff₀ hh2]; linarith [ht'.1]
      have hCb : C * (ρ + (t - t') / h ^ 2) ≤ β / 2 := by
        calc C * (ρ + (t - t') / h ^ 2) ≤ C * (β / (4 * C) + β / (4 * C)) := by
              exact mul_le_mul_of_nonneg_left
                (add_le_add (min_le_right _ _) (htt.trans (min_le_right _ _))) hC.le
          _ = β / 2 := by field_simp; ring
      exact aux _ _ _ hne (ho.trans hCb))
  have hle := (ENNReal.ofReal_le_ofReal_iff hηpos.le).1 (key.trans (hB.gram i j))
  have heq : h⁻¹ ^ 2 * (β / 2 * c * (t - θ * h ^ 2 / 2 - (t - θ * h ^ 2))) =
      β * c * θ / 4 := by
    have : h ≠ 0 := hh.1.ne'
    field_simp
    ring
  have hpos : 0 < β * c * θ := by positivity
  rw [heq] at hle
  linarith

end RicciFlow.Bamler.Structure
