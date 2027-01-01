/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowStatic
import RicciFlow.Bamler.MetricFlow.GaussianCalculus
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus
import RicciFlow.Analysis.Heat.SmoothKernelPhiGradient
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.Distance.Differential
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Topology.FiberBundle.Separation

/-!
# The static `Φ`-gradient estimate for `Ric ≥ 0`, from two regularity contracts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
Property (6), for a static metric `g` with `Ric_g ≥ 0` on a compact connected boundaryless
manifold; the cited estimate is [7, Theorem 4.1].

This file proves `PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J` from:
- `Ric_g ≥ 0`;
- `StaticPhiCoordinateRegularity g`: for SMOOTH initial data `f`, the heat evolution
  `U = ∫ Φ(f) dν` written in `Φ`-coordinates `W = √(r + c) Φ⁻¹(U)` is smooth in space at
  positive times, satisfies the transformed equation `∂_r W = ΔW - (W/(2(r+c)))(|∇W|² - 1)`,
  has `∂_r |∇W|² = 2⟨∇W, ∇∂_r W⟩`, and `|∇W|²` is continuous up to `r = 0`;
- `StaticPhiQuantileRegularity g`: for continuous data, `Φ⁻¹(U)` is `C¹` at positive times.

Both contracts are regularity statements about the heat semigroup that hold for every metric;
neither contains a gradient bound, and the curvature hypothesis enters only through the
Bochner inequality in `normGradSqFun_le_one_of_phiEvolution`.

What is proved here: the smoothing of Lipschitz data (from DifferentialGeometry's
`exists_contMDiff_approximation_of_lipschitz_hasCompactSupport`), the initial gradient bound in
`Φ`-coordinates, the maximum-principle core, the conversion of the gradient bound into a
Lipschitz bound for the length metric, the passage to the limit in the approximation, and the
conversion back into a pointwise gradient bound (DifferentialGeometry's
`abs_mvfderiv_le_of_eventually_riemannian_distance_bound`).

`staticMetricFlowOfRicciNonneg` is the resulting metric flow; it depends on the two contracts.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Riemannian
  (abs_mvfderiv_le_of_eventually_riemannian_distance_bound abs_inner_le_sqrt_mul_sqrt)
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The static heat evolution of `Φ ∘ f` from time `s`, after elapsed time `r`. -/
def staticPhiEvolution (g : SmoothRiemannianMetric I M) (s : ℝ) (f : M → ℝ) (r : ℝ)
    (x : M) : ℝ :=
  ∫ y, gaussianProfile (f y) ∂staticHeatKernel g s (s + r) x

/-- The heat evolution in `Φ`-coordinates: `W(r, x) = √(r + c) Φ⁻¹(U(r, x))`. -/
def staticPhiCoordinate (g : SmoothRiemannianMetric I M) (s : ℝ) (f : M → ℝ) (c r : ℝ)
    (x : M) : ℝ :=
  Real.sqrt (r + c) * gaussianQuantileReal (staticPhiEvolution g s f r x)

/-- **Regularity contract (unproved).** For smooth initial data `f`, every `c > 0` and every
horizon `T' > 0`, the `Φ`-coordinate evolution `W = staticPhiCoordinate g s f c` is smooth in
space at times in `(0, T')`; with `Ẇ = ΔW - (2(r + c))⁻¹ W (|∇W|² - 1)` (the heat equation
for `U = Φ(W/√(r + c))`), `|∇W|²` has time derivative `2 ⟨∇W, ∇Ẇ⟩`; and `|∇W|²` is continuous
on `[0, T'] × M`. This is a regularity property of the heat semigroup of any metric. -/
def StaticPhiCoordinateRegularity (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (s : ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ∀ c : ℝ, 0 < c → ∀ T' : ℝ, 0 < T' →
    ∃ (Wdot : ℝ → M → ℝ)
      (hW : ∀ r ∈ Ioo 0 T', ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiCoordinate g s f c r)),
      (∀ r (hr : r ∈ Ioo 0 T'), ∀ x, Wdot r x =
        ΔG (I := I) g ⟨staticPhiCoordinate g s f c r, hW r hr⟩ x -
          (2 * (r + c))⁻¹ * (staticPhiCoordinate g s f c r x *
            (normGradSqFun (I := I) g (staticPhiCoordinate g s f c r) x - 1))) ∧
      (∀ r ∈ Ioo 0 T', ∀ x,
        HasDerivAt (fun r' => normGradSqFun (I := I) g (staticPhiCoordinate g s f c r') x)
          (2 * mvfderiv I (Wdot r) x
            (gradFun (I := I) g (staticPhiCoordinate g s f c r) x)) r) ∧
      ContinuousOn
        (fun p : ℝ × M => normGradSqFun (I := I) g (staticPhiCoordinate g s f c p.1) p.2)
        (Icc 0 T' ×ˢ univ)

/-- **Regularity contract (unproved).** For continuous data `f` and `s < t`, the function
`Φ⁻¹(U(t, ·))` is `C¹`. This is positive-time smoothing of the heat semigroup composed with the
smooth inverse profile on `(0, 1)`. -/
def StaticPhiQuantileRegularity (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ s t : ℝ, s < t → ∀ f : M → ℝ, Continuous f →
    ContMDiff I 𝓘(ℝ, ℝ) 1 fun x => gaussianQuantileReal (staticPhiEvolution g s f (t - s) x)

/-- At elapsed time `0` the evolution is the initial value. -/
theorem staticPhiEvolution_zero (g : SmoothRiemannianMetric I M) (s : ℝ) (f : M → ℝ)
    (x : M) : staticPhiEvolution g s f 0 x = gaussianProfile (f x) := by
  have := borelSpace_borelOf M
  rw [staticPhiEvolution, add_zero, staticHeatKernel_self, Kernel.id_apply, integral_dirac]

variable [ConnectedSpace M]

/-- The evolution of a continuous datum takes values in `(0, 1)`. -/
theorem staticPhiEvolution_mem_Ioo (g : SmoothRiemannianMetric I M) (s : ℝ) {f : M → ℝ}
    (hf : Continuous f) (r : ℝ) (x : M) : staticPhiEvolution g s f r x ∈ Ioo (0 : ℝ) 1 := by
  have := borelSpace_borelOf M
  exact integral_gaussianProfile_mem_Ioo _ hf.measurable

/-- Evolutions of uniformly close data are uniformly close. -/
theorem abs_staticPhiEvolution_sub_le (g : SmoothRiemannianMetric I M) (s : ℝ) {f h : M → ℝ}
    (hf : Continuous f) (hh : Continuous h) {ε : ℝ} (hε : ∀ y, |h y - f y| ≤ ε) (r : ℝ)
    (x : M) :
    |staticPhiEvolution g s h r x - staticPhiEvolution g s f r x| ≤ gaussianSlope * ε := by
  have := borelSpace_borelOf M
  set μ := staticHeatKernel g s (s + r) x
  have hb (k : M → ℝ) (hk : Continuous k) : Integrable (fun y => gaussianProfile (k y)) μ :=
    Integrable.of_bound (continuous_gaussianProfile.comp hk).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [(gaussianProfile_mem_Ioo (k y)).1, (gaussianProfile_mem_Ioo (k y)).2])
  rw [staticPhiEvolution, staticPhiEvolution, ← integral_sub (hb h hh) (hb f hf)]
  calc |∫ y, (gaussianProfile (h y) - gaussianProfile (f y)) ∂μ|
      ≤ ∫ y, |gaussianProfile (h y) - gaussianProfile (f y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (gaussianSlope : ℝ) * ε ∂μ := by
        refine integral_mono ((hb h hh).sub (hb f hf)).abs (integrable_const _) fun y => ?_
        have := lipschitzWith_gaussianProfile.dist_le_mul (h y) (f y)
        rw [Real.dist_eq, Real.dist_eq] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hε y) gaussianSlope.coe_nonneg)
    _ = gaussianSlope * ε := by simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
/-- The squared gradient norm scales quadratically. -/
theorem normGradSqFun_const_mul (g : SmoothRiemannianMetric I M) (a : ℝ) {h : M → ℝ} {x : M}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    normGradSqFun (I := I) g (fun y => a * h y) x = a ^ 2 * normGradSqFun (I := I) g h x := by
  have hs : gradFun (I := I) g (a • h) x = a • gradFun (I := I) g h x :=
    gradFun_const_smul g a hh
  change g.inner x (gradFun (I := I) g (a • h) x) (gradFun (I := I) g (a • h) x) =
    a ^ 2 * g.inner x (gradFun (I := I) g h x) (gradFun (I := I) g h x)
  rw [hs]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
/-- A pointwise differential bound `|dh(v)| ≤ A |v|` bounds `|∇h|²` by `A²`. -/
theorem normGradSqFun_le_sq_of_bound (g : SmoothRiemannianMetric I M) {h : M → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (x : M)
    (hb : ∀ v : TangentSpace I x, |mvfderiv I h x v| ≤ A * Real.sqrt (g.inner x v v)) :
    normGradSqFun (I := I) g h x ≤ A ^ 2 := by
  set N := normGradSqFun (I := I) g h x with hN
  have hN0 : 0 ≤ N := normGradSqFun_nonneg g h x
  have hval : mvfderiv I h x (gradFun (I := I) g h x) = N := by
    rw [mvfderiv_gradFun]
    rfl
  have h1 := hb (gradFun (I := I) g h x)
  rw [hval, abs_of_nonneg hN0] at h1
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  change N ≤ A * Real.sqrt N at h1
  have : Real.sqrt N ≤ A := by nlinarith
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
/-- A bound `|∇w|² ≤ B²` gives the pointwise differential bound with constant `B`. -/
theorem gradientBound_of_normGradSqFun_le (g : SmoothRiemannianMetric I M) {w : M → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x, normGradSqFun (I := I) g w x ≤ B ^ 2) :
    GradientBound g w B := by
  intro x v
  have hcs := abs_inner_le_sqrt_mul_sqrt g x (gradFun (I := I) g w x) v
  have hval : mvfderiv I w x v = g.inner x (gradFun (I := I) g w x) v := by
    rw [mvfderiv_apply_eq_mfderiv, inner_gradFun]
  rw [hval]
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc Real.sqrt (g.inner x (gradFun (I := I) g w x) (gradFun (I := I) g w x))
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (hw x)
    _ = B := Real.sqrt_sq hB

/-- **The estimate for smooth data.** If `Ric ≥ 0` and the regularity contract holds, then for
smooth data with `|dh(v)| ≤ A |v|` the function `Φ⁻¹(U(D, ·))` is `(D + A⁻²)^{-1/2}`-Lipschitz
for the length distance. -/
theorem abs_quantile_sub_le_of_smooth (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (hR : StaticPhiCoordinateRegularity g) (s : ℝ) {D : ℝ} (hD : 0 < D) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {A : ℝ} (hA : 0 < A)
    (hb : ∀ x (v : TangentSpace I x), |mvfderiv I h x v| ≤ A * Real.sqrt (g.inner x v v))
    (x y : M) :
    |gaussianQuantileReal (staticPhiEvolution g s h D x) -
        gaussianQuantileReal (staticPhiEvolution g s h D y)| ≤
      (Real.sqrt (D + (A ^ 2)⁻¹))⁻¹ * (riemannianEDistOf (I := I) g x y).toReal := by
  set c : ℝ := (A ^ 2)⁻¹ with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨Wdot, hW, hweq, hΨt, hΨc⟩ := hR s h hh c hc (D + 1) (by linarith)
  set W := staticPhiCoordinate g s h c with hWdef
  -- the initial gradient bound in `Φ`-coordinates
  have hW0 : W 0 = fun z => Real.sqrt c * h z := by
    funext z
    simp only [hWdef, staticPhiCoordinate, staticPhiEvolution_zero, zero_add,
      gaussianQuantileReal_gaussianProfile]
  have hΨ0 : ∀ z, normGradSqFun (I := I) g (W 0) z ≤ 1 := by
    intro z
    rw [hW0, normGradSqFun_const_mul g _ ((hh z).mdifferentiableAt (by simp)),
      Real.sq_sqrt hc.le]
    have := normGradSqFun_le_sq_of_bound g hA.le z (hb z)
    calc c * normGradSqFun (I := I) g h z ≤ c * A ^ 2 := mul_le_mul_of_nonneg_left this hc.le
      _ = 1 := by rw [hc_def]; field_simp
  have hcore := normGradSqFun_le_one_of_phiEvolution g hg hc hW hweq hΨt hΨc hΨ0
  have hDmem : D ∈ Ioo 0 (D + 1) := ⟨hD, by linarith⟩
  have hgrad : GradientBound g (W D) ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]
    exact gradientBound_of_normGradSqFun_le g zero_le_one fun z => by
      rw [one_pow]; exact hcore D ⟨hD.le, by linarith⟩ z
  have hLip := abs_sub_le_mul_riemannianEDistOf g ((hW D hDmem).of_le (by simp)) hgrad x y
  rw [NNReal.coe_one, one_mul] at hLip
  have hpos : 0 < Real.sqrt (D + c) := Real.sqrt_pos.mpr (by linarith)
  simp only [hWdef, staticPhiCoordinate, ← mul_sub, abs_mul, abs_of_pos hpos] at hLip
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact hLip

/-- **The static `Φ`-gradient estimate.** On a compact connected boundaryless manifold with
`Ric_g ≥ 0`, the two regularity contracts give the `Φ`-gradient estimate for the static
conjugate heat-kernel measures, at all times. -/
theorem phiGradientEstimate_staticHeatKernel (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (hR : StaticPhiCoordinateRegularity g)
    (hQ : StaticPhiQuantileRegularity g) (J : Set ℝ) :
    PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J := by
  intro s _ t _ hst T hT f hf
  have := borelSpace_borelOf M
  set D := t - s with hDdef
  have hD : 0 < D := sub_pos.mpr hst
  set L : ℝ := (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    exact_mod_cast inv_pos.mpr (NNReal.sqrt_pos.mpr hT)
  have hLT : (L ^ 2)⁻¹ = (T : ℝ) := by
    rw [hLdef, NNReal.coe_inv, Real.coe_sqrt, inv_pow, Real.sq_sqrt T.coe_nonneg, inv_inv]
  -- continuity of the Lipschitz datum
  have hfL : LipschitzWith (NNReal.sqrt T)⁻¹ (f ∘ (RiemannianSlice.ofManifold g).symm) :=
    fun x y => hf x y
  have hfc : Continuous f := hfL.continuous
  set U : M → ℝ := staticPhiEvolution g s f D with hUdef
  have hUmem (x : M) : U x ∈ Ioo (0 : ℝ) 1 := staticPhiEvolution_mem_Ioo g s hfc D x
  -- smooth approximations
  have happrox (k : ℕ) :=
    DifferentialGeometry.Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport g hf
    (HasCompactSupport.of_compactSpace f) isOpen_univ (subset_univ _)
    (Nat.one_div_pos_of_nat (n := k))
  choose h hhs _hcs _hsub hclose hhb using happrox
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hεpos (k : ℕ) : 0 < ε k := Nat.one_div_pos_of_nat
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set A : ℕ → ℝ := fun k => L + ε k with hA
  have hApos (k : ℕ) : 0 < A k := add_pos hL (hεpos k)
  -- the approximate Lipschitz bounds
  have hk (k : ℕ) (x y : M) :
      |gaussianQuantileReal (staticPhiEvolution g s (h k) D x) -
          gaussianQuantileReal (staticPhiEvolution g s (h k) D y)| ≤
        (Real.sqrt (D + (A k ^ 2)⁻¹))⁻¹ * (riemannianEDistOf (I := I) g x y).toReal :=
    abs_quantile_sub_le_of_smooth g hg hR s hD (hhs k) (hApos k)
      (fun x v => by
        have := hhb k x v
        exact this) x y
  -- passage to the limit
  have hUk (x : M) : Tendsto (fun k => staticPhiEvolution g s (h k) D x) atTop (𝓝 (U x)) := by
    have hbound (k : ℕ) : |staticPhiEvolution g s (h k) D x - U x| ≤ gaussianSlope * ε k :=
      abs_staticPhiEvolution_sub_le g s hfc (hhs k).continuous (fun y => (hclose k y).le) D x
    have hlim : Tendsto (fun k => (gaussianSlope : ℝ) * ε k) atTop (𝓝 0) := by
      simpa using hεlim.const_mul (gaussianSlope : ℝ)
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (hbound k)) hlim)
  have hqk (x : M) : Tendsto (fun k => gaussianQuantileReal (staticPhiEvolution g s (h k) D x))
      atTop (𝓝 (gaussianQuantileReal (U x))) :=
    ((continuousOn_gaussianQuantileReal (U x) (hUmem x)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hUk x, Eventually.of_forall fun k =>
        staticPhiEvolution_mem_Ioo g s (hhs k).continuous D x⟩))
  have hconst : Tendsto (fun k => (Real.sqrt (D + (A k ^ 2)⁻¹))⁻¹) atTop
      (𝓝 (Real.sqrt (D + T))⁻¹) := by
    have hA_lim : Tendsto A atTop (𝓝 L) := by simpa using hεlim.const_add L
    have h1 : Tendsto (fun k => D + (A k ^ 2)⁻¹) atTop (𝓝 (D + (L ^ 2)⁻¹)) :=
      ((hA_lim.pow 2).inv₀ (pow_ne_zero 2 hL.ne')).const_add D
    rw [hLT] at h1
    exact (Real.continuous_sqrt.tendsto _ |>.comp h1).inv₀
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hLip (x y : M) : |gaussianQuantileReal (U x) - gaussianQuantileReal (U y)| ≤
      (Real.sqrt (D + T))⁻¹ * (riemannianEDistOf (I := I) g x y).toReal :=
    le_of_tendsto_of_tendsto' (((hqk x).sub (hqk y)).abs)
      (hconst.mul_const _) fun k => hk k x y
  -- the conclusion
  refine ⟨fun x => gaussianQuantileReal (U x), hQ s t hst f hfc, ?_, fun x => ?_⟩
  · intro x v
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => gaussianQuantileReal (U z)) x :=
      (hQ s t hst f hfc x).mdifferentiableAt one_ne_zero
    have := abs_mvfderiv_le_of_eventually_riemannian_distance_bound g
      (fun z => gaussianQuantileReal (U z)) x _ hmd (Eventually.of_forall fun z => hLip z x) v
    have hcoe : (((NNReal.sqrt (Real.toNNReal (t - s) + T))⁻¹ : ℝ≥0) : ℝ) =
        (Real.sqrt (D + T))⁻¹ := by
      rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_add, Real.coe_toNNReal _ hD.le]
    rw [hcoe]
    exact this
  · have hst' : s + D = t := by rw [hDdef]; ring
    change ∫ y, gaussianProfile (f y) ∂staticHeatKernel g s t x =
      gaussianProfile (gaussianQuantileReal (U x))
    rw [gaussianProfile_gaussianQuantileReal (hUmem x), hUdef, staticPhiEvolution, hst']

/-- **The static metric flow for `Ric ≥ 0`, up to the regularity contracts.** -/
def staticMetricFlowOfRicciNonneg (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (hR : StaticPhiCoordinateRegularity g) (hQ : StaticPhiQuantileRegularity g) (J : Set ℝ) :
    MetricFlow.{u} J :=
  staticMetricFlow g J (phiGradientEstimate_staticHeatKernel g hg hR hQ J)

/-- **Static super Ricci flows.** If the constant family `g` is a super Ricci flow on a time
set `J` with unique derivatives at some time (for instance a nontrivial interval), then, given
the two regularity contracts, its conjugate heat-kernel measures form a metric flow over `J`. -/
def staticMetricFlowOfSuperRicciFlow (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsrf : IsSuperRicciFlowOn (fun _ => g) J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t₀) (hR : StaticPhiCoordinateRegularity g)
    (hQ : StaticPhiQuantileRegularity g) : MetricFlow.{u} J :=
  staticMetricFlowOfRicciNonneg g ((isSuperRicciFlowOn_const_iff ht₀ hJ).mp hsrf) hR hQ J

/-- The kernels of `staticMetricFlowOfRicciNonneg` are the static conjugate heat-kernel
measures. -/
theorem staticMetricFlowOfRicciNonneg_kernel (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (hR : StaticPhiCoordinateRegularity g)
    (hQ : StaticPhiQuantileRegularity g) (J : Set ℝ) (s t : J) (hst : s ≤ t) :
    (staticMetricFlowOfRicciNonneg g hg hR hQ J).kernel s t hst = staticHeatKernel g s t :=
  rfl

end Bamler.SmoothFlow

end
