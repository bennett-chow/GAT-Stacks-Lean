/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeLipschitzSmoothingProof
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCarrierBounds
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.Analysis.Manifold.LocalGaugeConvolution

/-! # The two one-chart children of the spacetime Lipschitz smoothing

* `spacetimeChartBump : SpacetimeChartBumpStatement`: the bump `b(φ(y, s)) = f(y) c(s)` of
  `exists_chartBump`, with the gradient bound from the uniform comparison of `g'_s`,
  `s ∈ [lo, hi]`, with `g'_{t₀}` on the compact support of `f`
  (`metricFamily_uniform_comparison_on_compact_carrier`) and the continuity of `|∇f|_{g'_{t₀}}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Function
open RicciFlow.Geometry RicciFlow.Analysis
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u

namespace RicciFlow.Bamler.Structure

/-! ## The bump child -/

section Generic

open DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn in
/-- **A uniform gradient bound for a compactly supported smooth function** over a compact slab
of a locally smooth metric family: `|df_y(ξ)| ≤ C |ξ|_{g_s}` for all `y` and `s ∈ [lo, hi]`. -/
theorem exists_abs_mvfderiv_le_of_metricFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g lo hi)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc lo hi, ∀ (y : M) (ξ : TangentSpace I y),
      |mvfderiv I f y ξ| ≤ C * Real.sqrt ((g s).inner y ξ ξ) := by
  have hD := hg.metricFamilySmoothOn hlh
  obtain ⟨L, hL1, hcmp⟩ :=
    metricFamily_uniform_comparison_on_compact_carrier
      (D := RealTimeInterval.closed lo hi hlh) g hD isCompact_Icc (fun _ h => h) (g lo) hfc
  have hcont : Continuous fun y => Real.sqrt (gradNormSq (g lo) f y) :=
    (DifferentialGeometry.Geometry.Operator.normGradSqFun_continuous (g lo) hf).sqrt
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0 * L, mul_nonneg (le_max_right _ _) (by linarith), fun s hs y ξ => ?_⟩
  by_cases hy : y ∈ tsupport f
  · have h1 : _root_.Bamler.StdParabolic.funDerivNorm (g lo) 1 f y ≤ max B 0 := by
      rw [_root_.Bamler.StdParabolic.funDerivNorm_one (g lo) hf]
      have := hB y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    have h2 := abs_mvfderiv_le_of_funDerivNorm_le (g lo) hf h1 ξ
    have h3 : Real.sqrt ((g lo).inner y ξ ξ) ≤ L * Real.sqrt ((g s).inner y ξ ξ) := by
      have h4 := (hcmp s hs y hy ξ).1
      calc Real.sqrt ((g lo).inner y ξ ξ) ≤ Real.sqrt (L ^ 2 * (g s).inner y ξ ξ) :=
            Real.sqrt_le_sqrt h4
        _ = L * Real.sqrt ((g s).inner y ξ ξ) := by
            rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (by linarith)]
    calc |mvfderiv I f y ξ| ≤ max B 0 * Real.sqrt ((g lo).inner y ξ ξ) := h2
      _ ≤ max B 0 * (L * Real.sqrt ((g s).inner y ξ ξ)) :=
          mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
      _ = max B 0 * L * Real.sqrt ((g s).inner y ξ ξ) := by ring
  · have h0 : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hy
    rw [mvfderiv_congr_of_eventuallyEq h0, mvfderiv_const]
    simp only [zero_apply, abs_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (Real.sqrt_nonneg _)

end Generic

section Bump

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **Child (a bump in one chart with bounded derivatives), proved.** The bump
`b(φ(y, s)) = f(y) c(s)` of `exists_chartBump`, extended by zero. In `φ` its slice differential
is `c(s) df(y)`, bounded by `exists_abs_mvfderiv_le_of_metricFamily` on the time window
`[lo, hi]` that contains the support of `c` in `I'`; its time derivative is `f(y) c'(s)`. -/
theorem spacetimeChartBump : SpacetimeChartBumpStatement.{u} := by
  intro I 𝓜 _ 𝓢 V hV x hx
  have := 𝓢.t2Space
  obtain ⟨φ, hφ, ⟨y₀, t₀⟩, hp⟩ := 𝓢.exists_mem_range x
  have hp' : φ.toFun (y₀, t₀) = x := hp
  subst hp'
  have hU : φ.toFun ⁻¹' V ∈ 𝓝 (y₀, t₀) :=
    φ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨r', hr', hr'T⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨lo, hi, ρ, hρ, hab, hρab⟩ :=
    exists_Icc_nhds_of_ordConnected φ.ordConnected_times t₀.2 hr'
  obtain ⟨f, -, hfA⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 φ.dim) y₀).mem_iff.1 hA
  obtain ⟨c, hcIn, hcOut⟩ : ∃ c : ContDiffBump (t₀ : ℝ), c.rIn = ρ / 2 ∧ c.rOut = ρ :=
    ⟨⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩, rfl, rfl⟩
  obtain ⟨bf, hbf⟩ : ∃ bf : 𝓜 → ℝ,
      bf = extend φ.toFun (fun q : φ.Carrier × φ.times => f q.1 * c (q.2 : ℝ)) 0 := ⟨_, rfl⟩
  have hbφ : ∀ q, bf (φ.toFun q) = f q.1 * c q.2 := fun q => by
    rw [hbf]
    exact φ.isOpenEmbedding.injective.extend_apply _ _ q
  have hbout : ∀ z ∉ range φ.toFun, bf z = 0 := fun z hz => by
    rw [hbf]
    exact extend_apply' _ _ _ hz
  obtain ⟨K, hKdef⟩ : ∃ K : Set (φ.Carrier × φ.times),
      K = tsupport f ×ˢ (Subtype.val ⁻¹' Icc lo hi) := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    refine IsCompact.prod f.hasCompactSupport ?_
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun s hs => (hab hs).1]
    exact isCompact_Icc
  have hKc : IsClosed (φ.toFun '' K) := (hK.image φ.isOpenEmbedding.continuous).isClosed
  have hcne : ∀ s : φ.times, c (s : ℝ) ≠ 0 → (s : ℝ) ∈ Icc lo hi := fun s hs => by
    have hc : (s : ℝ) ∈ support c := hs
    rw [c.support_eq, hcOut, Metric.mem_ball, Real.dist_eq] at hc
    exact hρab s s.2 hc
  have hsupp : support bf ⊆ φ.toFun '' K := by
    intro z hz
    by_cases hzr : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hzr
      rw [mem_support, hbφ] at hz
      refine ⟨q, ?_, rfl⟩
      rw [hKdef]
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), hcne q.2 (right_ne_zero_of_mul hz)⟩
    · exact (hz (hbout z hzr)).elim
  have hKV : φ.toFun '' K ⊆ V ∩ range φ.toFun := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, mem_range_self q⟩
    rw [hKdef] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq2' : (q.2 : ℝ) ∈ Icc lo hi := hq2
    have h2 := (hab hq2').2
    have hball : q.2 ∈ Metric.ball t₀ r' := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [h2.1, h2.2]
    have hqAT : q ∈ A ×ˢ T := ⟨hfA hq1, hr'T hball⟩
    exact hAT hqAT
  have hcl : closure (support bf) ⊆ φ.toFun '' K := closure_minimal hsupp hKc
  -- the bounds
  have hlohi : lo ≤ hi := by
    have := hρab t₀ t₀.2 (by simp [hρ])
    exact this.1.trans this.2
  have hlo : lo ∈ φ.times := (hab ⟨le_rfl, hlohi⟩).1
  have hhi : hi ∈ φ.times := (hab ⟨hlohi, le_rfl⟩).1
  obtain ⟨Cx, hCx0, hCx⟩ := exists_abs_mvfderiv_le_of_metricFamily hlohi
    (φ.isRicciFlowOn.locallySmooth lo hlo hi hhi hlohi) f.contMDiff f.hasCompactSupport
  obtain ⟨Ct, hCt⟩ :=
    ((c.contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
      c.hasCompactSupport.deriv
  have hCt0 : 0 ≤ Ct := (norm_nonneg _).trans (hCt t₀)
  have hM0 : 0 ≤ max Cx Ct := le_max_of_le_left hCx0
  refine ⟨φ, hφ, bf, fun z => ?_, fun z => ?_, ?_,
    (hK.image φ.isOpenEmbedding.continuous).of_isClosed_subset isClosed_closure hcl,
    hcl.trans hKV, max Cx Ct, hM0, fun q => ?_⟩
  · by_cases hz : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hz
      rw [hbφ]
      exact mul_nonneg f.nonneg c.nonneg
    · exact le_of_eq (hbout z hz).symm
  · by_cases hz : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hz
      rw [hbφ]
      exact (mul_le_mul_of_nonneg_right f.le_one c.nonneg).trans (by rw [one_mul]; exact c.le_one)
    · exact (hbout z hz).le.trans zero_le_one
  · have hc1 : {s : φ.times | c s = 1} ∈ 𝓝 t₀ :=
      Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds (t₀ : ℝ) (half_pos hρ)))
        fun s hs => c.one_of_mem_closedBall (by rw [hcIn]; exact hs)
    rw [← φ.isOpenEmbedding.map_nhds_eq, EventuallyEq, eventually_map]
    have hf1 : {y | f y = 1} ∈ 𝓝 y₀ := f.eventuallyEq_one
    filter_upwards [prod_mem_nhds hf1 hc1] with q hq
    have h1 : f q.1 = 1 := hq.1
    have h2 : c q.2 = 1 := hq.2
    rw [hbφ, Pi.one_apply, h1, h2, one_mul]
  · have hg : ContMDiff ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun r : φ.Carrier × ℝ => f r.1 * c r.2 :=
      (f.contMDiff.comp contMDiff_fst).mul (c.contDiff.contMDiff.comp contMDiff_snd)
    refine hasGradientTimeBoundsAt_of_extension 𝓢 hM0 (a := fun r => f r.1 * c r.2) univ_mem
      hg.contMDiffOn (fun q' _ => (hbφ q').symm) (fun ξ => ?_) ?_
    · have hfun : (fun y => f y * c (q.2 : ℝ)) = fun y => c (q.2 : ℝ) * f y :=
        funext fun y => mul_comm _ _
      change |mvfderiv (𝓡 φ.dim) (fun y => f y * c (q.2 : ℝ)) q.1 ξ| ≤ _
      rw [hfun, mvfderiv_const_mul (𝓡 φ.dim) (c (q.2 : ℝ))
        (f.contMDiff.mdifferentiableAt (by simp)), _root_.smul_apply, smul_eq_mul,
        abs_mul]
      by_cases hc : c (q.2 : ℝ) = 0
      · rw [hc, abs_zero, zero_mul]
        exact mul_nonneg hM0 (Real.sqrt_nonneg _)
      · have h1 : |c (q.2 : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg c.nonneg]
          exact c.le_one
        have h2 := hCx q.2 (hcne q.2 hc) q.1 ξ
        have h3 : Cx * Real.sqrt ((φ.metric q.2).inner q.1 ξ ξ) ≤
            max Cx Ct * Real.sqrt ((φ.metric q.2).inner q.1 ξ ξ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        calc |c (q.2 : ℝ)| * |mvfderiv (𝓡 φ.dim) f q.1 ξ|
            ≤ 1 * |mvfderiv (𝓡 φ.dim) f q.1 ξ| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact h2.trans h3
    · change |deriv (fun s => f q.1 * c s) q.2| ≤ _
      rw [deriv_const_mul (f q.1) (((c.contDiff (n := 1)).differentiable one_ne_zero) _), abs_mul]
      have h1 : |f q.1| ≤ 1 := by
        rw [abs_of_nonneg f.nonneg]
        exact f.le_one
      have h2 : |deriv (fun s => c s) q.2| ≤ Ct := hCt _
      calc |f q.1| * |deriv (fun s => c s) q.2| ≤ 1 * Ct :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ ≤ max Cx Ct := by rw [one_mul]; exact le_max_right _ _

end Bump

/-! ## The smoothing child over the coordinate gauge -/

section Smoothing

open Metric

/-- **Child (the coordinate Lipschitz gauge of `u` in one chart).** Let `u` be continuous and
locally `Lx`-Lipschitz on every time slice of a product chart `φ` for the chart distances
`d_{g'_t}`. Read `u ∘ φ` in the chart `e = extChartAt y₀` of `M'`. For a compact set `K` of
coordinates inside the chart target, a compact time interval `[lo, hi] ⊆ I'` and `ε > 0`, there
is `δ > 0` such that for `x ∈ K`, `s ∈ [lo, hi]`, coordinates `x₁, x₂` within `δ` of `x` and a time
`s' ∈ [lo, hi]` within `δ` of `s`,
`|u(φ(e⁻¹ x₁, s')) - u(φ(e⁻¹ x₂, s'))| ≤ (Lx + ε) |de⁻¹_x (x₁ - x₂)|_{g'_s}`.

*Why true.* The metric `g'_s(e⁻¹ x')` read on coordinate vectors through `de⁻¹_{x'}` is
continuous in `(s, x')` on `[lo, hi] × e.target` (`IsRicciFlowOn.locallySmooth`) and positive
definite, hence uniformly within a factor `1 + ε'` of its value at `(s, x)` for `(s', x')`
within `δ` of `(s, x)`, uniformly over the compact `[lo, hi] × K`; shrink `δ` so that the
`δ`-balls around `K` stay in the target. The coordinate segment from `x₂` to `x₁` then has
`g'_{s'}`-length at most `(1 + ε') |de⁻¹_x (x₁ - x₂)|_{g'_s}`. A function that is locally
`Lx`-Lipschitz for `d_{g'_{s'}}` changes along a `C¹` curve by at most `Lx` times its length
(cover the compact curve by the Lipschitz neighbourhoods, subdivide, and use
`d ≤ length` on each piece). Take `Lx ε' ≤ ε`. -/
def SpacetimeChartCoordinateGaugeStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {time : 𝓜 → ℝ}
    (φ : SpacetimeChart I 𝓜 time) (u : 𝓜 → ℝ) (Lx : ℝ), 0 ≤ Lx → Continuous u →
    (∀ (t : φ.times) (y : φ.Carrier), ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      ENNReal.ofReal |u (φ (a, t)) - u (φ (b, t))| ≤
        ENNReal.ofReal Lx * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b) →
    ∀ (y₀ : φ.Carrier) {K : Set (EuclideanSpace ℝ (Fin φ.dim))}, IsCompact K →
      K ⊆ (extChartAt (𝓡 φ.dim) y₀).target → ∀ {lo hi : ℝ}, Icc lo hi ⊆ φ.times →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ s ∈ Icc lo hi,
        ∀ x₁ ∈ Metric.ball x δ, ∀ x₂ ∈ Metric.ball x δ, ∀ s' : φ.times,
          (s' : ℝ) ∈ Icc lo hi → |(s' : ℝ) - s| < δ →
          |u (φ ((extChartAt (𝓡 φ.dim) y₀).symm x₁, s')) -
              u (φ ((extChartAt (𝓡 φ.dim) y₀).symm x₂, s'))| ≤
            (Lx + ε) * Real.sqrt ((φ.metric s).inner ((extChartAt (𝓡 φ.dim) y₀).symm x)
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim)
                (extChartAt (𝓡 φ.dim) y₀).symm (range (𝓡 φ.dim)) x (x₁ - x₂))
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim)
                (extChartAt (𝓡 φ.dim) y₀).symm (range (𝓡 φ.dim)) x (x₁ - x₂)))

/-- **`SpacetimeChartLipschitzSmoothingStatement` over the coordinate gauge child.** In the
chart `e = extChartAt y₀` of a chart `φ` through `x`, take
`O = φ(e⁻¹ B(e y₀, R) × (t₀ - ρ, t₀ + ρ))` with `[t₀ - ρ, t₀ + ρ] ∩ I' ⊆ [lo, hi] ⊆ I'`.
Read `u ∘ φ` in coordinates, clamp time to `[lo, hi]` and cut off in space:
`F(x, s) = χ(x) u(φ(e⁻¹ x, clamp s))`. On the compact set
`Z = B̄(e y₀, R) × [lo, hi]`, `F` has the local gauge
`N_z(v, τ) = (Lx + ε) |de⁻¹ v|_{g'_s} + Lt |τ|` (`SpacetimeChartCoordinateGaugeStatement` and
the time bound), so mollification (`exists_contDiff_approx_of_local_gauge`) gives a smooth `h`
with `|h - F| ≤ ε` and `|Dh(z)(v, τ)| ≤ N_z(v, τ)` on `Z`. Then `w = h(e ·, ·)` on the image
of `φ` has the required bounds, since `de⁻¹ ∘ de = id`. -/
theorem spacetimeChartLipschitzSmoothing_of_gauge
    (hG : SpacetimeChartCoordinateGaugeStatement.{u}) :
    SpacetimeChartLipschitzSmoothingStatement.{u} := by
  intro I 𝓜 _ 𝓢 u Lx Lt hLx hLt hu hsp htm x
  obtain ⟨φ, hφ, ⟨y₀, t₀⟩, hp⟩ := 𝓢.exists_mem_range x
  have hp' : φ.toFun (y₀, t₀) = x := hp
  subst hp'
  set e := extChartAt (𝓡 φ.dim) y₀ with he
  set x₀ := e y₀ with hx₀
  have hx₀t : x₀ ∈ e.target := mem_extChartAt_target y₀
  obtain ⟨R₄, hR₄, hballT⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target y₀) x₀ hx₀t
  set R := R₄ / 4 with hRdef
  have hR : 0 < R := by positivity
  have hcl2 : closedBall x₀ (2 * R) ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hballT
  obtain ⟨lo, hi, ρ, hρ, hab, hρab⟩ :=
    exists_Icc_nhds_of_ordConnected φ.ordConnected_times t₀.2 one_pos
  have hIcc : Icc lo hi ⊆ φ.times := fun s hs => (hab hs).1
  have hlohi : lo ≤ hi := by
    have := hρab t₀ t₀.2 (by simp [hρ])
    exact this.1.trans this.2
  set S : Set (φ.Carrier × φ.times) :=
    (e.source ∩ e ⁻¹' ball x₀ R) ×ˢ {s : φ.times | |(s : ℝ) - (t₀ : ℝ)| < ρ} with hSdef
  have hSo : IsOpen S :=
    (isOpen_extChartAt_preimage' y₀ isOpen_ball).prod
      (isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
        continuous_const)
  have hSmem : ∀ q ∈ S, q.1 ∈ e.source ∧ e q.1 ∈ ball x₀ R ∧ (q.2 : ℝ) ∈ Icc lo hi :=
    fun q hq => ⟨hq.1.1, hq.1.2, hρab q.2 q.2.2 hq.2⟩
  refine ⟨φ, hφ, φ.toFun '' S, φ.isOpenEmbedding.isOpenMap S hSo,
    ⟨(y₀, t₀), ⟨⟨mem_extChartAt_source y₀, mem_ball_self hR⟩, by simp [hρ]⟩, rfl⟩,
    image_subset_range _ _, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hgauge⟩ := hG φ u Lx hLx hu (hsp φ hφ) y₀ (isCompact_closedBall x₀ R)
    ((closedBall_subset_closedBall (by linarith)).trans hcl2) hIcc ε hε
  -- the clamped time
  let cs : ℝ → φ.times := fun s =>
    ⟨(projIcc lo hi hlohi s : ℝ), hIcc (projIcc lo hi hlohi s).2⟩
  have hcs_lip : ∀ s s' : ℝ, |((cs s : φ.times) : ℝ) - (cs s' : ℝ)| ≤ |s - s'| :=
    fun s s' => abs_projIcc_sub_projIcc hlohi
  have hcs_eq : ∀ s : ℝ, s ∈ Icc lo hi → ((cs s : φ.times) : ℝ) = s := fun s hs => by
    change (projIcc lo hi hlohi s : ℝ) = s
    rw [projIcc_of_mem hlohi hs]
  have hcs_mem : ∀ s : ℝ, ((cs s : φ.times) : ℝ) ∈ Icc lo hi := fun s =>
    (projIcc lo hi hlohi s).2
  have hcs_cont : Continuous cs :=
    (continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  -- the spatial cutoff
  let χ : ContDiffBump x₀ := ⟨3 * R / 2, 2 * R, by positivity, by linarith⟩
  have hχts : tsupport χ ⊆ e.target := by
    rw [χ.tsupport_eq]
    exact hcl2
  -- the function in coordinates
  let F : EuclideanSpace ℝ (Fin φ.dim) × ℝ → ℝ := fun z => χ z.1 * u (φ (e.symm z.1, cs z.2))
  have hFc : Continuous F := by
    refine continuous_of_tsupport fun z hz => ?_
    have hz1 : z.1 ∈ e.target := by
      have h1 : tsupport F ⊆ Prod.fst ⁻¹' tsupport χ :=
        closure_minimal (fun z' hz' => subset_tsupport _ (left_ne_zero_of_mul hz'))
          ((isClosed_tsupport _).preimage continuous_fst)
      exact hχts (h1 hz)
    have hA : ContinuousAt (fun z : EuclideanSpace ℝ (Fin φ.dim) × ℝ => (e.symm z.1, cs z.2)) z :=
      ((continuousAt_extChartAt_symm'' hz1).comp continuous_fst.continuousAt).prodMk
        (hcs_cont.comp continuous_snd).continuousAt
    exact (χ.continuous.comp continuous_fst).continuousAt.mul
      (hu.continuousAt.comp (φ.continuous.continuousAt.comp hA))
  -- the gauge
  let N : EuclideanSpace ℝ (Fin φ.dim) × ℝ → EuclideanSpace ℝ (Fin φ.dim) × ℝ → ℝ :=
    fun z w => (Lx + ε) * Real.sqrt ((φ.metric z.2).inner (e.symm z.1)
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim) e.symm (range (𝓡 φ.dim))
        z.1 w.1)
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim) e.symm (range (𝓡 φ.dim))
        z.1 w.1)) + Lt * |w.2|
  have hin : ∀ (s : ℝ) (y : φ.Carrier) (a : TangentSpace (𝓡 φ.dim) y) (c : ℝ),
      (φ.metric s).inner y (c • a) (c • a) = c * c * (φ.metric s).inner y a a := by
    intro s y a c
    simp [mul_assoc]
  have hhom : ∀ z, ∀ c : ℝ, 0 < c → ∀ w, N z (c • w) = c * N z w := by
    intro z c hc w
    have e1 : (c • w).1 = c • w.1 := rfl
    have e2 : (c • w).2 = c * w.2 := rfl
    have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim) e.symm
        (range (𝓡 φ.dim)) z.1 (c • w.1) = c • mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim))
          (𝓡 φ.dim) e.symm (range (𝓡 φ.dim)) z.1 w.1 :=
      ContinuousLinearMap.map_smul _ c w.1
    simp only [N]
    rw [e1, e2, h1, hin, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
      abs_mul, abs_of_pos hc]
    ring
  set Z : Set (EuclideanSpace ℝ (Fin φ.dim) × ℝ) := closedBall x₀ R ×ˢ Icc lo hi with hZdef
  have hZ : IsCompact Z := (isCompact_closedBall x₀ R).prod isCompact_Icc
  set δ' := min δ (R / 2) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hN : ∀ z ∈ Z, ∀ p ∈ ball z δ', ∀ p' ∈ ball z δ', |F p - F p'| ≤ N z (p - p') := by
    intro z hz p hp p' hp'
    have hp12 : dist p.1 z.1 < δ' ∧ dist p.2 z.2 < δ' := by
      rw [mem_ball, Prod.dist_eq] at hp
      exact max_lt_iff.1 hp
    have hp'12 : dist p'.1 z.1 < δ' ∧ dist p'.2 z.2 < δ' := by
      rw [mem_ball, Prod.dist_eq] at hp'
      exact max_lt_iff.1 hp'
    have hz1 : dist z.1 x₀ ≤ R := hz.1
    have hone : ∀ q : EuclideanSpace ℝ (Fin φ.dim) × ℝ, dist q.1 z.1 < δ' →
        F q = u (φ (e.symm q.1, cs q.2)) := by
      intro q hq
      have hq1 : q.1 ∈ closedBall x₀ (3 * R / 2) := by
        rw [mem_closedBall]
        have := dist_triangle q.1 z.1 x₀
        have h2 : δ' ≤ R / 2 := min_le_right _ _
        linarith
      change χ q.1 * _ = _
      rw [χ.one_of_mem_closedBall hq1, one_mul]
    rw [hone p hp12.1, hone p' hp'12.1]
    have hδδ : δ' ≤ δ := min_le_left _ _
    have hx1 : p.1 ∈ ball z.1 δ := mem_ball.2 (hp12.1.trans_le hδδ)
    have hx2 : p'.1 ∈ ball z.1 δ := mem_ball.2 (hp'12.1.trans_le hδδ)
    have hcz : ((cs p.2 : φ.times) : ℝ) - z.2 = (cs p.2 : ℝ) - cs z.2 := by
      rw [hcs_eq z.2 hz.2]
    have hts : |((cs p.2 : φ.times) : ℝ) - z.2| < δ := by
      rw [hcz]
      refine (hcs_lip _ _).trans_lt ?_
      rw [← Real.dist_eq]
      exact hp12.2.trans_le hδδ
    have h1 := hgauge z.1 hz.1 z.2 hz.2 p.1 hx1 p'.1 hx2 (cs p.2) (hcs_mem _) hts
    have h2 := htm φ hφ (e.symm p'.1) (cs p.2) (cs p'.2)
    have h3 : Lt * |((cs p.2 : φ.times) : ℝ) - (cs p'.2 : ℝ)| ≤ Lt * |p.2 - p'.2| :=
      mul_le_mul_of_nonneg_left (hcs_lip _ _) hLt
    calc |u (φ (e.symm p.1, cs p.2)) - u (φ (e.symm p'.1, cs p'.2))|
        ≤ |u (φ (e.symm p.1, cs p.2)) - u (φ (e.symm p'.1, cs p.2))| +
          |u (φ (e.symm p'.1, cs p.2)) - u (φ (e.symm p'.1, cs p'.2))| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 (h2.trans h3)
      _ = N z (p - p') := rfl
  obtain ⟨h, hh, hclose, hderiv⟩ :=
    RicciFlow.Analysis.GaugeLipschitz.exists_contDiff_approx_of_local_gauge hFc hZ hhom hδ' hN hε
  -- the smoothing
  let w : 𝓜 → ℝ := extend φ.toFun (fun q : φ.Carrier × φ.times => h (e q.1, q.2)) u
  have hwφ : ∀ q, w (φ.toFun q) = h (e q.1, q.2) := fun q =>
    φ.isOpenEmbedding.injective.extend_apply _ _ q
  have hFq : ∀ q ∈ S, F (e q.1, q.2) = u (φ.toFun q) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hSmem q hq
    have hb : e q.1 ∈ closedBall x₀ (3 * R / 2) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hq2)
    change χ (e q.1) * u (φ (e.symm (e q.1), cs q.2)) = _
    rw [χ.one_of_mem_closedBall hb, one_mul, e.left_inv hq1]
    have hc : cs q.2 = q.2 := Subtype.ext (hcs_eq _ hq3)
    rw [hc]
  refine ⟨w, fun z hz => ?_, fun q hq => ?_⟩
  · obtain ⟨q, hqS, rfl⟩ := hz
    obtain ⟨-, hq2, hq3⟩ := hSmem q hqS
    rw [hwφ, ← hFq q hqS]
    exact hclose _ ⟨ball_subset_closedBall hq2, hq3⟩
  · obtain ⟨q', hq'S, hq'q⟩ := hq
    have hqq : q' = q := φ.injective hq'q
    subst hqq
    obtain ⟨hq1, hq2, hq3⟩ := hSmem q' hq'S
    have hzZ : (e q'.1, (q'.2 : ℝ)) ∈ Z := ⟨ball_subset_closedBall hq2, hq3⟩
    have hd : DifferentiableAt ℝ h (e q'.1, (q'.2 : ℝ)) := hh.differentiable (by simp) _
    have hsrc : q'.1 ∈ (chartAt (EuclideanSpace ℝ (Fin φ.dim)) y₀).source := by
      rw [← extChartAt_source (I := 𝓡 φ.dim)]
      exact hq1
    have hW : (e.source ×ˢ (univ : Set ℝ)) ∈ 𝓝 (q'.1, (q'.2 : ℝ)) :=
      prod_mem_nhds ((isOpen_extChartAt_source y₀).mem_nhds hq1) univ_mem
    have ha : ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun r : φ.Carrier × ℝ => h (e r.1, r.2)) (e.source ×ˢ (univ : Set ℝ)) := by
      have h1 : ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) ∞
          (fun r : φ.Carrier × ℝ => e r.1) (e.source ×ˢ (univ : Set ℝ)) :=
        contMDiffOn_extChartAt.comp contMDiff_fst.contMDiffOn fun r hr => by
          rw [← extChartAt_source (I := 𝓡 φ.dim)]
          exact hr.1
      exact hh.contMDiff.comp_contMDiffOn (h1.prodMk_space contMDiff_snd.contMDiffOn)
    refine hasGradientTimeBoundsAt_of_extension 𝓢 (by linarith : 0 ≤ Lx + ε)
      (a := fun r => h (e r.1, r.2)) hW ha (fun q'' _ => (hwφ q'').symm) (fun ξ => ?_) ?_
    · have hg1 : HasFDerivAt (fun x' => h (x', (q'.2 : ℝ)))
          ((fderiv ℝ h (e q'.1, (q'.2 : ℝ))).comp (ContinuousLinearMap.inl ℝ _ ℝ)) (e q'.1) :=
        hd.hasFDerivAt.comp (e q'.1) (hasFDerivAt_prodMk_left (e q'.1) (q'.2 : ℝ))
      have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) 𝓘(ℝ, ℝ)
          (fun x' => h (x', (q'.2 : ℝ))) (e q'.1) :=
        hg1.differentiableAt.mdifferentiableAt
      have hme : MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) e q'.1 :=
        mdifferentiableAt_extChartAt hsrc
      have hc := mvfderiv_comp_apply q'.1 hmd hme ξ
      change |mvfderiv (𝓡 φ.dim) ((fun x' => h (x', (q'.2 : ℝ))) ∘ e) q'.1 ξ| ≤ _
      rw [hc, mvfderiv_eq_fderiv, hg1.fderiv]
      set v := mfderiv (𝓡 φ.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) e q'.1 ξ with hvdef
      have hb := hderiv _ hzZ (v, 0)
      refine (Eq.trans_le ?_ hb).trans (le_of_eq ?_)
      · rfl
      have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 φ.dim)
        (x := y₀) hq1
      have hv : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim) e.symm
          (range (𝓡 φ.dim)) (e q'.1) v = ξ := by
        have := congrArg (fun L => L ξ) hid
        simp only [ContinuousLinearMap.comp_apply] at this
        exact this
      have hpt : e.symm (e q'.1) = q'.1 := e.left_inv hq1
      have key : ∀ (y' : φ.Carrier) (a : EuclideanSpace ℝ (Fin φ.dim)), y' = q'.1 → a = ξ →
          (φ.metric q'.2).inner y' a a = (φ.metric q'.2).inner q'.1 ξ ξ := by
        rintro _ _ rfl rfl
        rfl
      simp only [N, abs_zero, mul_zero, add_zero]
      rw [key _ _ hpt hv]
    · change |deriv (fun s => h (e q'.1, s)) q'.2| ≤ Lt + ε
      have hl : HasDerivAt (fun s : ℝ => (e q'.1, s))
          ((0 : EuclideanSpace ℝ (Fin φ.dim)), (1 : ℝ)) (q'.2 : ℝ) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have hdd := (hd.hasFDerivAt.comp_hasDerivAt (q'.2 : ℝ) hl).deriv
      rw [show (fun s => h (e q'.1, s)) = h ∘ fun s : ℝ => (e q'.1, s) from rfl, hdd]
      refine (hderiv _ hzZ _).trans ?_
      have h0 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim) e.symm
          (range (𝓡 φ.dim)) (e q'.1) (0 : EuclideanSpace ℝ (Fin φ.dim)) = 0 :=
        ContinuousLinearMap.map_zero _
      have hq0 : (φ.metric (q'.2 : ℝ)).inner (e.symm (e q'.1)) 0 0 = 0 := by simp
      simp only [N]
      rw [h0, hq0, Real.sqrt_zero, mul_zero, zero_add, abs_one, mul_one]
      linarith

end Smoothing

/-! ## The coordinate gauge over two chart-level children -/

section Gauge

/-- **Child (Lipschitz bound along a coordinate segment).** On a manifold `M` modelled on `ℝⁿ`
with a smooth metric `g`, let `f` be locally `L`-Lipschitz for `d_g`. If the coordinate segment
`[x₂, x₁]` of the chart `e = extChartAt y₀` lies in the chart target and its velocity
`de⁻¹ (x₁ - x₂)` has `g`-length at most `C` along it, then `|f(e⁻¹ x₁) - f(e⁻¹ x₂)| ≤ L C`.

*Why true.* The curve `γ(τ) = e⁻¹(x₂ + τ (x₁ - x₂))`, `τ ∈ [0, 1]`, is smooth with
`γ'(τ) = de⁻¹ (x₁ - x₂)`, so its `g`-length on `[a, b] ⊆ [0, 1]` is at most `C (b - a)`. By the
Lebesgue number lemma for the cover of `[0, 1]` by the open sets `γ⁻¹(interior U_y)`, a fine
subdivision `0 = τ₀ < … < τ_N = 1` has consecutive points `γ τ_k`, `γ τ_{k+1}` in one Lipschitz
neighbourhood; then `|f(γ τ_{k+1}) - f(γ τ_k)| ≤ L d(γ τ_k, γ τ_{k+1}) ≤ L C (τ_{k+1} - τ_k)`
(`riemannianEDistOf_le_riemannianPathELength`), and the sum telescopes. -/
def ChartSegmentLipschitzStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (L : ℝ), 0 ≤ L →
    (∀ y : M, ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      ENNReal.ofReal |f a - f b| ≤ ENNReal.ofReal L * riemannianEDistOf g a b) →
    ∀ (y₀ : M) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
      segment ℝ x₂ x₁ ⊆ (extChartAt (𝓡 n) y₀).target → ∀ C : ℝ, 0 ≤ C →
      (∀ τ ∈ Icc (0 : ℝ) 1,
        g.inner ((extChartAt (𝓡 n) y₀).symm (x₂ + τ • (x₁ - x₂)))
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
            (range (𝓡 n)) (x₂ + τ • (x₁ - x₂)) (x₁ - x₂))
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
            (range (𝓡 n)) (x₂ + τ • (x₁ - x₂)) (x₁ - x₂)) ≤ C ^ 2) →
      |f ((extChartAt (𝓡 n) y₀).symm x₁) - f ((extChartAt (𝓡 n) y₀).symm x₂)| ≤ L * C

/-- **Child (uniform continuity of a metric family in coordinates).** For a metric family that is
locally smooth on `[lo, hi]`, read in the chart `e = extChartAt y₀` on coordinate vectors
through `de⁻¹`, a compact set `K` of the chart target and `θ > 0`, there is `δ > 0` such that the
coordinate metric at `(s', x')` is at most `(1 + θ)²` times that at `(s, x)` whenever `x ∈ K`,
`|x' - x| < δ`, `s, s' ∈ [lo, hi]` and `|s' - s| < δ`.

*Why true.* The coordinate metric `(s, x', v) ↦ g_s(e⁻¹ x')(de⁻¹ v, de⁻¹ v)` is continuous on
`[lo, hi] × e.target × E` (`MetricFamilyLocallySmoothOn` gives continuity of the metric tensor on
`[lo, hi] × M`; `de⁻¹` is continuous on the open target) and positive on unit vectors, since
`de⁻¹` is invertible there. On the compact set `[lo, hi] × K̄_r × S` (`K̄_r` a closed
`r`-thickening of `K` inside the target, `S` the unit sphere) it is bounded below by `λ > 0` and
uniformly continuous; take `δ ≤ r` with oscillation below `λ ((1 + θ)² - 1)` and use
homogeneity in `v`. -/
def ChartMetricUniformStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) {lo hi : ℝ}, lo ≤ hi →
    RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g lo hi →
    ∀ (y₀ : M) {K : Set (EuclideanSpace ℝ (Fin n))}, IsCompact K →
      K ⊆ (extChartAt (𝓡 n) y₀).target → ∀ θ : ℝ, 0 < θ → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ K, ∀ s ∈ Icc lo hi, ∀ x' ∈ Metric.ball x δ, ∀ s' ∈ Icc lo hi, |s' - s| < δ →
          ∀ v : EuclideanSpace ℝ (Fin n),
            (g s').inner ((extChartAt (𝓡 n) y₀).symm x')
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
                (range (𝓡 n)) x' v)
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
                (range (𝓡 n)) x' v) ≤
            (1 + θ) ^ 2 * (g s).inner ((extChartAt (𝓡 n) y₀).symm x)
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
                (range (𝓡 n)) x v)
              (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) y₀).symm
                (range (𝓡 n)) x v)

/-- **The coordinate gauge from the two chart-level children.** With `θ = ε / (Lx + 1)`, the
segment `[x₂, x₁]` lies in `B(x, δ)` inside the target, its velocity has length at most
`(1 + θ) |de⁻¹_x (x₁ - x₂)|_{g'_s}` in `g'_{s'}`, and `Lx (1 + θ) ≤ Lx + ε`. -/
theorem spacetimeChartCoordinateGauge_of_children (hseg : ChartSegmentLipschitzStatement.{u})
    (hmet : ChartMetricUniformStatement.{u}) : SpacetimeChartCoordinateGaugeStatement.{u} := by
  intro I 𝓜 _ time φ u Lx hLx hu hsp y₀ K hK hKt lo hi hIcc ε hε
  rcases (Set.eq_empty_or_nonempty (Icc lo hi)) with hE | ⟨t₁, ht₁⟩
  · refine ⟨1, one_pos, fun x _ s hs => ?_⟩
    rw [hE] at hs
    exact absurd hs (Set.notMem_empty s)
  have hlohi : lo ≤ hi := ht₁.1.trans ht₁.2
  have hlo : lo ∈ φ.times := hIcc ⟨le_rfl, hlohi⟩
  have hhi : hi ∈ φ.times := hIcc ⟨hlohi, le_rfl⟩
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open (isOpen_extChartAt_target y₀) hKt
  set θ : ℝ := ε / (Lx + 1) with hθdef
  have hθ : 0 < θ := div_pos hε (by linarith)
  obtain ⟨δ₂, hδ₂, hcmp⟩ := hmet φ.metric hlohi
    (φ.isRicciFlowOn.locallySmooth lo hlo hi hhi hlohi) y₀ hK hKt θ hθ
  refine ⟨min r δ₂, lt_min hr hδ₂, fun x hx s hs x₁ hx₁ x₂ hx₂ s' hs' hss' => ?_⟩
  have hball : Metric.ball x (min r δ₂) ⊆ (extChartAt (𝓡 φ.dim) y₀).target := fun y hy =>
    hrK (Metric.mem_cthickening_of_dist_le y x r K hx
      ((Metric.mem_ball.1 hy).le.trans (min_le_left _ _)))
  have hseg' : segment ℝ x₂ x₁ ⊆ Metric.ball x (min r δ₂) :=
    (convex_ball x (min r δ₂)).segment_subset hx₂ hx₁
  set G : ℝ := (φ.metric s).inner ((extChartAt (𝓡 φ.dim) y₀).symm x)
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim)
      (extChartAt (𝓡 φ.dim) y₀).symm (range (𝓡 φ.dim)) x (x₁ - x₂))
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin φ.dim)) (𝓡 φ.dim)
      (extChartAt (𝓡 φ.dim) y₀).symm (range (𝓡 φ.dim)) x (x₁ - x₂)) with hGdef
  have hG0 : 0 ≤ G := metric_inner_self_nonneg _ _ _
  have hC0 : 0 ≤ (1 + θ) * Real.sqrt G := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h1 := hseg (φ.metric s') (fun a => u (φ (a, s'))) Lx hLx (hsp s') y₀ x₁ x₂
    (hseg'.trans hball) ((1 + θ) * Real.sqrt G) hC0 fun τ hτ => by
      have hmem : x₂ + τ • (x₁ - x₂) ∈ Metric.ball x δ₂ := by
        have h : x₂ + τ • (x₁ - x₂) ∈ segment ℝ x₂ x₁ := by
          rw [segment_eq_image']
          exact ⟨τ, hτ, rfl⟩
        exact Metric.ball_subset_ball (min_le_right _ _) (hseg' h)
      refine (hcmp x hx s hs _ hmem s' hs' (hss'.trans_le (min_le_right _ _)) _).trans
        (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hG0]
  refine h1.trans ?_
  have hLθ : Lx * θ ≤ ε := by
    rw [hθdef, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc Lx * ((1 + θ) * Real.sqrt G) = (Lx + Lx * θ) * Real.sqrt G := by ring
    _ ≤ (Lx + ε) * Real.sqrt G := by gcongr

end Gauge

/-- **`SpacetimeLipschitzSmoothingStatement` over the coordinate gauge child**: the bump child is
proved (`spacetimeChartBump`) and the one-chart smoothing follows from the gauge. -/
theorem spacetimeLipschitzSmoothing_of_coordinateGauge
    (hG : SpacetimeChartCoordinateGaugeStatement.{u}) :
    SpacetimeLipschitzSmoothingStatement.{u} :=
  spacetimeLipschitzSmoothing_of_children (spacetimeChartLipschitzSmoothing_of_gauge hG)
    spacetimeChartBump

/-- **`SpacetimeLipschitzSmoothingStatement` over the two chart-level children** -/
theorem spacetimeLipschitzSmoothing_of_chartChildren (hseg : ChartSegmentLipschitzStatement.{u})
    (hmet : ChartMetricUniformStatement.{u}) : SpacetimeLipschitzSmoothingStatement.{u} :=
  spacetimeLipschitzSmoothing_of_coordinateGauge
    (spacetimeChartCoordinateGauge_of_children hseg hmet)

/-! ## The segment child -/

section Segment

open Metric

/-- **The segment child, proved.** -/
theorem chartSegmentLipschitz : ChartSegmentLipschitzStatement.{u} := by
  intro n M _ _ _ g f L hL hf y₀ x₁ x₂ hseg C hC hvel
  set e := extChartAt (𝓡 n) y₀ with he
  set v : EuclideanSpace ℝ (Fin n) := x₁ - x₂ with hv
  let ℓ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ => x₂ + τ • v
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hℓ : ∀ τ ∈ Icc (0 : ℝ) 1, ℓ τ ∈ e.target := fun τ hτ => hseg (by
    rw [segment_eq_image']
    exact ⟨τ, hτ, rfl⟩)
  let γ : ℝ → M := fun τ => e.symm (ℓ τ)
  have hrange : range (𝓡 n) = univ := ModelWithCorners.range_eq_univ _
  -- smoothness and velocity of the coordinate segment
  have hγsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) := by
    have hℓsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ℓ :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    exact ((contMDiffOn_extChartAt_symm y₀).comp hℓsm.contMDiffOn hℓ).of_le (by simp)
  have hvelγ : ∀ τ ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ τ 1 =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (range (𝓡 n)) (ℓ τ) v := by
    intro τ hτ
    have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm (ℓ τ) := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (x := y₀) (hℓ τ hτ)
      rwa [hrange, mdifferentiableWithinAt_univ] at this
    have hℓd : HasDerivAt ℓ v τ := by
      have h := ((hasDerivAt_id τ).smul_const v).const_add x₂
      simp only [id, one_smul] at h
      exact h
    have hℓm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ℓ τ :=
      hℓd.differentiableAt.mdifferentiableAt
    rw [show γ = e.symm ∘ ℓ from rfl, mfderiv_comp τ hsymm hℓm, hrange, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hℓd.hasFDerivAt.fderiv]
    exact congrArg _ (one_smul ℝ v)
  -- the length of a piece
  have hlen : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    refine (riemannianEDistOf_le_riemannianPathELength g γ
      (.of_contMDiffOn (hγsm.mono hsub)) hab).trans ?_
    unfold riemannianPathELength
    calc ∫⁻ s in Ioo a b, ENNReal.ofReal (Real.sqrt (g.inner (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)))
        ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal C := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          have hs' : s ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hs)
          rw [hvelγ s hs']
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.sqrt _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt (hvel s hs')
            _ = C := Real.sqrt_sq hC
      _ = ENNReal.ofReal (C * (b - a)) := by
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hC]
  -- a Lebesgue number for the Lipschitz neighbourhoods along the segment
  choose U hU hUL using hf
  let O : Icc (0 : ℝ) 1 → Set ℝ := fun i =>
    ℓ ⁻¹' (e.target ∩ e.symm ⁻¹' interior (U (γ i)))
  have hOo : ∀ i, IsOpen (O i) := fun i =>
    ((continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀)
      isOpen_interior).preimage hℓc
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, O i := fun τ hτ =>
    mem_iUnion.2 ⟨⟨τ, hτ⟩, hℓ τ hτ, mem_interior_iff_mem_nhds.2 (hU _)⟩
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hOo hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hstep : (1 : ℝ) / N < η := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN
    linarith
  have hpiece : ∀ k < N, |f (γ (((k + 1 : ℕ) : ℝ) / N)) - f (γ ((k : ℝ) / N))| ≤
      L * C / N := by
    intro k hk
    have hd : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
      rw [div_sub_div_same]
      push_cast
      ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hk
    have hkk : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    obtain ⟨i, hi⟩ := hleb _ ⟨hk0, hkk.trans hk1⟩
    have hmem1 : (k : ℝ) / N ∈ O i := hi (mem_ball_self hη)
    have hmem2 : ((k + 1 : ℕ) : ℝ) / N ∈ O i := hi (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith), hd]
      exact hstep)
    have ha : γ ((k : ℝ) / N) ∈ U (γ i) := interior_subset hmem1.2
    have hb : γ (((k + 1 : ℕ) : ℝ) / N) ∈ U (γ i) := interior_subset hmem2.2
    have h1 := hUL (γ i) _ hb _ ha
    rw [riemannianEDistOf_comm] at h1
    have h2 := hlen _ _ hk0 hkk hk1
    have h3 : ENNReal.ofReal |f (γ (((k + 1 : ℕ) : ℝ) / N)) - f (γ ((k : ℝ) / N))| ≤
        ENNReal.ofReal (L * C / N) := by
      calc _ ≤ ENNReal.ofReal L * riemannianEDistOf g (γ ((k : ℝ) / N))
            (γ (((k + 1 : ℕ) : ℝ) / N)) := h1
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N)) := by
            gcongr
        _ = ENNReal.ofReal (L * C / N) := by
            rw [← ENNReal.ofReal_mul hL, hd]
            congr 1
            ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have htel : f (γ 1) - f (γ 0) = ∑ k ∈ Finset.range N,
      (f (γ (((k + 1 : ℕ) : ℝ) / N)) - f (γ ((k : ℝ) / N))) := by
    have hts := Finset.sum_range_sub (fun k : ℕ => f (γ ((k : ℝ) / N))) N
    rw [hts]
    simp [hN0]
  have hγ1 : γ 1 = e.symm x₁ := by simp [γ, ℓ, hv]
  have hγ0 : γ 0 = e.symm x₂ := by simp [γ, ℓ]
  rw [← hγ1, ← hγ0, htel]
  calc |∑ k ∈ Finset.range N, (f (γ (((k + 1 : ℕ) : ℝ) / N)) - f (γ ((k : ℝ) / N)))|
      ≤ ∑ k ∈ Finset.range N, |f (γ (((k + 1 : ℕ) : ℝ) / N)) - f (γ ((k : ℝ) / N))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, L * C / N :=
        Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
    _ = L * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

end Segment

/-! ## The coordinate metric child -/

section ChartMetric

open Metric Bundle

/-- **The coordinate metric child, proved.** -/
theorem chartMetricUniform : ChartMetricUniformStatement.{u} := by
  intro n M _ _ _ g lo hi hlh hg y₀ K hK hKt θ hθ
  set e := extChartAt (𝓡 n) y₀ with he
  have hrange : range (𝓡 n) = univ := ModelWithCorners.range_eq_univ _
  try simp only [hrange, mfderivWithin_univ]
  have hto : IsOpen e.target := isOpen_extChartAt_target y₀
  -- the coordinate metric and its continuity
  let Q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ := fun p =>
    (g p.1).inner (e.symm p.2.1)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm p.2.1 p.2.2)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm p.2.1 p.2.2)
  have hQ : ContinuousOn Q (Icc lo hi ×ˢ (e.target ×ˢ univ)) := by
    have hq := (hg.metricFamilySmoothOn hlh).metricQuadratic_continuousOn_carrier
    have hT := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) y₀).continuousOn_tangentMapWithin
      (by simp) hto.uniqueMDiffOn
    let Φ : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        ℝ × TangentBundle (𝓡 n) M := fun p =>
      (p.1, tangentMapWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm e.target
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).symm p.2))
    have hΦ : ContinuousOn Φ (Icc lo hi ×ˢ (e.target ×ˢ univ)) :=
      continuous_fst.continuousOn.prodMk (hT.comp
        ((tangentBundleModelSpaceHomeomorph _).symm.continuous.comp continuous_snd).continuousOn
        fun p hp => hp.2.1)
    refine (hq.comp hΦ fun p hp => ⟨hp.1, mem_univ _⟩).congr fun p hp => ?_
    change Q p = (g p.1).inner (e.symm p.2.1)
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm e.target p.2.1 p.2.2)
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm e.target p.2.1 p.2.2)
    rw [mfderivWithin_of_isOpen hto hp.2.1]
  -- homogeneity and positivity
  have hhom : ∀ (s : ℝ) (x' v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      Q (s, x', c • v) = c * c * Q (s, x', v) := by
    intro s x' v c
    have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm x' (c • v) =
        c • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm x' v :=
      ContinuousLinearMap.map_smul _ c v
    change (g s).inner (e.symm x') (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm x'
      (c • v)) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm x' (c • v)) = _
    rw [h1]
    simp [Q, mul_assoc]
  have hpos : ∀ (s : ℝ) (x' v : EuclideanSpace ℝ (Fin n)), x' ∈ e.target → v ≠ 0 →
      0 < Q (s, x', v) := by
    intro s x' v hx' hv
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := y₀) hx'
    rw [hrange, mfderivWithin_univ] at hinv
    obtain ⟨Mq, hMq⟩ := hinv
    have hne : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) e.symm x' v ≠ 0 := by
      rw [← hMq]
      exact fun h0 => hv (Mq.map_eq_zero_iff.1 h0)
    exact (g s).pos _ _ hne
  have hQ0 : ∀ (s : ℝ) (x' : EuclideanSpace ℝ (Fin n)), Q (s, x', 0) = 0 := by
    intro s x'
    have := hhom s x' 0 0
    simpa using this
  -- compactness
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open hto hKt
  set P := Icc lo hi ×ˢ (cthickening r K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) with hPdef
  have hPc : IsCompact P :=
    isCompact_Icc.prod (hK.cthickening.prod (isCompact_sphere _ _))
  have hPsub : P ⊆ Icc lo hi ×ˢ (e.target ×ˢ univ) := fun p hp =>
    ⟨hp.1, hrK hp.2.1, mem_univ _⟩
  have hQP : ContinuousOn Q P := hQ.mono hPsub
  -- the reduction to unit vectors
  have hunit : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        ∀ s x', Q (s, x', v) = ‖v‖ * ‖v‖ * Q (s, x', ‖v‖⁻¹ • v) := by
    intro v hv
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨by simp [norm_smul, hn], fun s x' => ?_⟩
    rw [← hhom, smul_inv_smul₀ hn]
  by_cases hPne : P.Nonempty
  swap
  · refine ⟨r, hr, fun x hx s hs x' _ s' _ _ v => ?_⟩
    by_cases hv : v = 0
    · rw [hv]
      change Q (s', x', 0) ≤ (1 + θ) ^ 2 * Q (s, x, 0)
      rw [hQ0, hQ0, mul_zero]
    · exact (hPne ⟨(s, x, ‖v‖⁻¹ • v), hs, self_subset_cthickening K hx, (hunit v hv).1⟩).elim
  obtain ⟨p₀, hp₀, hmin⟩ := hPc.exists_isMinOn hPne hQP
  have hp₀v : p₀.2.2 ≠ 0 := by
    intro h0
    have h1 := mem_sphere_zero_iff_norm.1 hp₀.2.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hlam : 0 < Q p₀ := hpos _ _ _ (hrK hp₀.2.1) hp₀v
  have ht : 0 < (1 + θ) ^ 2 - 1 := by nlinarith
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hPc.uniformContinuousOn_of_continuous hQP) (Q p₀ * ((1 + θ) ^ 2 - 1)) (mul_pos hlam ht)
  refine ⟨min r δ₀, lt_min hr hδ₀, fun x hx s hs x' hx' s' hs' hss' v => ?_⟩
  change Q (s', x', v) ≤ (1 + θ) ^ 2 * Q (s, x, v)
  by_cases hv : v = 0
  · rw [hv, hQ0, hQ0, mul_zero]
  obtain ⟨hu, hscale⟩ := hunit v hv
  set w := ‖v‖⁻¹ • v with hw
  have hxK : x ∈ cthickening r K := self_subset_cthickening K hx
  have hx'K : x' ∈ cthickening r K :=
    mem_cthickening_of_dist_le x' x r K hx ((mem_ball.1 hx').le.trans (min_le_left _ _))
  have ha : (s', x', w) ∈ P := ⟨hs', hx'K, hu⟩
  have hb : (s, x, w) ∈ P := ⟨hs, hxK, hu⟩
  have hdist : dist (s', x', w) (s, x, w) < δ₀ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_lt (hss'.trans_le (min_le_right _ _)) (max_lt ?_ hδ₀)
    exact (mem_ball.1 hx').trans_le (min_le_right _ _)
  have h1 := hunif _ ha _ hb hdist
  rw [Real.dist_eq] at h1
  have h2 : Q p₀ ≤ Q (s, x, w) := hmin hb
  have h3 : Q (s', x', w) ≤ (1 + θ) ^ 2 * Q (s, x, w) := by
    have := (abs_lt.1 h1).2
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]
  rw [hscale s' x', hscale s x]
  have hn : 0 ≤ ‖v‖ * ‖v‖ := mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 hn]

end ChartMetric

/-- **`SpacetimeChartLipschitzSmoothingStatement`, proved.** -/
theorem spacetimeChartLipschitzSmoothing : SpacetimeChartLipschitzSmoothingStatement.{u} :=
  spacetimeChartLipschitzSmoothing_of_gauge
    (spacetimeChartCoordinateGauge_of_children chartSegmentLipschitz chartMetricUniform)

/-- **`SpacetimeLipschitzSmoothingStatement`, proved**, from the two one-chart children. -/
theorem spacetimeLipschitzSmoothing : SpacetimeLipschitzSmoothingStatement.{u} :=
  spacetimeLipschitzSmoothing_of_children spacetimeChartLipschitzSmoothing spacetimeChartBump

end RicciFlow.Bamler.Structure
