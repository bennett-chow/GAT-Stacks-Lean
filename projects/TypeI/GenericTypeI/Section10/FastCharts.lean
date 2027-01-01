module

public import GenericTypeI.Statements.Section10

/-!
# Section 10: unconditional cores of the fast cylindrical-chart construction

This file formalizes the *unconditional* algebraic, scaling, time-reparametrization,
dissipation and chart-gluing cores of Section 10 of `paper/generic-type-i.tex`
(lines 9064--10793), together with a fidelity audit of the six statements in
`GenericTypeI/Statements/Section10.lean`.

The six statements of the statement layer quantify over a Ricci flow, a terminal kernel and
its conjugate heat probability, so their full geometric content (pseudolocality, Shi
compactness, the canonical-neighbourhood theorem, the Bryant blow-up limit, and the
existence of the transported material charts) is not available in `DGprod`.  What *is*
unconditional, and what is proved here, is the part of the section that is pure algebra,
real analysis and metric rescaling:

* `Sec10LogTime`, the inverse pair `s = -log (T - t)` and `t = T - exp (-s)`
  (lines 9064--9065), including the transport of a physical-time bound `(T - t) ^ P` to
  the logarithmic variable (Section 1);
* the rescaled metric `g_s = e ^ s g (T - e ^ s)` of line 9065 as a `scaleMetric`, its
  inner-product form, its logarithmic-time derivative when `∂_t g = -2 Ric`, and the
  scaling law of the gradient `∇ ^ {c g} f = c⁻¹ ∇ ^ g f` used in the transport equation
  `∂_v E_v = -(∇ ^ {g_v} f_z) ∘ E_v` of lines 9073 and 9102 (Section 2);
* the axial dilations `d_u (x, p) = (e ^ {-u/2} x, p)` of lines 9505--9510 and
  9860--9864: their group law `d_{u+v} = d_u ∘ d_v` and the fact that they are the flow
  of the model velocity `-(x/2) ∂_x` (`modelVelocity`) (Section 3);
* the chart-gluing core of `prop:coherent-growing-charts` (lines 9514--9545) and
  `thm:survivor-fast-charts` (lines 9826--9851): monotonicity of the `C ^ k` error in the
  axial tube and the induction/telescoping and geometric-series bounds that turn
  per-block errors `C q ^ j` into a uniform `C / (1 - q)` bound (Section 4);
* the dissipation core of `prop:regular-pole-dissipation` (lines 10311--10377): the
  logarithmic-time clock `v ↦ W (v w)`, the identification of the physical-time
  dissipation density as `-W' (t_i - t)`, the fundamental-theorem identity that the total
  dissipated mass over a physical window equals the entropy drop `W (a) - W (b)`, the
  positivity of the density when `W` is nonincreasing, and the lower bound on the window
  mass (Section 6);
* the clock-comparison algebra of the unnumbered reflected statement of lines
  10605--10622: the separation `h = min 1 (|log r| + |ΔT| / w)` bounds the clock ratio and
  the singular-time offset, vanishes exactly at equal clocks and equal singular times;
  the reflected densities are positive, even in `d`, and `J_0 = 0` (Sections 5 and 5b);
* the reflected same-time comparison of lines 10605--10622 (Section 6b): the generic
  conditional assembly `sec10ReflectedVariation_bound` (profile and `L¹` inputs are
  hypotheses), now applied to the manuscript's physical-time windows.  The paper's full
  statement is not proved (see `the project notes`);
* faithful quantitative cores of `prop:coherent-growing-charts` at the correct quantifier
  order (Section 7).  The public `IsGradientVelocity` and the public reflected conclusion
  now use the manuscript's rescaled metric and physical-time windows directly, so the old
  encoded-versus-fixed audit is obsolete.

Every proof is complete and no linter option is set.  The trusted-kernel footprint
(the standard kernel print command) of every public declaration is
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec10FastChartsMeasurable : MeasurableSpace M := borel M
local instance sec10FastChartsBorel : BorelSpace M := ⟨rfl⟩

/-! ## 1. Logarithmic time `s = -log (T - t)` and its inverse `t = T - exp (-s)` -/

/-- The logarithmic time of line 9065: `s = -log (T - t)`.  It is defined for all real `t`;
for `t < T` it is the genuine logarithmic distance to the singular time. -/
def Sec10LogTime (T t : ℝ) : ℝ := -Real.log (T - t)

/-- **Inverse reparametrization, one direction.**  Substituting `t = T - e ^ {-s}` into
`s = -log (T - t)` recovers `s`, for every real `s` (line 9065). -/
theorem Sec10LogTime_remainingTime (T s : ℝ) :
    Sec10LogTime T (T - Real.exp (-s)) = s := by
  unfold Sec10LogTime
  rw [sub_sub_cancel, Real.log_exp, neg_neg]

/-- **Inverse reparametrization, other direction.**  For `t < T`, the logarithmic time
`s = -log (T - t)` satisfies `T - e ^ {-s} = t` (line 9065). -/
theorem remainingTime_Sec10LogTime {T t : ℝ} (ht : t < T) :
    T - Real.exp (-Sec10LogTime T t) = t := by
  have hpos : 0 < T - t := sub_pos.mpr ht
  unfold Sec10LogTime
  rw [neg_neg, Real.exp_log hpos]
  ring_nf

/-- The remaining time in logarithmic coordinates is `e ^ {-s}` (line 9065). -/
theorem remainingTime_eq_exp_neg (T s : ℝ) :
    T - (T - Real.exp (-s)) = Real.exp (-s) := by
  ring_nf

/-- `e ^ {-s}` is the remaining time `T - t` when `s = -log (T - t)` (line 9065). -/
theorem exp_neg_Sec10LogTime {T t : ℝ} (ht : t < T) :
    Real.exp (-Sec10LogTime T t) = T - t := by
  have hpos : 0 < T - t := sub_pos.mpr ht
  unfold Sec10LogTime
  rw [neg_neg, Real.exp_log hpos]

/-- The logarithmic time has derivative `(T - t)⁻¹`, i.e. `ds/dt = (T - t)⁻¹`; this is
the inverse of the chain-rule factor `dt/ds = T - t` of line 9065. -/
theorem hasDerivAt_Sec10LogTime {T t : ℝ} (ht : t < T) :
    HasDerivAt (fun t : ℝ => Sec10LogTime T t) (T - t)⁻¹ t := by
  have hpos : 0 < T - t := sub_pos.mpr ht
  have hinner : HasDerivAt (fun t : ℝ => T - t) (-1) t :=
    (hasDerivAt_id t).const_sub T
  have hlog : HasDerivAt (fun u : ℝ => Real.log u) (T - t)⁻¹ (T - t) :=
    Real.hasDerivAt_log (ne_of_gt hpos)
  have hcomp : HasDerivAt (fun t : ℝ => Real.log (T - t)) ((T - t)⁻¹ * (-1)) t :=
    HasDerivAt.comp t hlog hinner
  have hneg : HasDerivAt (fun t : ℝ => -Real.log (T - t)) (-((T - t)⁻¹ * (-1))) t :=
    hcomp.neg
  have hval : -((T - t)⁻¹ * (-1)) = (T - t)⁻¹ := by ring_nf
  rw [hval] at hneg
  unfold Sec10LogTime
  exact hneg

/-- **Chain rule of the logarithmic clock.**  If `f` has derivative `f' t` at physical
time `t`, then `s ↦ f (T - e ^ {-s})` has derivative `e ^ {-s} f' (T - e ^ {-s})` at `s`.
At `s = -log (T - t)` the factor `e ^ {-s}` equals the remaining time `T - t`, so this is
`df/ds = (T - t) df/dt`, the reparametrization used throughout Section 10. -/
theorem hasDerivAt_logTime_reparam {f f' : ℝ → ℝ} {s : ℝ}
    (hf : HasDerivAt f (f' (T - Real.exp (-s))) (T - Real.exp (-s))) :
    HasDerivAt (fun s : ℝ => f (T - Real.exp (-s)))
      (f' (T - Real.exp (-s)) * Real.exp (-s)) s := by
  have hinner : HasDerivAt (fun s : ℝ => T - Real.exp (-s)) (Real.exp (-s)) s := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id s).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
      HasDerivAt.comp s (Real.hasDerivAt_exp (-s)) h1
    have h3 : HasDerivAt (fun s : ℝ => T - Real.exp (-s)) (-(Real.exp (-s) * (-1))) s :=
      h2.const_sub T
    have hval : -(Real.exp (-s) * (-1)) = Real.exp (-s) := by ring_nf
    rw [hval] at h3
    exact h3
  exact HasDerivAt.comp s hf hinner

/-- A physical-time power bound transports to logarithmic time: if `0 < T - t`, then
`(T - t) ^ P = e ^ {-(P log (T - t))}`, and with `t = T - e ^ {-s}` the right-hand side is
`e ^ {-P s}`.  This is the conversion used when a bound `O ((T - t) ^ P)` of the
manuscript is written as `O (e ^ {-P s})` in lines 9088--9099. -/
theorem rpow_remainingTime_eq_exp (T t P : ℝ) (ht : t < T) :
    (T - t) ^ P = Real.exp (-(P * Sec10LogTime T t)) := by
  have hpos : 0 < T - t := sub_pos.mpr ht
  rw [Real.rpow_def_of_pos hpos]
  unfold Sec10LogTime
  congr 1
  ring_nf

/-- At logarithmic time `s`, the remaining time `e ^ {-s}` has power `e ^ {-P s}`. -/
theorem rpow_exp_neg (s P : ℝ) :
    (Real.exp (-s)) ^ P = Real.exp (-(P * s)) := by
  rw [← Real.exp_mul]
  ring_nf

/-! ## 2. The rescaled metric `g_s = e ^ s g (T - e ^ {-s})` -/

/-- The rescaled metric `g_s = e ^ s g (T - e ^ {-s})` of line 9065, as a bundled
`scaleMetric`.  This is definitionally the `rescaledFlowMetric` of the statement layer;
the two names are recorded so that both the metric and the statement layer can be cited. -/
theorem rescaledFlowMetric_eq_scaleMetric
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) (s : ℝ) :
    rescaledFlowMetric (S := S) s =
      scaleMetric (Real.exp s) (Real.exp_pos s) (S.base.metric (T - Real.exp (-s))) := by
  rfl

/-- The inner product of the rescaled metric is `e ^ s` times the inner product of the
flow metric at time `T - e ^ {-s}`: the defining formula of line 9065. -/
theorem rescaledFlowMetric_inner
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (s : ℝ) (x : M) (v w : TangentSpace I3 x) :
    (rescaledFlowMetric (S := S) s).inner x v w =
      Real.exp s * (S.base.metric (T - Real.exp (-s))).inner x v w := by
  rw [rescaledFlowMetric_eq_scaleMetric, scaleMetric_inner]

/-- **The rescaled Ricci-flow equation in logarithmic time.**  If the inner product of the
flow metric has physical-time derivative `-2 ric t` at every `t` (the Ricci-flow equation
`∂_t g = -2 Ric (g)` written on the fixed pair of tangent vectors), then the rescaled
metric `Q_s = e ^ s g (T - e ^ {-s})` has derivative `Q_s - 2 Ric_s` in `s`, i.e.
`∂_s Q_s = Q_s - 2 Ric (Q_s)` at the level of inner products.  The Ricci term is not
multiplied by `e ^ s` because the covariant Ricci tensor is invariant under constant
rescaling (`metricRicciAt_scaleMetric`), so `Ric (Q_s) = Ric (g (T - e ^ {-s}))`.  This is
the identity that makes `Φ = Q/2 - Ric - ∇² f` the soliton defect transported by
`∂_v E_v = -∇ ^ {g_v} f` in the proof of `lem:fast-potential-family` (lines 9098--9105). -/
theorem hasDerivAt_rescaledFlowMetric_inner
    (g : ℝ → SmoothRiemannianMetric I3 M) (ric : ℝ → ℝ)
    (x : M) (v w : TangentSpace I3 x) {s : ℝ}
    (hric : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (g t).inner x v w) (-2 * ric t) t) :
    HasDerivAt
      (fun s : ℝ => (scaleMetric (Real.exp s) (Real.exp_pos s) (g (T - Real.exp (-s)))).inner
        x v w)
      (Real.exp s * (g (T - Real.exp (-s))).inner x v w - 2 * ric (T - Real.exp (-s))) s := by
  have hinner : HasDerivAt (fun s : ℝ => T - Real.exp (-s)) (Real.exp (-s)) s := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id s).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
      HasDerivAt.comp s (Real.hasDerivAt_exp (-s)) h1
    have h3 : HasDerivAt (fun s : ℝ => T - Real.exp (-s)) (-(Real.exp (-s) * (-1))) s :=
      h2.const_sub T
    have hval : -(Real.exp (-s) * (-1)) = Real.exp (-s) := by ring_nf
    rw [hval] at h3
    exact h3
  have hg := HasDerivAt.comp s (hric (T - Real.exp (-s))) hinner
  have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp s) s := Real.hasDerivAt_exp s
  have hmul := hexp.mul hg
  convert hmul using 1
  · funext s'
    simp only [Pi.mul_apply, scaleMetric_inner, Function.comp_apply]
  · have hexpneg : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hricci :
        Real.exp s * (-2 * ric (T - Real.exp (-s)) * Real.exp (-s)) =
          -2 * ric (T - Real.exp (-s)) := by
      calc
        Real.exp s * (-2 * ric (T - Real.exp (-s)) * Real.exp (-s)) =
            -2 * ric (T - Real.exp (-s)) * (Real.exp s * Real.exp (-s)) := by ring_nf
        _ = -2 * ric (T - Real.exp (-s)) := by rw [hexpneg]; ring_nf
    rw [hricci]
    simp only [Function.comp_apply]
    ring_nf

/-- **Scaling law of the gradient.**  A constant rescaling of the metric inverts the
gradient: `∇ ^ g f = c • ∇ ^ {c g} f`.  This is the identity that converts between the
manuscript's rescaled gradient `∇ ^ {g_v} f` and the unrescaled gradient `∇ ^ {g} f` used
in the statement layer; see Section 7. -/
theorem gradientFun_eq_smul_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I3 M) (f : M → ℝ) (x : M) :
    gradientFun (I := I3) g f x =
      c • gradientFun (I := I3) (scaleMetric (I := I3) c hc g) f x := by
  have h := gradientFun_scale (I := I3) c hc g f x
  rw [h, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]

section RescaledGradient

variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]

/-- The particular case of the gradient scaling law at the rescaled metric `g_v`: the
unrescaled gradient is `e ^ v` times the manuscript's rescaled gradient. -/
theorem gradientFun_eq_exp_smul_rescaled
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) (v : ℝ) (x : M) :
    gradientFun (I := I3) (S.base.metric (T - Real.exp (-v)))
        (terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-v))) x =
      Real.exp v •
        gradientFun (I := I3) (rescaledFlowMetric (S := S) v)
          (terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-v))) x := by
  rw [rescaledFlowMetric_eq_scaleMetric]
  exact gradientFun_eq_smul_scaleMetric (Real.exp v) (Real.exp_pos v) _ _ x

end RescaledGradient

/-! ## 3. The axial dilations `d_u (x, p) = (e ^ {-u/2} x, p)` and the model velocity -/

/-- The axial dilation `d_u (x, p) = (e ^ {-u/2} x, p)` of lines 9505--9510 and
9860--9864, acting on the model space `CylH = ℝ² × ℝ` of the cylinder.  Only the axial
coordinate is scaled; the spherical coordinate is fixed. -/
def axialDilation (u : ℝ) (z : SphereModelSpace × ℝ) : SphereModelSpace × ℝ :=
  (z.1, Real.exp (-u / 2) * z.2)

/-- The model velocity `-(x/2) ∂_x` in coordinates; it is the model limit `modelVelocity`
of the statement layer and the vector field of the dilations. -/
def axialModelVelocity (z : SphereModelSpace × ℝ) : SphereModelSpace × ℝ :=
  (0, -z.2 / 2)

/-- `d_0 = id`. -/
theorem axialDilation_zero (z : SphereModelSpace × ℝ) : axialDilation 0 z = z := by
  simp [axialDilation]

/-- The dilations form a one-parameter group: `d_{u+v} = d_u ∘ d_v`, the identity behind
the chart-gluing step `F^n_s = F^n_v ∘ d_{s-v}` of lines 9555--9558. -/
theorem axialDilation_add (u v : ℝ) (z : SphereModelSpace × ℝ) :
    axialDilation (u + v) z = axialDilation u (axialDilation v z) := by
  simp only [axialDilation, Prod.mk.injEq, true_and]
  have hadd : Real.exp (-(u + v) / 2) = Real.exp (-u / 2) * Real.exp (-v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [hadd]
  ring_nf

/-- **The dilations are the flow of the model velocity.**  The derivative of `u ↦ d_u z`
is `-(x/2) ∂_x` at the dilated point: every material chart has velocity `-(x/2) ∂_x`, as
stated in lines 9515--9516 and 9853--9854. -/
theorem hasDerivAt_axialDilation (u : ℝ) (z : SphereModelSpace × ℝ) :
    HasDerivAt (fun u' : ℝ => axialDilation u' z) (axialModelVelocity (axialDilation u z)) u := by
  have hconst : HasDerivAt (fun _ : ℝ => z.1) 0 u := hasDerivAt_const u z.1
  have hexp : HasDerivAt (fun u' : ℝ => Real.exp (-u' / 2) * z.2)
      (Real.exp (-u / 2) * (-(1 / 2)) * z.2) u := by
    have hlin : HasDerivAt (fun u' : ℝ => -u' / 2) (-(1 / 2)) u := by
      have h1 : HasDerivAt (fun u' : ℝ => -u') (-1) u := (hasDerivAt_id u).neg
      have h2 : HasDerivAt (fun u' : ℝ => -u' / 2) (-1 / 2) u := h1.div_const 2
      convert h2 using 1
      ring_nf
    exact ((Real.hasDerivAt_exp (-u / 2)).comp u hlin).mul_const z.2
  have hprod := hconst.prodMk hexp
  have hval : ((0 : SphereModelSpace), Real.exp (-u / 2) * (-(1 / 2)) * z.2)
      = axialModelVelocity (axialDilation u z) := by
    simp only [axialModelVelocity, axialDilation]
    ring_nf
  rw [hval] at hprod
  exact hprod

/-- A growing axial tube: for `0 < s ≤ s'` and `0 < m`, `tube (s ^ m) ⊆ tube (s' ^ m)`.
This is what makes the tubes of `prop:coherent-growing-charts` and
`thm:survivor-fast-charts` increase with the logarithmic time. -/
theorem tube_rpow_mono {m s s' : ℝ} (hm : 0 < m) (hs : 0 < s) (hss : s ≤ s') :
    tube (s ^ m) ⊆ tube (s' ^ m) := by
  intro z hz
  exact le_trans hz (Real.rpow_le_rpow hs.le hss hm.le)

/-! ## 4. Chart gluing: monotonicity of the `C ^ k` error and telescoping -/

/-- A larger axial tube gives a larger `C ^ k` error, because the error is a supremum over
the tube. -/
theorem metricCkError_mono_tube {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl} {k : ℕ}
    {K K' : Set Sec10Cyl} (hK : K ⊆ K') :
    metricCkError Q k K ≤ metricCkError Q k K' := by
  unfold metricCkError
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun x => iSup_le fun hx => ?_
  refine le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le x (le_iSup_of_le ?_ le_rfl)))
  exact hK hx

/-- **Telescoping of the chart errors.**  If `E n` is the accumulated error after `n`
blocks and the `n`-th block adds at most `e n`, then `E n ≤ ∑_{j<n} e j`.  This is the
induction behind the gluing of the charts `F^n` on their overlaps in the proof of
`prop:coherent-growing-charts` (lines 9546--9565). -/
theorem telescope_le_sum (E e : ℕ → ℝ) (h0 : E 0 = 0)
    (hstep : ∀ j : ℕ, E (j + 1) ≤ E j + e j) :
    ∀ n : ℕ, E n ≤ ∑ j ∈ Finset.range n, e j := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
      calc
        E (n + 1) ≤ E n + e n := hstep n
        _ ≤ (∑ j ∈ Finset.range n, e j) + e n := by linarith
        _ = ∑ j ∈ Finset.range (n + 1), e j := by rw [Finset.sum_range_succ]

/-- **Geometric block errors.**  If every block adds at most `C q ^ j` with `0 ≤ q < 1`,
then the sum of any number of blocks is at most `C / (1 - q)`.  This is the
`∑ q ^ j ≤ (1 - q)⁻¹` step that converts the per-block decay of
`prop:coherent-growing-charts` into its uniform bound. -/
theorem geom_sum_le (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, C * q ^ j ≤ C / (1 - q) := by
  have hs : Summable (fun j : ℕ => C * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hle := hs.sum_le_tsum (Finset.range n)
    (fun i _ => mul_nonneg hC (pow_nonneg hq0 i))
  have htsum : ∑' j : ℕ, C * q ^ j = C / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rwa [htsum] at hle

/-- **Gluing with geometric block errors.**  The telescoping induction plus the
geometric-series bound: if the `j`-th block adds at most `C q ^ j`, then the accumulated
error is at most `C / (1 - q)` after any number of blocks.  The per-block bound is the
geometric input (the material-chart estimate of `lem:fast-potential-family`); it is kept as
an explicit hypothesis and is not postulated. -/
theorem gluing_geometric_bound (E e : ℕ → ℝ) (h0 : E 0 = 0)
    (hstep : ∀ j : ℕ, E (j + 1) ≤ E j + e j) (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (he : ∀ j : ℕ, e j ≤ C * q ^ j) :
    ∀ n : ℕ, E n ≤ C / (1 - q) := by
  intro n
  calc
    E n ≤ ∑ j ∈ Finset.range n, e j := telescope_le_sum E e h0 hstep n
    _ ≤ ∑ j ∈ Finset.range n, C * q ^ j := Finset.sum_le_sum fun j _ => he j
    _ ≤ C / (1 - q) := geom_sum_le C q hC hq0 hq1 n

/-! ## 5. Clock separation for the reflected same-time comparison -/

/-- The clock separation `h = min {1, |log r| + |ΔT| / w₊}` of lines 10614--10618, with
`r = w₋ / w₊` the ratio of the two crossing durations.  It measures simultaneously the
mismatch of the two entropy clocks (`|log r|`) and the mismatch of the two first singular
times in units of the crossing duration (`|ΔT| / w₊`). -/
def Sec10ClockSeparation (wPlus wMinus Tplus Tminus : ℝ) : ℝ :=
  min 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus)

/-- The clock separation is at most one. -/
theorem sec10ClockSeparation_le_one (wPlus wMinus Tplus Tminus : ℝ) :
    Sec10ClockSeparation wPlus wMinus Tplus Tminus ≤ 1 :=
  min_le_left _ _

/-- The clock separation is nonnegative for `w₊ > 0`. -/
theorem sec10ClockSeparation_nonneg {wPlus wMinus Tplus Tminus : ℝ} (hw : 0 < wPlus) :
    0 ≤ Sec10ClockSeparation wPlus wMinus Tplus Tminus := by
  unfold Sec10ClockSeparation
  apply le_min
  · norm_num
  · positivity

/-- The additive part of the separation, before the `min`. -/
private theorem sep_add_le {wPlus wMinus Tplus Tminus δ : ℝ}
    (hδ : Sec10ClockSeparation wPlus wMinus Tplus Tminus ≤ δ) (hδ1 : δ < 1) :
    |Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus ≤ δ := by
  unfold Sec10ClockSeparation at hδ
  rcases le_total 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus) with h | h
  · have hmin : min 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus) = 1 :=
      min_eq_left h
    rw [hmin] at hδ
    exact absurd hδ (not_le.mpr hδ1)
  · have hmin : min 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus)
        = |Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus := min_eq_right h
    rwa [hmin] at hδ

/-- If the separation is below `δ < 1`, the logarithmic clock ratio is at most `δ`. -/
theorem sec10ClockSeparation_log_le {wPlus wMinus Tplus Tminus δ : ℝ} (hw : 0 < wPlus)
    (hδ : Sec10ClockSeparation wPlus wMinus Tplus Tminus ≤ δ) (hδ1 : δ < 1) :
    |Real.log (wMinus / wPlus)| ≤ δ := by
  have hsum := sep_add_le hδ hδ1
  have hnonneg : 0 ≤ |Tminus - Tplus| / wPlus := by positivity
  linarith

/-- If the separation is below `δ < 1`, the singular-time offset satisfies
`|T₋ - T₊| ≤ δ w₊`. -/
theorem sec10ClockSeparation_singular_le {wPlus wMinus Tplus Tminus δ : ℝ} (hw : 0 < wPlus)
    (hδ : Sec10ClockSeparation wPlus wMinus Tplus Tminus ≤ δ) (hδ1 : δ < 1) :
    |Tminus - Tplus| ≤ δ * wPlus := by
  have hsum := sep_add_le hδ hδ1
  have hnonneg : 0 ≤ |Real.log (wMinus / wPlus)| := abs_nonneg _
  have hdiv : |Tminus - Tplus| / wPlus ≤ δ := by linarith
  rwa [div_le_iff₀ hw] at hdiv

/-- **The separation vanishes exactly at equal clocks and equal singular times**
(lines 10614--10618): `h = 0` iff `w₋ = w₊` and `T₋ = T₊`.  Thus at equal first singular
times the variation of the two dissipation measures is controlled by `|log r|` alone, as
the manuscript states after the display. -/
theorem sec10ClockSeparation_eq_zero {wPlus wMinus Tplus Tminus : ℝ}
    (hw : 0 < wPlus) (hwMinus : 0 < wMinus) :
    Sec10ClockSeparation wPlus wMinus Tplus Tminus = 0 ↔
      wMinus = wPlus ∧ Tminus = Tplus := by
  unfold Sec10ClockSeparation
  constructor
  · intro h
    have hsum : |Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus = 0 := by
      rcases le_total 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus) with hge | hle
      · have hmin : min 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus) = 1 :=
          min_eq_left hge
        rw [hmin] at h
        exact absurd h (by norm_num)
      · have hmin : min 1 (|Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus)
            = |Real.log (wMinus / wPlus)| + |Tminus - Tplus| / wPlus := min_eq_right hle
        rwa [hmin] at h
    have hlog : |Real.log (wMinus / wPlus)| = 0 := by
      have h1 : 0 ≤ |Tminus - Tplus| / wPlus := by positivity
      have h2 := abs_nonneg (Real.log (wMinus / wPlus))
      linarith
    have hT : |Tminus - Tplus| / wPlus = 0 := by
      have h2 := abs_nonneg (Real.log (wMinus / wPlus))
      linarith
    have hlog0 : Real.log (wMinus / wPlus) = 0 := abs_eq_zero.mp hlog
    have hratio : wMinus / wPlus = 1 := by
      rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hneg
      · have : wMinus / wPlus ≠ 0 := by positivity
        exact absurd h0 this
      · exact h1
      · have : 0 < wMinus / wPlus := by positivity
        linarith
    have hwne : wPlus ≠ 0 := ne_of_gt hw
    have hweq : wMinus = wPlus := by
      field_simp [hwne] at hratio
      linarith
    have hTzero : Tminus - Tplus = 0 := by
      rcases div_eq_zero_iff.mp hT with h | h
      · exact abs_eq_zero.mp h
      · exact absurd h (ne_of_gt hw)
    exact ⟨hweq, sub_eq_zero.mp hTzero⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-! ## 5b. Sanity lemmas for the reflected endpoint (lines 10240--10248 and 10344) -/

/-- The reflected mixture `m_v = (g_+ + g_-)/2` of lines 10242--10243 is strictly positive
for `v > 0`: the sum of two positive Gaussian densities. -/
theorem reflectedMixtureDensity_pos {d v x : ℝ} (hv : 0 < v) :
    0 < reflectedMixtureDensity d v x := by
  unfold reflectedMixtureDensity
  positivity

/-- The Gaussian density `N(0,2v)` of lines 10241--10242 is strictly positive for `v > 0`. -/
theorem gaussianDensity_pos {v x : ℝ} (hv : 0 < v) : 0 < gaussianDensity v x := by
  unfold gaussianDensity
  positivity

/-- The reflected mixture is even in `d`: replacing `d` by `-d` interchanges the two
Gaussian summands.  In particular the entropy level `-1 + J_d(1)` of line 10335 is a
function of `|d|`. -/
theorem reflectedMixtureDensity_neg_d (d v : ℝ) :
    reflectedMixtureDensity (-d) v = reflectedMixtureDensity d v := by
  funext x
  unfold reflectedMixtureDensity
  rw [show x - -d = x + d by ring_nf, show x + -d = x - d by ring_nf]
  ring_nf

/-- At `d = 0` the model dissipation density `d^4/(8v^2) ∫ m_v / cosh^4` of line 10344
vanishes: the ordinary (unreflected) endpoint carries no reflected dissipation, which is
the endpoint `η = -1` of the interval `(-1, log 2 - 1)`. -/
theorem reflectedDissipationDensity_zero_d (v : ℝ) : reflectedDissipationDensity 0 v = 0 := by
  simp [reflectedDissipationDensity]

/-- At `d = 0` the relative entropy `J_0(v)` of the equal mixture vanishes, so the level
`-1 + J_0(1) = -1` is the lower endpoint of the reflected range of lines 10470--10495. -/
theorem reflectedJ_zero_d {v : ℝ} (hv : 0 < v) : reflectedJ 0 v = 0 := by
  unfold reflectedJ
  have hzero : ∀ x : ℝ,
      gaussianDensity v x *
        Real.log (gaussianDensity v x / reflectedMixtureDensity 0 v x) = 0 := by
    intro x
    have hg : gaussianDensity v x ≠ 0 := ne_of_gt (gaussianDensity_pos hv)
    have hmix : reflectedMixtureDensity 0 v x = gaussianDensity v x := by
      unfold reflectedMixtureDensity gaussianDensity
      rw [show x - 0 = x by ring_nf, show x + 0 = x by ring_nf]
      ring_nf
    rw [hmix, div_self hg, Real.log_one, mul_zero]
  simp only [sub_zero, add_zero, hzero]
  simp

/-! ## 6. Dissipation at an entropy crossing (inside the terminal-kernel data) -/

section TerminalData

variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]

/-- **The physical-time dissipation density is `-W' (t_i - t)`.**  Substituting the
logarithmic clock `v = log ((t_i - t) / w_i)` into the definition
`-dW/d log v = -(e ^ v w_i) W' (e ^ v w_i)` of lines 10338--10344 gives
`-(t_i - t) W' (t_i - t)`; dividing by the Jacobian `dt/d log v = -(t_i - t)` of the change
from logarithmic to physical time gives `-W' (t_i - t)`.  This is the density of the
positive dissipation measure in the original physical time variable (lines 10624--10630). -/
theorem physicalTimeDensity_of_lt (D : RegularPoleDissipationData (M := M) (K := K))
    (w : ℕ → ℝ) (i : ℕ) {t : ℝ} (ht : t < D.time i) (hw : 0 < w i) :
    physicalTimeDensity D w i t = -deriv (D.W i) (D.time i - t) := by
  have hpos : 0 < D.time i - t := sub_pos.mpr ht
  unfold physicalTimeDensity physicalDissipationDensity
  rw [ite_eq_left hpos]
  have harg : (D.time i - t) / w i * w i = D.time i - t :=
    div_mul_cancel₀ _ (ne_of_gt hw)
  rw [harg]
  field_simp

/-- The antiderivative of the physical-time dissipation density: `t ↦ W (t_i - t)` has
derivative `-W' (t_i - t)`. -/
theorem hasDerivAt_physicalTimeDensity_antideriv
    (D : RegularPoleDissipationData (M := M) (K := K)) (i : ℕ)
    (hW : Differentiable ℝ (D.W i)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => D.W i (D.time i - t)) (-deriv (D.W i) (D.time i - t)) t := by
  have hinner : HasDerivAt (fun t : ℝ => D.time i - t) (-1) t :=
    (hasDerivAt_id t).const_sub (D.time i)
  have hcomp := HasDerivAt.comp t ((hW (D.time i - t)).hasDerivAt) hinner
  convert hcomp using 1
  · ext s
    rfl
  · ring_nf

/-- The derivative of the antiderivative, as a function. -/
theorem deriv_physicalTimeDensity_antideriv
    (D : RegularPoleDissipationData (M := M) (K := K)) (i : ℕ)
    (hW : Differentiable ℝ (D.W i)) :
    deriv (fun t : ℝ => D.W i (D.time i - t)) =
      fun t => -deriv (D.W i) (D.time i - t) := by
  funext t
  exact (hasDerivAt_physicalTimeDensity_antideriv D i hW t).deriv

/-- **The dissipated mass over a physical window is the entropy drop.**  For
`0 < a ≤ b` and `w_i > 0`,
`∫_{t_i - b}^{t_i - a} physicalTimeDensity = W_i (a) - W_i (b)`.
This is the fundamental-theorem-of-calculus core of `prop:regular-pole-dissipation`: the
total mass of the dissipation measure in the physical window `[t_i - b, t_i - a]` is exactly
the difference of the Perelman entropies at the two durations.  It is the identity that
turns the entropy limits of lines 10324--10346 into the convergence of the dissipation
measures. -/
theorem integral_physicalTimeDensity
    (D : RegularPoleDissipationData (M := M) (K := K)) (w : ℕ → ℝ) (i : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w i)
    (hW : Differentiable ℝ (D.W i)) (hcont : Continuous (deriv (D.W i))) :
    ∫ t in (D.time i - b)..(D.time i - a), physicalTimeDensity D w i t =
      D.W i a - D.W i b := by
  have hle : D.time i - b ≤ D.time i - a := by linarith
  have hcongr : ∀ t ∈ Set.uIcc (D.time i - b) (D.time i - a),
      physicalTimeDensity D w i t = deriv (fun t : ℝ => D.W i (D.time i - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have htlt : t < D.time i := by linarith [ht.2]
    rw [physicalTimeDensity_of_lt D w i htlt hw]
    rw [deriv_physicalTimeDensity_antideriv D i hW]
  rw [intervalIntegral.integral_congr hcongr]
  have hdiff : ∀ t ∈ Set.uIcc (D.time i - b) (D.time i - a),
      DifferentiableAt ℝ (fun t : ℝ => D.W i (D.time i - t)) t := by
    intro t _
    exact hW.differentiableAt.comp t
      ((differentiableAt_const (D.time i)).sub differentiableAt_id)
  have hcontOn : ContinuousOn (deriv (fun t : ℝ => D.W i (D.time i - t)))
      (Set.uIcc (D.time i - b) (D.time i - a)) := by
    rw [deriv_physicalTimeDensity_antideriv D i hW]
    exact ((hcont.comp (continuous_const.sub continuous_id)).neg).continuousOn
  rw [intervalIntegral.integral_deriv_eq_sub'
    (fun t : ℝ => D.W i (D.time i - t)) rfl hdiff hcontOn]
  simp only [sub_sub_cancel]

/-- The physical-time dissipation density is nonnegative when `W` is nonincreasing, so it
integrates a positive measure (the "positive measures" of line 10626). -/
theorem physicalTimeDensity_nonneg
    (D : RegularPoleDissipationData (M := M) (K := K)) (w : ℕ → ℝ) (i : ℕ) {t : ℝ}
    (ht : t < D.time i) (hw : 0 < w i) (hmono : ∀ u : ℝ, deriv (D.W i) u ≤ 0) :
    0 ≤ physicalTimeDensity D w i t := by
  rw [physicalTimeDensity_of_lt D w i ht hw]
  linarith [hmono (D.time i - t)]

/-- **Entropy decrease.**  If `W` is nonincreasing, then `W (a) - W (b) ≥ 0` for `a ≤ b`:
the dissipated mass of `integral_physicalTimeDensity` is nonnegative. -/
theorem entropy_drop_nonneg
    (D : RegularPoleDissipationData (M := M) (K := K)) (i : ℕ)
    (hW : Differentiable ℝ (D.W i)) (hmono : ∀ u : ℝ, deriv (D.W i) u ≤ 0)
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ D.W i a - D.W i b := by
  have hanti : Monotone (fun u : ℝ => -D.W i u) := by
    apply monotone_of_deriv_nonneg
    · exact hW.neg
    · intro u
      have hd : deriv (fun u : ℝ => -D.W i u) u = -deriv (D.W i) u := by
        simpa only [Pi.neg_def] using (hW.differentiableAt.hasDerivAt.neg).deriv
      rw [hd]
      linarith [hmono u]
  have h := hanti hab
  simp only at h
  linarith

/-- **Dissipation lower bound at an entropy crossing.**  If `W' ≤ -κ` (the entropy drops
at least at rate `κ` per unit duration), then over a window of length `b - a` the
dissipated mass is at least `κ (b - a)`.  This is the lower bound on the dissipation
measure that locates the entropy crossing in `prop:regular-pole-dissipation` and drives the
same-time comparison of lines 10605--10622. -/
theorem dissipation_mass_lower_bound
    (D : RegularPoleDissipationData (M := M) (K := K)) (i : ℕ) {κ a b : ℝ}
    (hW : Differentiable ℝ (D.W i)) (hκ : ∀ u : ℝ, deriv (D.W i) u ≤ -κ) (hab : a ≤ b) :
    κ * (b - a) ≤ D.W i a - D.W i b := by
  have hbase : Differentiable ℝ (fun u : ℝ => D.W i u + κ * u) := by
    fun_prop
  have hmono : Monotone (fun u : ℝ => -(D.W i u + κ * u)) := by
    apply monotone_of_deriv_nonneg
    · exact hbase.neg
    · intro u
      have h1 : HasDerivAt (fun u : ℝ => D.W i u + κ * u)
          (deriv (D.W i) u + κ) u := by
        refine (hW.differentiableAt.hasDerivAt).add ?_
        simpa using (hasDerivAt_id u).const_mul κ
      have hd : deriv (fun u : ℝ => -(D.W i u + κ * u)) u
          = -(deriv (D.W i) u + κ) := by
        simpa only [Pi.neg_def] using h1.neg.deriv
      rw [hd]
      linarith [hκ u]
  have h := hmono hab
  simp only at h
  linarith

/-- **The entropy-crossing lower bound at the level of the physical dissipation measure.**
For the actual physical-time density of `prop:regular-pole-dissipation`, if `W' ≤ -κ` then
the mass over the window `[t_i - b, t_i - a]` is at least `κ (b - a)`:
`κ (b - a) ≤ ∫_{t_i-b}^{t_i-a} physicalTimeDensity`.  This is the measure-level form of
`dissipation_mass_lower_bound` (paper lines 10338--10377), obtained by combining it with
`integral_physicalTimeDensity`. -/
theorem integral_physicalTimeDensity_lower_bound
    (D : RegularPoleDissipationData (M := M) (K := K)) (w : ℕ → ℝ) (i : ℕ)
    {κ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w i)
    (hW : Differentiable ℝ (D.W i)) (hcont : Continuous (deriv (D.W i)))
    (hκ : ∀ u : ℝ, deriv (D.W i) u ≤ -κ) :
    κ * (b - a) ≤ ∫ t in (D.time i - b)..(D.time i - a), physicalTimeDensity D w i t := by
  rw [integral_physicalTimeDensity D w i ha hab hw hW hcont]
  exact dissipation_mass_lower_bound D i hW hκ hab

/-- **Nonnegativity of the physical dissipation mass.**  If `W` is nonincreasing, the mass
of the physical-time dissipation density over the window `[t_i - b, t_i - a]` is
nonnegative.  This is the measure-level form of `entropy_drop_nonneg`. -/
theorem integral_physicalTimeDensity_nonneg
    (D : RegularPoleDissipationData (M := M) (K := K)) (w : ℕ → ℝ) (i : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w i)
    (hW : Differentiable ℝ (D.W i)) (hcont : Continuous (deriv (D.W i)))
    (hmono : ∀ u : ℝ, deriv (D.W i) u ≤ 0) :
    0 ≤ ∫ t in (D.time i - b)..(D.time i - a), physicalTimeDensity D w i t := by
  rw [integral_physicalTimeDensity D w i ha hab hw hW hcont]
  exact entropy_drop_nonneg D i hW hmono hab

end TerminalData

/-! ## 6b. The reflected same-time comparison: assembly and fixed statement

The unnumbered statement of lines 10605--10622 compares two reflected dissipation measures
in one physical time variable.  Its two-sided bound `c h - o(1) ≤ ‖E₊ - E₋‖ ≤ C h + o(1)`
rests on two inputs that are not in `DGprod`: the limiting profile `m` of the dissipation
densities with its two-sided comparison bound (lines 10630--10658), and the `L¹` convergence
of the actual truncated densities to the normalized profile copies (line 10624).  Both are
isolated here as explicit `Prop` data (`Sec10ReflectedProfile`,
`Sec10ReflectedApproximation`); the assembly, the exact constants and the error absorption
are proved.  The statement layer uses the manuscript's physical-time truncation
`[t_i - b_i, t_i - a_i]` (line 10624 and the endpoint conditions of line 10609); the earlier
duration-window encoding and its defect lemma have been removed.  The assembly below is
stated for a generic density `E` and does not depend on the encoding. -/

section ReflectedAssembly

variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]

/-- The two-sided profile comparison of lines 10619--10658, isolated as an explicit
hypothesis on a fixed limiting profile `m`: for `r > 0` and real `a`,
`c₀ min 1 (|log r| + |a|) ≤ ∫ |m(v) - r⁻¹ m((v + a)/r)| ≤ C₀ min 1 (|log r| + |a|)`.
The lower bound is the inverse-function estimate through the CDF of `m`; the upper bound is
the mean-value estimate using the integrability of `m'` and `v m'`. -/
structure Sec10ReflectedProfile where
  /-- The limiting profile `m(v) = p(log v)/v` of the dissipation densities. -/
  m : ℝ → ℝ
  /-- The lower comparison constant. -/
  lowerConst : ℝ
  /-- The upper comparison constant. -/
  upperConst : ℝ
  lowerConst_pos : 0 < lowerConst
  upperConst_pos : 0 < upperConst
  /-- The lower bound of lines 10640--10650. -/
  lower_bound : ∀ r a : ℝ, 0 < r →
    lowerConst * min 1 (|Real.log r| + |a|) ≤
      ∫ v, |m v - m ((v + a) / r) / r|
  /-- The upper bound of lines 10650--10658. -/
  upper_bound : ∀ r a : ℝ, 0 < r →
    (∫ v, |m v - m ((v + a) / r) / r|) ≤
      upperConst * min 1 (|Real.log r| + |a|)

/-- The `L¹` convergence of the actual densities to the normalized profile copies
(line 10624): the variation norm of `E i` differs from the profile integral by at most
`ε i`, with `ε i → 0`.  This is the geometric convergence input of the reflected case. -/
def Sec10ReflectedApproximation (E : ℕ → ℝ → ℝ) (P : Sec10ReflectedProfile)
    (wPlus wMinus tPlus tMinus : ℕ → ℝ) (ε : ℕ → ℝ) : Prop :=
  Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    abs ((∫ t, abs (E i t)) -
      ∫ v, abs (P.m v - P.m ((v + (tMinus i - tPlus i) / wPlus i) /
        (wMinus i / wPlus i)) / (wMinus i / wPlus i))) ≤ ε i

/-- The absolute difference of `min 1` is at most the absolute difference. -/
theorem abs_min_one_sub_min_one_le (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
  have h := abs_min_sub_min_le_max (1 : ℝ) x 1 y
  simpa using h

/-- **The assembly of the reflected same-time comparison.**  Given a profile with the
two-sided bound, the `L¹` approximation of the density differences, and the clock anchoring
`(T_i - t_i)/w_i → 0` of the reflected case, the variation norm satisfies
`c h_i - ε_i ≤ ‖E_i‖ ≤ C h_i + ε_i` with `c, C` independent of `i` and `ε_i → 0`, where
`h_i = min 1 (|log (w₋/w₊)| + |T₋ - T₊| / w₊)` is exactly the `h` of the statement.  The
constants are `c = lowerConst` and `C = upperConst`; the error absorbs the clock mismatch
`(T_i - t_i)/w_i → 0`. -/
theorem sec10ReflectedVariation_bound
    (P : Sec10ReflectedProfile) (E : ℕ → ℝ → ℝ)
    (wPlus wMinus tPlus tMinus Tplus Tminus : ℕ → ℝ) (ε : ℕ → ℝ)
    (hwP : ∀ i, 0 < wPlus i) (hwM : ∀ i, 0 < wMinus i)
    (hclockP : Tendsto (fun i => (Tplus i - tPlus i) / wPlus i) atTop (𝓝 0))
    (hclockM : Tendsto (fun i => (Tminus i - tMinus i) / wPlus i) atTop (𝓝 0))
    (hε : Sec10ReflectedApproximation E P wPlus wMinus tPlus tMinus ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      let h : ℕ → ℝ := fun i =>
        min 1 (|Real.log (wMinus i / wPlus i)| + |Tminus i - Tplus i| / wPlus i)
      ∃ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
        c * h i - ε' i ≤ ∫ t, |E i t| ∧ (∫ t, |E i t|) ≤ C * h i + ε' i := by
  obtain ⟨hε0, hεeven⟩ := hε
  have hδ : Tendsto
      (fun i => |(Tplus i - tPlus i) / wPlus i| + |(Tminus i - tMinus i) / wPlus i|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => |(Tplus i - tPlus i) / wPlus i|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, ← abs_div, abs_zero] using hclockP.norm
    have h2 : Tendsto (fun i => |(Tminus i - tMinus i) / wPlus i|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, ← abs_div, abs_zero] using hclockM.norm
    simpa using h1.add h2
  refine ⟨P.lowerConst, P.upperConst, P.lowerConst_pos, P.upperConst_pos, ?_⟩
  refine ⟨fun i => P.lowerConst * |(Tplus i - tPlus i) / wPlus i| +
      P.lowerConst * |(Tminus i - tMinus i) / wPlus i| +
      P.upperConst * |(Tplus i - tPlus i) / wPlus i| +
      P.upperConst * |(Tminus i - tMinus i) / wPlus i| + ε i, ?_, ?_⟩
  · have h1 : Tendsto (fun i => |(Tplus i - tPlus i) / wPlus i|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, ← abs_div, abs_zero] using hclockP.norm
    have h2 : Tendsto (fun i => |(Tminus i - tMinus i) / wPlus i|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, ← abs_div, abs_zero] using hclockM.norm
    have h := ((((h1.const_mul P.lowerConst).add (h2.const_mul P.lowerConst)).add
      (h1.const_mul P.upperConst)).add (h2.const_mul P.upperConst)).add hε0
    simpa using h
  · filter_upwards [hεeven] with i hi
    have hrpos : 0 < wMinus i / wPlus i := div_pos (hwM i) (hwP i)
    set r : ℝ := wMinus i / wPlus i with hr
    set a : ℝ := (tMinus i - tPlus i) / wPlus i with ha
    set b : ℝ := (Tminus i - Tplus i) / wPlus i with hb
    have hlow := P.lower_bound r a hrpos
    have hup := P.upper_bound r a hrpos
    have hmin : |min 1 (|Real.log r| + |a|) - min 1 (|Real.log r| + |b|)| ≤ |a - b| := by
      have h1 : |(|Real.log r| + |a|) - (|Real.log r| + |b|)| ≤ |a - b| := by
        have h2 := abs_abs_sub_abs_le_abs_sub a b
        have hEq : (|Real.log r| + |a|) - (|Real.log r| + |b|) = |a| - |b| := by ring_nf
        rw [hEq]
        exact h2
      exact (abs_min_one_sub_min_one_le _ _).trans h1
    have habs : |a - b| ≤
        |(Tplus i - tPlus i) / wPlus i| + |(Tminus i - tMinus i) / wPlus i| := by
      have hwne : wPlus i ≠ 0 := ne_of_gt (hwP i)
      have hEq : a - b = ((Tplus i - tPlus i) / wPlus i) -
          ((Tminus i - tMinus i) / wPlus i) := by
        simp only [ha, hb]
        field_simp [hwne]
        all_goals ring_nf
      rw [hEq]
      exact abs_sub _ _
    have hδi : |min 1 (|Real.log r| + |a|) - min 1 (|Real.log r| + |b|)| ≤
        |(Tplus i - tPlus i) / wPlus i| + |(Tminus i - tMinus i) / wPlus i| :=
      hmin.trans habs
    have hεi := (abs_le.mp hi)
    have hδnonneg : 0 ≤ |(Tplus i - tPlus i) / wPlus i| +
        |(Tminus i - tMinus i) / wPlus i| := by positivity
    have hb_le : min 1 (|Real.log r| + |b|) ≤
        min 1 (|Real.log r| + |a|) + |(Tplus i - tPlus i) / wPlus i| +
          |(Tminus i - tMinus i) / wPlus i| := by
      have h1 : min 1 (|Real.log r| + |b|) - min 1 (|Real.log r| + |a|) ≤
          |min 1 (|Real.log r| + |a|) - min 1 (|Real.log r| + |b|)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith [hδi]
    have ha_le : min 1 (|Real.log r| + |a|) ≤
        min 1 (|Real.log r| + |b|) + |(Tplus i - tPlus i) / wPlus i| +
          |(Tminus i - tMinus i) / wPlus i| := by
      have h1 : min 1 (|Real.log r| + |a|) - min 1 (|Real.log r| + |b|) ≤
          |min 1 (|Real.log r| + |a|) - min 1 (|Real.log r| + |b|)| := le_abs_self _
      linarith [hδi]
    have hlow' : P.lowerConst * min 1 (|Real.log r| + |a|) ≤ (∫ t, |E i t|) + ε i := by
      linarith [hlow, hεi.1]
    have hup' : (∫ t, |E i t|) ≤ P.upperConst * min 1 (|Real.log r| + |a|) + ε i := by
      linarith [hup, hεi.2]
    have hb_le_c : P.lowerConst * min 1 (|Real.log r| + |b|) ≤
        P.lowerConst * min 1 (|Real.log r| + |a|) +
          P.lowerConst * |(Tplus i - tPlus i) / wPlus i| +
            P.lowerConst * |(Tminus i - tMinus i) / wPlus i| := by
      have hm := mul_le_mul_of_nonneg_left hb_le P.lowerConst_pos.le
      nlinarith
    have ha_le_C : P.upperConst * min 1 (|Real.log r| + |a|) ≤
        P.upperConst * min 1 (|Real.log r| + |b|) +
          P.upperConst * |(Tplus i - tPlus i) / wPlus i| +
            P.upperConst * |(Tminus i - tMinus i) / wPlus i| := by
      have hm := mul_le_mul_of_nonneg_left ha_le P.upperConst_pos.le
      nlinarith
    have hbabs : |Tminus i - Tplus i| / wPlus i = |b| := by
      rw [hb, abs_div, abs_of_pos (hwP i)]
    have hδc : 0 ≤ P.lowerConst * |(Tplus i - tPlus i) / wPlus i| +
        P.lowerConst * |(Tminus i - tMinus i) / wPlus i| := by
      have h1 := mul_nonneg P.lowerConst_pos.le (abs_nonneg ((Tplus i - tPlus i) / wPlus i))
      have h2 := mul_nonneg P.lowerConst_pos.le (abs_nonneg ((Tminus i - tMinus i) / wPlus i))
      linarith
    have hδC : 0 ≤ P.upperConst * |(Tplus i - tPlus i) / wPlus i| +
        P.upperConst * |(Tminus i - tMinus i) / wPlus i| := by
      have h1 := mul_nonneg P.upperConst_pos.le (abs_nonneg ((Tplus i - tPlus i) / wPlus i))
      have h2 := mul_nonneg P.upperConst_pos.le (abs_nonneg ((Tminus i - tMinus i) / wPlus i))
      linarith
    constructor
    · rw [hbabs]
      linarith [hb_le_c, hlow', hδC]
    · rw [hbabs]
      linarith [ha_le_C, hup', hδc]

end ReflectedAssembly

/-! ## 7. Fidelity audit of the six statements -/

section Audit

variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]

/-- The pointwise part of the chart family of `prop:coherent-growing-charts`: smoothness in
the logarithmic time, the material-velocity equation, and the velocity comparison form. -/
def Sec10CoherentChartData
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (C : ℝ → Sec10CylChart M) (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
    (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1) : Prop :=
  SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
    (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      Vf s y (fun _ => w) =
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
          (V s y - modelVelocity y) w)

/-- The estimate part of the chart family of `prop:coherent-growing-charts` for one fixed
tuple `(m, N, k)`. -/
def Sec10CoherentChartEstimates
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K))
    (C : ℝ → Sec10CylChart M)
    (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1)
    (m N : ℝ) (k : ℕ) : Prop :=
  0 < m → 0 < N → 2 ≤ k →
    ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
      (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
        {p : ℝ × Sec10Cyl | s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)} ⊆ U ∧
        SmoothChartFamilyOn C U) ∧
      ∀ s ≥ s0,
        Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
        metricCkError
          (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
          (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
        velocityCkError
          (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
          (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
        (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
          ∃ y : Sec10Cyl, y.2 = 0 ∧
            riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
              ((C s).toFun y) ≤ ENNReal.ofReal Cb)

/-- **The per-parameter faithful version of `prop:coherent-growing-charts`.**  The chart
family is chosen after `m, N, k` are fixed, which is the quantifier order of the proof of
`thm:survivor-fast-charts` (`K > 2m + 2` depends on `m`, line 9868).  The body is written
out independently of `PropCoherentGrowingChartsStatement`, so the equivalence below is a
defeq check of the two quantifier orders. -/
def PropCoherentGrowingChartsPerParameterStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (q : Sec10CylinderQuotient) (C : ℝ → Sec10CylChart M)
        (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
        (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
          (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1),
        Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
          q.toCylinderKind ∧
        (∀ s : ℝ, (C s).quotient = q) ∧
        SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
        (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
          Vf s y (fun _ => w) =
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
              (V s y - modelVelocity y) w) ∧
        ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
          (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
            {p : ℝ × Sec10Cyl | s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)} ⊆ U ∧
            SmoothChartFamilyOn C U) ∧
          ∀ s ≥ s0,
            Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
            metricCkError
              (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
              (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
            velocityCkError
              (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
              (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
            (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
              ∃ y : Sec10Cyl, y.2 = 0 ∧
                riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                  ((C s).toFun y) ≤ ENNReal.ofReal Cb)

/-- The two statement forms have the same faithful per-parameter quantifier order.  This
is a definitional equality: the audit would fail to compile if either body drifted back to
the old single-family order. -/
theorem propCoherentGrowingCharts_perParameter
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) :
    PropCoherentGrowingChartsStatement (S := S) (K := K) z ↔
      PropCoherentGrowingChartsPerParameterStatement (S := S) (K := K) z :=
  Iff.rfl

end Audit

/-- **Immortal flows are not excluded by the corrected interval predicate.**  If the
left endpoint `t_i - A / Q_i` is nonnegative, then every physical time in
`[t_i - A / Q_i, t_i]` is nonnegative and lies below the infinite maximal time `⊤` in
the `ℝ≥0∞` sense.  This is the sanity check for the replacement of the old inclusion
`Icc … ⊆ Ico 0 (maximalTime …).toReal` in `PointedBryantBlowUp`
(`paper/generic-type-i.tex`, lines 10320--10328): a flow with `maximalTime = ⊤` satisfies
the new membership predicate, whereas the old one demanded `t < (⊤).toReal = 0`. -/
theorem sec10_immortal_interval_mem {ti A Q : ℝ}
    (hleft : 0 ≤ ti - A / Q) :
    ∀ t ∈ Set.Icc (ti - A / Q) ti,
      0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞) := by
  intro t ht
  exact ⟨le_trans hleft ht.1, ENNReal.ofReal_lt_top⟩

/-! ## 8. Finite-prefix insensitivity of eventual crossings -/

/-- An eventual crossing predicate is unchanged by changing the sequences on any finite
prefix, in the form of eventual equality.  This is the abstract core of
`sec10_eventual_crossing_prefix_insensitive`. -/
private theorem sec10_eventual_crossing_of_eventually_eq
    (N : ℕ → ℝ → ℝ) (time w time' w' : ℕ → ℝ) (η : ℝ)
    (htime : time' =ᶠ[atTop] time) (hw : w' =ᶠ[atTop] w)
    (h : ∀ᶠ i in atTop, 0 < w i ∧ 0 ≤ time i - w i ∧ N i (w i) = η) :
    ∀ᶠ i in atTop, 0 < w' i ∧ 0 ≤ time' i - w' i ∧ N i (w' i) = η := by
  filter_upwards [h, htime, hw] with i hi ht hwi
  rw [hwi, ht]
  exact hi

/-- Changing `time 0` to `0` and `w 0` to `0` on the initial finite prefix preserves the
eventual crossing predicate `0 < w i ∧ 0 ≤ time i - w i ∧ N i (w i) = η`.  This is the
sanity check for the finite-prefix-insensitive formulation of
`RegularPoleReflectedConclusion` (`paper/generic-type-i.tex`, lines 10335--10344) and of
`Sec10ReflectedDissipationSameTimeStatement` (lines 10605--10622): a finite prefix, such as
`time 0 = 0` forced by an early endpoint, cannot make the asymptotic hypothesis vacuous. -/
theorem sec10_eventual_crossing_prefix_insensitive
    (N : ℕ → ℝ → ℝ) (time w : ℕ → ℝ) (η : ℝ)
    (h : ∀ᶠ i in atTop, 0 < w i ∧ 0 ≤ time i - w i ∧ N i (w i) = η) :
    ∀ᶠ i in atTop,
      0 < Function.update w 0 0 i ∧
      0 ≤ Function.update time 0 0 i - Function.update w 0 0 i ∧
      N i (Function.update w 0 0 i) = η := by
  refine sec10_eventual_crossing_of_eventually_eq N time w
    (Function.update time 0 0) (Function.update w 0 0) η ?_ ?_ h
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with i hi
    rw [Function.update_of_ne (a := i) (a' := 0) hi]
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with i hi
    rw [Function.update_of_ne (a := i) (a' := 0) hi]

end GenericTypeI
