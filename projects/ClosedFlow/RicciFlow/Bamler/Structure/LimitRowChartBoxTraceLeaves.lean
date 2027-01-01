/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowChartBoxShared
import RicciFlow.Bamler.Structure.PerelmanLaplacianLocalPullProof
import RicciFlow.Bamler.Structure.Thm1569ChartSlicePotentialC2Proof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceDensityJacobianProof
import RicciFlow.Geometry.Operator.Gradient.Affine
import RicciFlow.Bamler.Structure.LimitChartJetTimeContinuity

/-! # (2b-F-box): the two trace leaves of the shared chart box (J748)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph, "Passing these properties to the
limit" (l.5612–5613), with Bamler II (arXiv:2008.09298v2) Theorem 9.31 (a).

The two leaves of J716's `limitRowTraceChartBox_of_shared` (`LimitRowChartBoxShared.lean`):

* (2b-box-c) `limitRowTraceChartSliceConv : LimitRowTraceChartSliceConvStatement E`, PROVED.
  `R + Δf` is a fixed linear combination of six Perelman brackets
  `B(τ, h) = τ(2Δh - |∇h|² + R) + h - n`, `τ ∈ {0, 1}`, `h ∈ {0·f, f, -1·f}`
  (`metricScalarAt_add_laplacian_eq_bracket`): with `Q(h) = B(1, h) - B(0, h)`,
  `R + Δf = Q(0·f) + (Q(f) - Q(-1·f))/4`. Each bracket converges by the proved (c12)
  `perelmanBracketChartC2Tendsto` (`C²` convergence of `0·fₖ`, `-1·fₖ` is that of `fₖ`), giving the
  generic `traceChartC2Tendsto`; the glue is J730's (T-2-box-c) glue verbatim with the proved (c3)
  `thm1569ChartSlicePotentialC2_of_densityLimit`.
* (2b-box-m) `LimitRowTraceRowMeasurabilityStatement`: closed here
  (`limitRowTraceRowMeasurability_of_time`) over ONE named child, (2b-box-m-t)
  `LimitRowTraceSliceTimeMeasurabilityStatement` (time measurability of the row slice integrals on
  a row containing `[T - A, T]`); the slice measurability is proved
  (`limitRowTraceSliceIntegrand_measurable`, smooth potential).

Consumers: `limitRowTraceChartBox_of_time` ((2b-F-box) over (2b-box-m-t)) and
`weakBckwdsDevSlabPotentialSelfSimilar_of_time` ((G-b) over (2b-box-m-t) and (2b-C)).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport` (only transitively, through J716's host), `Thm1569TensorStatement`,
`pointedNashBasicProperties_on_interval`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift
invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic pieces -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `C^p` convergence of `0 · Φₖ` to `0 · Φ` (the difference is `0`). -/
theorem mapCPConvergenceOn_zero_mul {K : Set V} {p : ℕ} (Φ : ℕ → V → ℝ) (Φ₀ : V → ℝ) :
    MapCPConvergenceOn K p (fun k z => 0 * Φ k z) (fun z => 0 * Φ₀ z) := by
  intro ε hε
  refine ⟨0, fun k _ r _ x _ => ?_⟩
  simp only [mapDerivNorm, zero_mul, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply,
    norm_zero]
  exact hε.le

/-- `C^p` convergence of `-1 · Φₖ` to `-1 · Φ` (the difference is negated). -/
theorem MapCPConvergenceOn.neg_one_mul {K : Set V} {p : ℕ} {Φ : ℕ → V → ℝ} {Φ₀ : V → ℝ}
    (h : MapCPConvergenceOn K p Φ Φ₀) :
    MapCPConvergenceOn K p (fun k z => -1 * Φ k z) (fun z => -1 * Φ₀ z) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have e : (fun y => -1 * Φ k y - -1 * Φ₀ y) = -(fun y => Φ k y - Φ₀ y) := by
    funext y
    simp only [Pi.neg_apply]
    ring
  have h1 := hk0 k hk r hr x hx
  simp only [mapDerivNorm] at h1 ⊢
  rw [e, iteratedFDeriv_neg_apply, norm_neg]
  exact h1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- **`R + Δf` from six Perelman brackets.** With `Q(h) = B(1, h) - B(0, h) = 2Δh - |∇h|² + R`,
`B(τ, h) = τ(2Δh - |∇h|² + R) + h - n`: `R + Δf = Q(0·f) + (Q(f) - Q(-1·f))/4`. -/
theorem metricScalarAt_add_laplacian_eq_bracket (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    metricScalarAt g x + laplacian (LeviCivita g) g f x =
      (perelmanDifferentialBracket g 1 (fun y => 0 * f y) x -
          perelmanDifferentialBracket g 0 (fun y => 0 * f y) x) +
        ((perelmanDifferentialBracket g 1 f x - perelmanDifferentialBracket g 0 f x) -
          (perelmanDifferentialBracket g 1 (fun y => -1 * f y) x -
            perelmanDifferentialBracket g 0 (fun y => -1 * f y) x)) / 4 := by
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have h0 : (fun y => 0 * f y) = fun _ : M => (0 : ℝ) := funext fun y => zero_mul _
  have hn : (fun y => -1 * f y) = fun y => (fun _ : M => (0 : ℝ)) y - f y :=
    funext fun y => by ring
  have hL0 : laplacian (LeviCivita g) g (fun y => 0 * f y) x = 0 := by
    rw [h0]
    exact laplacian_const _ g 0 x
  have hLn : laplacian (LeviCivita g) g (fun y => -1 * f y) x =
      -laplacian (LeviCivita g) g f x := by
    rw [hn, laplacian_sub_at_of_contMDiffAt _ g contMDiffAt_const hf, laplacian_const]
    ring
  have hG0 := normGradSqFun_const_mul g hmd 0
  have hGn := normGradSqFun_const_mul g hmd (-1)
  simp only [perelmanDifferentialBracket]
  rw [hL0, hLn, hG0, hGn]
  ring

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`C²` chart convergence gives convergence of `R + Δf`** (generic; same setting as the proved
(c12) `perelmanBracketChartC2Tendsto`). Six applications of (c12) and
`metricScalarAt_add_laplacian_eq_bracket` on both sides. -/
theorem traceChartC2Tendsto {d : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] [∀ k, T2Space (M k)]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ)
    (gk : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (M k)) (fk : ∀ k, M k → ℝ)
    (ψ : ∀ k, N → M k) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (U : Set N) (p : N)
    (hd : d = Module.finrank ℝ E) (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N)
    (hp : p ∈ c'.source) (hK : IsCompact K) (hKt : K ⊆ c'.target) (hKn : K ∈ 𝓝 (c' p))
    (hU : IsOpen U) (hpU : p ∈ U)
    (hψ : ∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U)
    (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f p)
    (hfk : ∀ᶠ k in atTop, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fk k) (ψ k p))
    (hg : MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 2
      (fun k => rowSliceMetricCoord (gk k) (ψ k) c') (sliceMetricCoord g c'))
    (hfc : MapCPConvergenceOn K 2 (fun k z => fk k (ψ k (c'.symm z)))
      (fun z => f (c'.symm z))) :
    Tendsto (fun k => metricScalarAt (gk k) (ψ k p) +
        laplacian (LeviCivita (gk k)) (gk k) (fk k) (ψ k p)) atTop
      (𝓝 (metricScalarAt g p + laplacian (LeviCivita g) g f p)) := by
  have hB : PerelmanBracketChartC2TendstoStatement.{u} E := perelmanBracketChartC2Tendsto
  have key : ∀ (h : N → ℝ) (hk : ∀ k, M k → ℝ), ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ h p →
      (∀ᶠ k in atTop, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (hk k) (ψ k p)) →
      MapCPConvergenceOn K 2 (fun k z => hk k (ψ k (c'.symm z))) (fun z => h (c'.symm z)) →
      Tendsto (fun k => perelmanDifferentialBracket (gk k) 1 (hk k) (ψ k p) -
          perelmanDifferentialBracket (gk k) 0 (hk k) (ψ k p)) atTop
        (𝓝 (perelmanDifferentialBracket g 1 h p - perelmanDifferentialBracket g 0 h p)) :=
    fun h hk hh hhk hc =>
      (hB g h gk hk ψ 1 c' K U p hd hc' hp hK hKt hKn hU hpU hψ hh hhk hg hc).sub
        (hB g h gk hk ψ 0 c' K U p hd hc' hp hK hKt hKn hU hpU hψ hh hhk hg hc)
  have h0 := key (fun y => 0 * f y) (fun k y => 0 * fk k y) (contMDiffAt_const.mul hf)
    (hfk.mono fun k hk => contMDiffAt_const.mul hk)
    (mapCPConvergenceOn_zero_mul (fun k z => fk k (ψ k (c'.symm z))) (fun z => f (c'.symm z)))
  have h1 := key f fk hf hfk hfc
  have hn := key (fun y => -1 * f y) (fun k y => -1 * fk k y) (contMDiffAt_const.mul hf)
    (hfk.mono fun k hk => contMDiffAt_const.mul hk) (MapCPConvergenceOn.neg_one_mul hfc)
  rw [metricScalarAt_add_laplacian_eq_bracket g hf]
  refine (h0.add ((h1.sub hn).div_const 4)).congr' ?_
  filter_upwards [hfk] with k hk
  rw [metricScalarAt_add_laplacian_eq_bracket (gk k) hk]

/-! ## (2b-box-c): the glue -/

variable (E) in
/-- **(2b-box-c) PROVED.** `LimitRowTraceChartSliceConvStatement`: J730's (T-2-box-c) glue with
`traceChartC2Tendsto` and the proved (c3) `thm1569ChartSlicePotentialC2_of_densityLimit`. -/
theorem limitRowTraceChartSliceConv : LimitRowTraceChartSliceConvStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa p
  have hP := thm1569ChartSlicePotentialC2_of_densityLimit E (thm1569ChartSliceDensityLimit E)
  -- `c(p, s) ∈ ℛ ⊆ ℛ*`
  have hreg : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ R.flow.regularPart :=
    ⟨c, hs.2, ⟨(p, ⟨s, hs.1⟩), rfl⟩⟩
  have hstar : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    ⟨hsa, limitRowRegularStar E Y Z hlim φ R C hZ a M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a (c.times_subset hs.1) hsa
        (c.slice ⟨s, hs.1⟩ p) hreg)⟩
  have hev : ∀ᶠ k in atTop, c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ D.domain k :=
    (D.exhausts _ isCompact_singleton (singleton_subset_iff.2 hstar)).mono
      fun k hk => hk (mem_singleton _)
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hdim : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs.1⟩) hstar
  -- the chart ball `K`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hp : p ∈ c'.source := mem_chart_source _ p
  set O := thm1569ChartSliceDomain D c hs.1 k₀ with hOdef
  have hO : IsOpen O := isOpen_thm1569ChartSliceDomain D c hs.1 k₀
  have hpO : p ∈ O := hk₀
  have hT : IsOpen (c'.target ∩ c'.symm ⁻¹' O) := c'.isOpen_inter_preimage_symm hO
  have hpT : c' p ∈ c'.target ∩ c'.symm ⁻¹' O :=
    ⟨c'.map_source hp, by simpa [c'.left_inv hp] using hpO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (c' p) hpT
  set K := Metric.closedBall (c' p) (r / 2) with hKdef
  have hKT : K ⊆ c'.target ∩ c'.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKt : K ⊆ c'.target := fun z hz => (hKT hz).1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 (c' p) := Metric.closedBall_mem_nhds _ (by linarith)
  have hKstar : ∀ z ∈ K,
      c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun z hz => D.domain_subset k₀ (hKT hz).2
  obtain ⟨hf, hfk, hconv⟩ :=
    hP Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc' K hKt hK hKstar
  have hmet := D.slice_metric c s hs.1 c' hc' K hKt hK hKstar 2
  have hsm : ∀ᶠ k in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) O := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (D.slice_smooth c k s hs.1).mono fun y hy => D.domain_mono hk hy
  have key := traceChartC2Tendsto (M := fun k => (Z (φ k)).M) (c.metric s)
    (fun y => thm1569Potential R.flow (Module.finrank ℝ E) x₀ (c.toSpaceTime (y, ⟨s, hs.1⟩)))
    (fun k => (Z (φ k)).S.base.metric ((Z (φ k)).T + s))
    (fun k => kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T + s)
      (Z (φ k)).T (Z (φ k)).p)
    (fun k y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) c' K O p hdim hc' hp hK
    hKt hKn hO hpO hsm (hf p hstar) (hfk.mono fun k hk => hk.contMDiffAt) hmet hconv
  simp only [limitRowTraceValue, limitChartTraceValue, sub_neg_eq_add]
  refine key.congr' ?_
  filter_upwards [hev] with k hk
  have hmap : thm1569ChartSliceMap D c hs.1 k p = D.map k (c.toSpaceTime (p, ⟨s, hs.1⟩)) := by
    unfold thm1569ChartSliceMap Set.piecewise
    exact ite_eq_left hk
  rw [hmap]

/-! ## (2b-box-m): slice measurability and the time child -/

section Measurability

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- On a row containing `[T - A, T]`, the row trace integrand at chart time `t`, `-t ∈ (0, A]`,
is measurable: `R + Δf` is smooth for the smooth potential `f`. -/
theorem limitRowTraceSliceIntegrand_measurable {Y : ℝ} (X : LimitRow.{u} E Y) {A t : ℝ}
    (hA : 0 < A) (hslab : Icc (X.T - A) X.T ⊆ X.D.carrier) (ht : -t ∈ Ioc 0 A) :
    Measurable (limitRowTraceSliceIntegrand X t) := by
  have hlt : X.T - A < X.T := sub_lt_self _ hA
  have hK := X.kernel _ _ hlt hslab
  have has : X.T - A ≤ X.T - -t := by linarith [ht.2]
  have hst : X.T - -t < X.T := by linarith [ht.1]
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (kernelPotential X.S.base.metric X.K (X.T - -t) X.T X.p) :=
    kernelPotential_contMDiff hK has hst le_rfl X.p
  have hc : Continuous (limitRowTraceValue X (-t)) :=
    ((metricScalar_smooth _).add (contMDiff_laplacian_leviCivita _ hf)).continuous
  unfold limitRowTraceSliceIntegrand
  exact (continuous_const.mul ((hc.sub continuous_const).pow 2)).measurable.ennreal_ofReal

variable (E) in
/-- **(2b-box-m-t) Time measurability of the row trace slice integrals.** On a limit row containing
`[T - A, T]` (`0 < A`), for `-A ≤ a < b < 0` the slice integrals
`t ↦ ∫ τ(R + Δf - n/2τ)² dν_{T + t}`, `τ = -t`, are a.e.-measurable on `(a, b)`.

*Why true.* On `[T - A, T)` the row is a smooth Ricci flow and the conjugate kernel
`K(p, T; ·, ·)` is smooth and positive, so `f = kernelPotential` and hence the integrand are
jointly smooth in `(t, x)` for `t ∈ (a, b)` (`T + b < T`), and `dν_{T + t} = K dg_{T + t}` with a
jointly smooth density against the smooth volume forms. Writing `dg_{T + t} = J_t dg_{T + a}` with a
jointly continuous Jacobian `J`, the slice integral is `∫ F(t, x) dg_{T + a}(x)` for a jointly
measurable `F ≥ 0`, measurable in `t` by Tonelli (`Measurable.lintegral_prod_right'`).
No derivative identity (as J730's `-(d𝒲/dτ)` for the tensor) is known for the trace square.
*Model:* Gaussian row: integrand `0`, integral `0`. *Size:* 80–150 (joint smoothness of
`R + Δf` as `frameDefectTensor_normSq_contMDiffOn`, plus the Jacobian/Tonelli step). -/
def LimitRowTraceSliceTimeMeasurabilityStatement : Prop :=
  ∀ (Y : ℝ) (X : LimitRow.{u} E Y) (A a b : ℝ), 0 < A → Icc (X.T - A) X.T ⊆ X.D.carrier →
    -A ≤ a → a < b → b < 0 →
    AEMeasurable (fun t => ∫⁻ x, limitRowTraceSliceIntegrand X t x ∂limitRowSliceMeasure X t)
      (volume.restrict (Ioo a b))

/-- **(2b-box-m) over (2b-box-m-t).** Eventually the row contains `[T - 2|a|, T]`
(`thm1569_eventually_slab`); there the slice integrands are measurable
(`limitRowTraceSliceIntegrand_measurable`) and (2b-box-m-t) gives the time measurability. -/
theorem limitRowTraceRowMeasurability_of_time
    (htime : LimitRowTraceSliceTimeMeasurabilityStatement.{u} E) :
    LimitRowTraceRowMeasurabilityStatement.{u} E := by
  intro _ Y X hX a b hab hb0
  have hA : 0 < 2 * -a := by linarith
  filter_upwards [thm1569_eventually_slab hX hA] with k hslab
  have hτ : ∀ t ∈ Ioo a b, -t ∈ Ioc 0 (2 * -a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨fun t ht => limitRowTraceSliceIntegrand_measurable (X k) hA hslab (hτ t ht),
    htime Y (X k) (2 * -a) a b hA hslab (by linarith) hab hb0⟩

end Measurability

/-! ## Consumers -/

/-- **(2b-F-box) `LimitRowTraceChartBoxStatement` over (2b-box-m-t) alone.** -/
theorem limitRowTraceChartBox_of_time
    (htime : LimitRowTraceSliceTimeMeasurabilityStatement.{u} E) :
    LimitRowTraceChartBoxStatement.{u} E :=
  limitRowTraceChartBox_of_shared (limitRowTraceChartSliceConv E)
    (limitRowTraceRowMeasurability_of_time htime)

/-- **(G-b) `WeakBckwdsDevSlabPotentialSelfSimilarStatement` over (2b-box-m-t) alone**
(hDevWA side; no CSR): J716's `weakBckwdsDevSlabPotentialSelfSimilar_of_sharedBox` with the proved
(2b-box-c) and (2b-C) `limitChartTraceTimeContinuity` (J718). -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_time
    (htime : LimitRowTraceSliceTimeMeasurabilityStatement.{u} E) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_sharedBox (limitRowTraceChartSliceConv E)
    (limitRowTraceRowMeasurability_of_time htime) limitChartTraceTimeContinuity

end RicciFlow.Bamler.Structure
