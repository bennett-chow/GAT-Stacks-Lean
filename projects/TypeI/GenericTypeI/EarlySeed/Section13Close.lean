module

public import GenericTypeI.Statements.Section13
public import GenericTypeI.EarlySeed.AcUniformStart
public import GenericTypeI.EarlySeed.UnitParabolicEnergy

/-!
# Section 13: decoupled closure of the early-seed results

This file assembles the three Section 13 headline statements from the repaired
statement layer and explicitly named analytic inputs.  It is a logical closure:
the geometric and analytic bridges that are not yet formalized are `def ... : Prop`
hypotheses, never axioms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}

local instance sec13CloseMeasurableSpace : MeasurableSpace M := borel M
local instance sec13CloseBorelSpace : BorelSpace M := ⟨rfl⟩

/-! ## Linear response data and uniform response estimates -/

/-- The output of the linear part of `prop:proper-early-seed` (paper lines
13287--13325, Steps 1--4): the two response functionals `𝓣`, `Λ`, the reflected
`dx²` coefficient `c`, their algebraic and continuity properties, the gauge
vanishing, and the divergence-free variation of positive `Λ`-response.

This structure is deliberately *not* the whole proposition: it contains no chart
family and none of the asymptotic or uniform estimates.  Those are separate
inputs (`Sec13ResponseLimits`). -/
structure Sec13LinearResponse
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T3Space M]
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) where
  Tfun : InitialTensor M → ℝ
  Lfun : InitialTensor M → ℝ
  cfun : InitialTensor M → ℝ
  T_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Tfun (a • h + b • k) = a * Tfun h + b * Tfun k
  L_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Lfun (a • h + b • k) = a * Lfun h + b * Lfun k
  c_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    cfun (a • h + b • k) = a * cfun h + b * cfun k
  T_continuous : IsContinuousInitialFunctional (S.base.metric 0) Tfun
  L_continuous : IsContinuousInitialFunctional (S.base.metric 0) Lfun
  c_continuous : IsContinuousInitialFunctional (S.base.metric 0) cfun
  T_time : Tfun (metricAsTensor (S.base.metric 0)) = T
  T_translation : Tfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 1
  L_time : Lfun (metricAsTensor (S.base.metric 0)) = 0
  L_translation : Lfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 0
  T_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3) (S.base.metric 0) Y x u w) →
    Tfun hY = 0
  L_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3) (S.base.metric 0) Y x u w) →
    Lfun hY = 0
  T_l2_rep : ∃ (AT : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), AT x (vec2 u w) = AT x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) AT = 0 ∧
    ∀ (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (x : M) (u w : TangentSpace I3 x), h x (vec2 u w) = h x (vec2 w u)) →
        Tfun (fun x => h x) =
          initialL2Inner (S.base.metric 0) (fun x => AT x) (fun x => h x)
  L_l2_rep : ∃ (AL : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), AL x (vec2 u w) = AL x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) AL = 0 ∧
    ∀ (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (x : M) (u w : TangentSpace I3 x), h x (vec2 u w) = h x (vec2 w u)) →
        Lfun (fun x => h x) =
          initialL2Inner (S.base.metric 0) (fun x => AL x) (fun x => h x)
  exists_shape : ∃ (vField : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), vField x (vec2 u w) = vField x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) vField = 0 ∧
    Tfun (fun x => vField x) = 0 ∧ 0 < Lfun (fun x => vField x)
  tangent : Sec10CylinderQuotient

/-- The asymptotic and uniform estimates of `prop:proper-early-seed` for a fixed chart
family and cutoff (paper lines 13298--13325, Steps 2, 5 and 6).  These are the
linearized response limits, the strong normalized tensor limit with rate `ω₁` from the
common onset, and the unit-interval `L²(V)` bound. -/
structure Sec13ResponseLimits
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (R : Sec13LinearResponse (M := M) (S := S))
    (q : Sec10CylinderQuotient)
    (C : EarlySeedCharts (S := S)) where
  timeCoeff_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ => Real.exp (-s) * earlySeedTimeCoeff (S := S) C W s) atTop
      (𝓝 (R.Tfun v))
  shapeCoeff_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) *
        earlySeedShapeCoeff (S := S) q C W s) atTop (𝓝 (R.Lfun v))
  cCoeff_tendsto : q = .reflected →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ =>
        Real.exp (-(earlyLambda q) * s) *
          earlySeedCCoeff (earlySeedV
            (scaledChartMetric (C.chart s)
              (S.base.metric (T - Real.exp (-s))) s) (C.cutoff s)
            (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat
              (C.chart s) s)))
        atTop (𝓝 (R.cfun v))
  onset : ℝ
  onset_valid : Real.exp (-onset) ≤ T
  uniformRate : ℝ → ℝ
  uniformRate_nonneg : ∀ s : ℝ, 0 ≤ uniformRate s
  uniformRate_tendsto : Tendsto uniformRate atTop (𝓝 0)
  shape_tensor_uniform : ∀ s : ℝ, onset ≤ s →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal (earlySeedL2Norm (fun y =>
        Real.exp (-(earlyLambda q) * s) •
            (earlySeedV
              (scaledChartMetric (C.chart s)
                (S.base.metric (T - Real.exp (-s))) s) (C.cutoff s)
              (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat
                (C.chart s) s)) y -
          earlySeedShapeLimit q R.Lfun R.cfun v y)) ≤
        ENNReal.ofReal (uniformRate s) * c0NormAt (S.base.metric 0) v
  unitConstant : ℝ
  unitConstant_nonneg : 0 ≤ unitConstant
  unit_interval_uniform : ∀ j : ℤ, onset ≤ (j : ℝ) →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      earlySeedUnitIntervalEnergySq (S := S) C W j ≤
        (ENNReal.ofReal (unitConstant * Real.exp (earlyLambda q * (j : ℝ))) *
          c0NormAt (S.base.metric 0) v) ^ 2

/-- Assemble `ProperEarlySeedData` from the linear response data, an endpoint-indexed
chart certificate and the uniform response estimates.  The certificate supplies the
endpoint `z`, the quotient `tangent`, the chart family, the local spacetime smoothness on an
open neighborhood of the late tube, the late-tube embedding, the center alignment and the fixed
standard cutoff; the response limits `H` carry no smoothness certificate and are combined with
the chart onset via `max G.charts_smooth_onset H.onset`. -/
noncomputable def ProperEarlySeedData.ofParts
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (R : Sec13LinearResponse (M := M) (S := S))
    (G : EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z))
    (H : Sec13ResponseLimits (S := S) R G.tangent G.charts) :
    ProperEarlySeedData (M := M) (S := S) K z where
  toEarlySeedChartCertificate := G
  Tfun := R.Tfun
  Lfun := R.Lfun
  cfun := R.cfun
  g0 := S.base.metric 0
  g0_eq := rfl
  T_linear := R.T_linear
  L_linear := R.L_linear
  c_linear := R.c_linear
  T_continuous := R.T_continuous
  L_continuous := R.L_continuous
  c_continuous := R.c_continuous
  L_nonzero := by
    rintro hzero
    obtain ⟨vField, _hsymm, _hdiv, _hT, hLpos⟩ := R.exists_shape
    rw [hzero] at hLpos
    exact lt_irrefl 0 hLpos
  T_time := R.T_time
  T_translation := R.T_translation
  L_time := R.L_time
  L_translation := R.L_translation
  T_lie := R.T_lie
  L_lie := R.L_lie
  T_l2_rep := R.T_l2_rep
  L_l2_rep := R.L_l2_rep
  exists_shape := R.exists_shape
  timeCoeff_tendsto := H.timeCoeff_tendsto
  shapeCoeff_tendsto := H.shapeCoeff_tendsto
  cCoeff_tendsto := H.cCoeff_tendsto
  onset := max G.charts_smooth_onset H.onset
  onset_valid :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right G.charts_smooth_onset H.onset))).trans
      H.onset_valid
  uniformRate := H.uniformRate
  uniformRate_nonneg := H.uniformRate_nonneg
  uniformRate_tendsto := H.uniformRate_tendsto
  shape_tensor_uniform := fun s hs _ W =>
    H.shape_tensor_uniform s ((le_max_right G.charts_smooth_onset H.onset).trans hs) W
  charts_local_smooth := by
    obtain ⟨U, hU_open, hU_sub, hU_sm⟩ := G.charts_local_smooth_on
    exact ⟨U, hU_open, fun p hp =>
      hU_sub ⟨(le_max_left G.charts_smooth_onset H.onset).trans hp.1, hp.2⟩, hU_sm⟩
  unitConstant := H.unitConstant
  unitConstant_nonneg := H.unitConstant_nonneg
  unit_interval_uniform := fun j hj _ W =>
    H.unit_interval_uniform j ((le_max_right G.charts_smooth_onset H.onset).trans hj) W

/-! ## A chart certificate from the Section 10 coherent-chart conclusion -/

/-- Build the endpoint-indexed chart certificate of Section 13 from the per-parameter
coherent growing-chart conclusion of Section 10 (`prop:coherent-growing-charts`).  The
per-parameter statement is instantiated at `(m, N, k) = (2, 2, 4)`; its chosen quotient
`q`, tangent witness, chart quotient, local spacetime smoothness on an open neighborhood of the
late tube with onset `s0`, late-tube embedding and center alignment are all retained directly
without any response-limit hypothesis.  The cutoff is the fixed `earlySeedStandardCutoff 2`. -/
noncomputable def earlySeedChartsOfCoherent
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (hz : IsFastEndpoint (S := S) (K := K) z) :
    EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z) := by
  classical
  choose q C V Vf hTan hq hSmooth hMat hVel hEst using
    hCoh hK hDens hz.1 hz.2 2 2 4 (by norm_num) (by norm_num) (by norm_num)
  choose s0 Cb hCb hLocalSmooth hBounds using hEst
  let χ : EarlySeedCutoff 2 := earlySeedStandardCutoff 2
  refine
    { tangent := q
      charts :=
        { chart := C
          smooth := hSmooth
          m0 := 2
          p0 := 2
          c0 := Cb
          hm := by norm_num
          hm2 := by norm_num
          hp := by norm_num
          hc := hCb
          accuracy := ?_
          cutoff := χ.cutoff
          cutoff_smooth := χ.cutoff_smooth
          cutoff_axial := χ.cutoff_axial
          cutoff_even := χ.cutoff_even
          cutoff_support := χ.cutoff_support
          cutoff_eq_one := χ.cutoff_eq_one }
      tangent_spec := hTan
      charts_quotient := hq
      charts_embedding := ?_
      charts_center := ?_
      charts_cutoff_standard := ?_
      charts_smooth_onset := s0
      charts_local_smooth_on := hLocalSmooth }
  · filter_upwards [Filter.eventually_ge_atTop s0] with s hs
    exact (hBounds s hs).2.1
  · filter_upwards [Filter.eventually_ge_atTop s0] with s hs
    exact (hBounds s hs).1
  · filter_upwards [Filter.eventually_ge_atTop s0] with s hs
    exact (hBounds s hs).2.2.2
  · intro s hs y
    simp [χ, earlySeedStandardCutoff, hs]

/-! ## Closure of `prop:proper-early-seed` -/

/-- `prop:proper-early-seed` from the linear response data, an endpoint-indexed chart
certificate and the uniform response estimates.  The conclusion retains the endpoint
`z`, the tangent witness, the chart quotient, the late-tube embedding, the center
alignment and the fixed standard cutoff. -/
theorem propProperEarlySeed_of_charts
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (R : Sec13LinearResponse (M := M) (S := S))
    (G : EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z))
    (H : Sec13ResponseLimits (S := S) R G.tangent G.charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z := by
  intro _hS _hK _hz
  exact ⟨ProperEarlySeedData.ofParts R G H⟩

/-- `prop:proper-early-seed` from the Section 10 coherent-growing-chart conclusion, the
linear response data and the uniform response estimates.  The chart certificate is
*constructed* from the per-parameter Section 10 conclusion at `(2, 2, 4)`, so the
endpoint `z`, its quotient, the late-tube embedding and the fixed standard cutoff are all
preserved.  The Section 10 statement requires `HasSmoothDensity`, which is not a
hypothesis of the literal `PropProperEarlySeedLinearStatement`; this route therefore takes it
explicitly (it is the conclusion of `lem:br-terminal-measures`). -/
theorem propProperEarlySeed_of_coherent
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (R : Sec13LinearResponse (M := M) (S := S))
    (H : ∀ (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
      (hz : IsFastEndpoint (S := S) (K := K) z),
        Sec13ResponseLimits (S := S) R
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).tangent
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z := by
  intro _hS hK hz
  exact ⟨ProperEarlySeedData.ofParts R
    (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK hDens hz)
    (H hK hz)⟩

/-! ## Closure of `cor:initial-synchronous-observations` -/

/-- The scalar measurement `M_η(s)` of `paper:14300--14305` in the fixed chart and
cutoff of a `ProperEarlySeedData`, evaluated on the actual pullback field of a
linearized solution. -/
noncomputable def sec13ScalarMeasureAt
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) (η : Sec10Cyl → ℝ) (s : ℝ)
    {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v) : ℝ :=
  earlySeedScalarMeasure
    (scaledChartMetric (D.charts.chart s)
      (S.base.metric (T - Real.exp (-s))) s)
    η (D.charts.cutoff s) (D.charts.cutoff_smooth s)
    (W.pullbackField (D.charts.chart s) s)

/-- The uniform first-order scalar expansions behind
`cor:initial-synchronous-observations` (`paper:14313--14315` and the two displays
after the definition of `M_η`).

The error is `o(1)` in the original `C⁰` norm, uniformly in the initial tensor and
in the linearized solution.  This is exactly the form needed for an arbitrary
schedule `S(γ) → ∞`: after substituting `‖v‖_{C⁰} ≤ B₀ γ`, the error is
`o(1) · B₀ γ = o(γ)`, with no relation between `γ` and `S(γ)`. -/
def Sec13UniformScalarExpansions
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (ρ ψ : Sec10Cyl → ℝ) : Prop :=
  ∃ (θ : ℝ → ℝ) (C β : ℝ), 0 < β ∧ 0 ≤ C ∧
    (∀ᶠ s in atTop, |θ s| ≤ C * Real.exp (-β * s)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
        ENNReal.ofReal
            |Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W + D.Tfun v| ≤
          ENNReal.ofReal ε * c0NormAt D.g0 v ∧
        ENNReal.ofReal
            |Real.exp (-(earlyLambda D.tangent) * s) *
                (sec13ScalarMeasureAt (S := S) D ψ s W -
                  θ s * sec13ScalarMeasureAt (S := S) D ρ s W) -
              D.Lfun v| ≤
          ENNReal.ofReal ε * c0NormAt D.g0 v

/-- `cor:initial-synchronous-observations` from the uniform scalar expansions.
For an arbitrary schedule `S(γ) → ∞` and an arbitrary bounded perturbation
`‖v‖_{C⁰} ≤ B₀ γ`, the two normalized measurements converge to `-𝓣(v)` and `Λ(v)`
with error `o(γ)`.  The common clock coefficient `θ` is the one supplied by the
uniform expansion and is exponentially small. -/
theorem corInitialSynchronousObservations_of_expansions
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (ρ ψ : Sec10Cyl → ℝ)
    (hExp : ∀ D : ProperEarlySeedData (M := M) (S := S) K z,
      IsScalarTestPair D.tangent ρ ψ → Sec13UniformScalarExpansions (S := S) D ρ ψ) :
    CorInitialSynchronousObservationsLinearStatement (M := M) (S := S) K z ρ ψ := by
  intro _hS _hK _hz D hTest B0 hB0 sched hSched
  obtain ⟨θ, C, β, hβ, hC, hθbound, hExp⟩ := hExp D hTest
  refine ⟨C, β, hβ, hC, ?_⟩
  intro ε hε
  have hε' : 0 < ε / B0 := div_pos hε hB0
  have hExpAlong : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
        ENNReal.ofReal
            |Real.exp (-(sched γ)) * sec13ScalarMeasureAt (S := S) D ρ (sched γ) W +
              D.Tfun v| ≤
          ENNReal.ofReal (ε / B0) * c0NormAt D.g0 v ∧
        ENNReal.ofReal
            |Real.exp (-(earlyLambda D.tangent) * sched γ) *
                (sec13ScalarMeasureAt (S := S) D ψ (sched γ) W -
                  θ (sched γ) * sec13ScalarMeasureAt (S := S) D ρ (sched γ) W) -
              D.Lfun v| ≤
          ENNReal.ofReal (ε / B0) * c0NormAt D.g0 v :=
    hSched.eventually (hExp (ε / B0) hε')
  have hθAlong : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      |θ (sched γ)| ≤ C * Real.exp (-β * sched γ) :=
    hSched.eventually hθbound
  filter_upwards [self_mem_nhdsWithin, hExpAlong, hθAlong] with γ hγ hE hθ
  refine ⟨θ (sched γ), hθ, ?_⟩
  intro v hv W
  have hc : c0NormAt D.g0 v ≤ ENNReal.ofReal (B0 * γ) := hv
  have hmul : ENNReal.ofReal (ε / B0) * c0NormAt D.g0 v ≤
      ENNReal.ofReal (ε / B0) * ENNReal.ofReal (B0 * γ) :=
    mul_le_mul_right hc _
  have hEq : ENNReal.ofReal (ε / B0) * ENNReal.ofReal (B0 * γ) =
      ENNReal.ofReal (ε * γ) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ε / B0)]
    congr 1
    field_simp [hB0.ne']
  have hnonneg : 0 ≤ ε * γ := mul_nonneg hε.le hγ.le
  refine ⟨?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
      (le_trans (hE v W).1 (le_trans hmul (le_of_eq hEq)))
  · exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
      (le_trans (hE v W).2 (le_trans hmul (le_of_eq hEq)))

/-! ## Closure of `lem:fast-response-charts` -/

/-- The coefficient-difference limits behind the two-chart comparison of
`lem:fast-response-charts` (paper lines 14510--14540): after subtracting the two
linear expansions in the two charts, the normalized clock coefficient difference,
the shape coefficient difference and the reflected `dx²` coefficient difference
tend to zero.  These are the analytic inputs of the limit comparison, not the
final transformation rules. -/
def Sec13CoefficientDifferenceLimits
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (Two : TwoEarlySeedCharts (S := S) (K := K) (z := z))
    (Φ : ModelCylinderIsometry) : Prop :=
  (∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ => Real.exp (-s) *
      (earlySeedTimeCoeff (S := S) Two.C1.toEarlySeedCharts W s -
        earlySeedTimeCoeff (S := S) Two.C2.toEarlySeedCharts W s)) atTop (𝓝 0)) ∧
  (D.tangent = .reflected →
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda D.tangent) * s) *
        (earlySeedShapeCoeff (S := S) D.tangent Two.C1.toEarlySeedCharts W s -
          earlySeedShapeCoeff (S := S) D.tangent Two.C2.toEarlySeedCharts W s))
        atTop (𝓝 0)) ∧
  (D.tangent ≠ .reflected →
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda D.tangent) * s) *
        (earlySeedShapeCoeff (S := S) D.tangent Two.C2.toEarlySeedCharts W s -
          Φ.axialSign * earlySeedShapeCoeff (S := S) D.tangent
            Two.C1.toEarlySeedCharts W s)) atTop (𝓝 0)) ∧
  (D.tangent = .reflected →
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda D.tangent) * s) *
        (earlySeedDx2Coeff (S := S) Two.C1.toEarlySeedCharts W s -
          earlySeedDx2Coeff (S := S) Two.C2.toEarlySeedCharts W s)) atTop (𝓝 0))

/-- Cutoff independence in one fixed chart (paper lines 14535--14540): any two
admissible cutoffs give the same clock, shape and reflected `dx²` coefficients. -/
def Sec13CutoffIndependence
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (q : Sec10CylinderQuotient) (C : EarlySeedCharts (S := S)) : Prop :=
  (∀ (χ : EarlySeedCutoff C.m0) (v : InitialTensor M)
      (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ => Real.exp (-s) *
      (earlySeedTimeCoeffWith (S := S) C χ.cutoff W s -
        earlySeedTimeCoeff (S := S) C W s)) atTop (𝓝 0)) ∧
  (∀ (χ : EarlySeedCutoff C.m0) (v : InitialTensor M)
      (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
      (earlySeedShapeCoeffWith (S := S) q C χ.cutoff W s -
        earlySeedShapeCoeff (S := S) q C W s)) atTop (𝓝 0)) ∧
  (q = .reflected →
    ∀ (χ : EarlySeedCutoff C.m0) (v : InitialTensor M)
      (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        (earlySeedDx2CoeffWith (S := S) C χ.cutoff W s -
          earlySeedDx2Coeff (S := S) C W s)) atTop (𝓝 0))

/-- The scalar-coefficient transformation rule of `lem:fast-response-charts`
(paper lines 14540--14560).  This is the only part of the fast-response lemma
that is not a limit comparison of the tensor coefficients. -/
def Sec13ScalarCoefficientRule
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (q : Sec10CylinderQuotient) (C1 C2 : EarlySeedCharts (S := S))
    (Φ : ModelCylinderIsometry) : Prop :=
  ∀ (c1 c2 : ℝ),
    QuotientScalarCoefficient (S := S) C1 q c1 →
    QuotientScalarCoefficient (S := S) C2 q c2 →
      (q = .reflected → c2 = c1) ∧
      (q ≠ .reflected → c2 = Φ.axialSign * c1)

/-! ## Limit comparison lemmas -/

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- The clock limit is independent of the chart, from the normalized coefficient
difference tending to zero. -/
theorem sec13_clock_limit_eq
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {q : Sec10CylinderQuotient} {C1 C2 : EarlySeedCharts (S := S)}
    (L1 : ChartLimits (S := S) q C1) (L2 : ChartLimits (S := S) q C2)
    (hExists : ∀ v : InitialTensor M, Nonempty (LinRicDeTurckSolution (S := S) v))
    (hDiff : ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-s) *
        (earlySeedTimeCoeff (S := S) C1 W s -
          earlySeedTimeCoeff (S := S) C2 W s)) atTop (𝓝 0)) :
    ∀ v : InitialTensor M, L1.Tfun v = L2.Tfun v := by
  intro v
  obtain ⟨W⟩ := hExists v
  have h1 := L1.time_tendsto (v := v) W
  have h2 := L2.time_tendsto (v := v) W
  have hd := hDiff v W
  have h2' : Tendsto (fun s : ℝ =>
      Real.exp (-s) * earlySeedTimeCoeff (S := S) C2 W s +
        Real.exp (-s) * (earlySeedTimeCoeff (S := S) C1 W s -
          earlySeedTimeCoeff (S := S) C2 W s)) atTop (𝓝 (L2.Tfun v + 0)) :=
    h2.add hd
  have hEq : (fun s : ℝ =>
      Real.exp (-s) * earlySeedTimeCoeff (S := S) C2 W s +
        Real.exp (-s) * (earlySeedTimeCoeff (S := S) C1 W s -
          earlySeedTimeCoeff (S := S) C2 W s)) =
      fun s : ℝ => Real.exp (-s) * earlySeedTimeCoeff (S := S) C1 W s := by
    funext s
    ring
  rw [hEq] at h2'
  exact tendsto_nhds_unique h1 (by simpa using h2')

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- On a reflected axis the shape limit is independent of the chart. -/
theorem sec13_shape_limit_eq_reflected
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {q : Sec10CylinderQuotient} {C1 C2 : EarlySeedCharts (S := S)}
    (L1 : ChartLimits (S := S) q C1) (L2 : ChartLimits (S := S) q C2)
    (hExists : ∀ v : InitialTensor M, Nonempty (LinRicDeTurckSolution (S := S) v))
    (hDiff : ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        (earlySeedShapeCoeff (S := S) q C1 W s -
          earlySeedShapeCoeff (S := S) q C2 W s)) atTop (𝓝 0)) :
    ∀ v : InitialTensor M, L1.Lfun v = L2.Lfun v := by
  intro v
  obtain ⟨W⟩ := hExists v
  have h1 := L1.shape_tendsto (v := v) W
  have h2 := L2.shape_tendsto (v := v) W
  have hd := hDiff v W
  have h2' : Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) * earlySeedShapeCoeff (S := S) q C2 W s +
        Real.exp (-(earlyLambda q) * s) * (earlySeedShapeCoeff (S := S) q C1 W s -
          earlySeedShapeCoeff (S := S) q C2 W s)) atTop (𝓝 (L2.Lfun v + 0)) :=
    h2.add hd
  have hEq : (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) * earlySeedShapeCoeff (S := S) q C2 W s +
        Real.exp (-(earlyLambda q) * s) * (earlySeedShapeCoeff (S := S) q C1 W s -
          earlySeedShapeCoeff (S := S) q C2 W s)) =
      fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        earlySeedShapeCoeff (S := S) q C1 W s := by
    funext s
    ring
  rw [hEq] at h2'
  exact tendsto_nhds_unique h1 (by simpa using h2')

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- On a signed axis the shape limit changes by the axial sign of the model isometry. -/
theorem sec13_shape_limit_eq_signed
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {q : Sec10CylinderQuotient} {C1 C2 : EarlySeedCharts (S := S)}
    (L1 : ChartLimits (S := S) q C1) (L2 : ChartLimits (S := S) q C2)
    (Φ : ModelCylinderIsometry)
    (hExists : ∀ v : InitialTensor M, Nonempty (LinRicDeTurckSolution (S := S) v))
    (hDiff : ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        (earlySeedShapeCoeff (S := S) q C2 W s -
          Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s)) atTop (𝓝 0)) :
    ∀ v : InitialTensor M, L2.Lfun v = Φ.axialSign * L1.Lfun v := by
  intro v
  obtain ⟨W⟩ := hExists v
  have h1 := L1.shape_tendsto (v := v) W
  have h2 := L2.shape_tendsto (v := v) W
  have hd := hDiff v W
  have h1eps : Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) *
        (Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s)) atTop
      (𝓝 (Φ.axialSign * L1.Lfun v)) := by
    have h := h1.const_mul Φ.axialSign
    refine h.congr ?_
    intro s
    ring
  have hsum : Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) *
          (Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s) +
        Real.exp (-(earlyLambda q) * s) *
          (earlySeedShapeCoeff (S := S) q C2 W s -
            Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s)) atTop
      (𝓝 (Φ.axialSign * L1.Lfun v + 0)) :=
    h1eps.add hd
  have hEq : (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) *
          (Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s) +
        Real.exp (-(earlyLambda q) * s) *
          (earlySeedShapeCoeff (S := S) q C2 W s -
            Φ.axialSign * earlySeedShapeCoeff (S := S) q C1 W s)) =
      fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        earlySeedShapeCoeff (S := S) q C2 W s := by
    funext s
    ring
  rw [hEq] at hsum
  exact tendsto_nhds_unique h2 (by simpa using hsum)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- On a reflected axis the `dx²` coefficient limit is independent of the chart. -/
theorem sec13_dx2_limit_eq
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {q : Sec10CylinderQuotient} {C1 C2 : EarlySeedCharts (S := S)}
    (L1 : ChartLimits (S := S) q C1) (L2 : ChartLimits (S := S) q C2)
    (hq : q = .reflected)
    (hExists : ∀ v : InitialTensor M, Nonempty (LinRicDeTurckSolution (S := S) v))
    (hDiff : ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        (earlySeedDx2Coeff (S := S) C1 W s -
          earlySeedDx2Coeff (S := S) C2 W s)) atTop (𝓝 0)) :
    ∀ v : InitialTensor M, L1.cfun v = L2.cfun v := by
  intro v
  obtain ⟨W⟩ := hExists v
  have h1 := L1.dx2_tendsto hq (v := v) W
  have h2 := L2.dx2_tendsto hq (v := v) W
  have hd := hDiff v W
  have h2' : Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) * earlySeedDx2Coeff (S := S) C2 W s +
        Real.exp (-(earlyLambda q) * s) * (earlySeedDx2Coeff (S := S) C1 W s -
          earlySeedDx2Coeff (S := S) C2 W s)) atTop (𝓝 (L2.cfun v + 0)) :=
    h2.add hd
  have hEq : (fun s : ℝ =>
      Real.exp (-(earlyLambda q) * s) * earlySeedDx2Coeff (S := S) C2 W s +
        Real.exp (-(earlyLambda q) * s) * (earlySeedDx2Coeff (S := S) C1 W s -
          earlySeedDx2Coeff (S := S) C2 W s)) =
      fun s : ℝ => Real.exp (-(earlyLambda q) * s) *
        earlySeedDx2Coeff (S := S) C1 W s := by
    funext s
    ring
  rw [hEq] at h2'
  exact tendsto_nhds_unique h1 (by simpa using h2')

/-! ## Model sign checks for the scalar coefficient -/

/-- The reflected quartic profile is even: `P₄(-x) = P₄(x)`. -/
lemma scalarProfile_reflected_neg (x : ℝ) :
    scalarProfile .reflected (-x) = scalarProfile .reflected x := by
  simp only [scalarProfile, scalarProfileQuartic]
  ring

/-- The signed cubic profile is odd: `P₃(-x) = -P₃(x)`. -/
lemma scalarProfile_signed_neg (q : Sec10CylinderQuotient) (hq : q ≠ .reflected)
    (x : ℝ) : scalarProfile q (-x) = -scalarProfile q x := by
  cases q with
  | product => simp [scalarProfile, scalarProfileCubic]; ring
  | untwisted => simp [scalarProfile, scalarProfileCubic]; ring
  | reflected => exact absurd rfl hq

/-- The axial-sign rule for the model scalar profile: on a reflected quotient the
profile is invariant, and on a signed quotient it changes by the axial sign.  This is
the polynomial identity behind the scalar-coefficient clause of
`lem:fast-response-charts`. -/
lemma scalarProfile_axialSign (q : Sec10CylinderQuotient) (ε x : ℝ)
    (hε : ε = 1 ∨ ε = -1) :
    scalarProfile q (ε * x) =
      (if q = .reflected then 1 else ε) * scalarProfile q x := by
  rcases hε with rfl | rfl
  · simp
  · by_cases hq : q = .reflected
    · subst hq
      simp [scalarProfile, scalarProfileQuartic]
      ring
    · have hneg : q ≠ .reflected := hq
      simp [hq]
      have h := scalarProfile_signed_neg q hneg x
      simpa [neg_mul] using h

/-! ## Scalar coefficient rule from pointwise profile naturality -/

/-- Pointwise naturality of the limiting scalar profiles under the transition isometry:
`c₁ P_q(y) = c₂ P_q(ε y)`, where `ε` is the axial sign of the model isometry.  This is
the limit relation obtained by applying the exact identity `q_{1,s} = q_{2,s} ∘ T_s` and
passing to the limit; it is weaker than the final transformation rule because it does not
yet use the parity of the model polynomial. -/
def Sec13ScalarProfileNaturality
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (q : Sec10CylinderQuotient) (C1 C2 : EarlySeedCharts (S := S))
    (Φ : ModelCylinderIsometry) : Prop :=
  ∀ (c1 c2 : ℝ),
    QuotientScalarCoefficient (S := S) C1 q c1 →
    QuotientScalarCoefficient (S := S) C2 q c2 →
      ∀ y : Sec10Cyl, scalarProfile q y.2 ≠ 0 →
        c1 * scalarProfile q y.2 =
          c2 * scalarProfile q (Φ.axialSign * y.2)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- The scalar-coefficient transformation rule follows from pointwise profile
naturality and the parity of the model polynomial (`scalarProfile_axialSign`).  On the
reflected quotient the quartic is even, so `c₂ = c₁`; on a signed quotient the cubic is
odd, so `c₂ = ε c₁`. -/
theorem sec13_scalarCoefficientRule_of_naturality
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (q : Sec10CylinderQuotient) (C1 C2 : EarlySeedCharts (S := S))
    (Φ : ModelCylinderIsometry)
    (h : Sec13ScalarProfileNaturality (S := S) q C1 C2 Φ) :
    Sec13ScalarCoefficientRule (S := S) q C1 C2 Φ := by
  intro c1 c2 hc1 hc2
  constructor
  · intro hq
    subst hq
    have hy : scalarProfile .reflected (0 : ℝ) ≠ 0 := by
      norm_num [scalarProfile, scalarProfileQuartic]
    have hnat := h c1 c2 hc1 hc2 (modelSpherePoint, (0 : ℝ)) hy
    have harg : Φ.axialSign * (0 : ℝ) = 0 := by ring
    rw [harg] at hnat
    exact (mul_right_cancel₀ hy hnat).symm
  · intro hq
    have hy : scalarProfile q (1 : ℝ) ≠ 0 := by
      cases q with
      | product => norm_num [scalarProfile, scalarProfileCubic]
      | untwisted => norm_num [scalarProfile, scalarProfileCubic]
      | reflected => exact absurd rfl hq
    have hnat := h c1 c2 hc1 hc2 (modelSpherePoint, (1 : ℝ)) hy
    have hsign := scalarProfile_axialSign q Φ.axialSign 1 Φ.axialSign_mem
    have hsign' : scalarProfile q (Φ.axialSign * (1 : ℝ)) =
        Φ.axialSign * scalarProfile q (1 : ℝ) := by
      simpa [hq] using hsign
    rw [hsign'] at hnat
    have hcancel : c1 = c2 * Φ.axialSign := by
      apply mul_right_cancel₀ hy
      calc
        c1 * scalarProfile q (1 : ℝ) =
            c2 * (Φ.axialSign * scalarProfile q (1 : ℝ)) := hnat
        _ = (c2 * Φ.axialSign) * scalarProfile q (1 : ℝ) := by ring
    rcases Φ.axialSign_mem with hε | hε <;> rw [hε] at hcancel ⊢ <;> linarith


/-- The explicit analytic inputs of `lem:fast-response-charts`, separated from the
limit algebra.  Each field is an intermediate statement of the manuscript's proof:

* `exists_solution`: existence of a linearized Ricci--DeTurck solution for every smooth
  initial tensor (paper line 13298 and the Carfora--Romano/Kotschwar input);
* `transition`: the compactness/velocity argument producing the model isometry and the
  `C¹` transition convergence (paper lines 14489--14506);
* `coeffDiff`: the normalized coefficient differences tend to zero after subtracting
  the two linear expansions (paper lines 14510--14535);
* `cutoff`: cutoff independence in one fixed chart (paper lines 14535--14540);
* `scalar`: the scalar-coefficient transformation rule (paper lines 14540--14560).

None of these fields is the conclusion of `lem:fast-response-charts`: the clock,
shape and reflected-`dx²` transformation rules are *derived* from `coeffDiff` and
the two `ChartLimits` by `sec13_clock_limit_eq`, `sec13_shape_limit_eq_reflected`,
`sec13_shape_limit_eq_signed` and `sec13_dx2_limit_eq`. -/
structure Sec13FastResponseInputs (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [T3Space M] : Prop where
  exists_solution : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    ∀ v : InitialTensor M, Nonempty (LinRicDeTurckSolution (S := S) v)
  transition : ∀ {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (Two : TwoEarlySeedCharts (S := S) (K := K) (z := z)),
    ∃ Φ : ModelCylinderIsometry,
      ChartTransitionConverges (S := S) (K := K) (z := z) Two.C1 Two.C2 Φ
  coeffDiff : ∀ {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (Two : TwoEarlySeedCharts (S := S) (K := K) (z := z)) (Φ : ModelCylinderIsometry),
    ChartTransitionConverges (S := S) (K := K) (z := z) Two.C1 Two.C2 Φ →
      Sec13CoefficientDifferenceLimits (S := S) D Two Φ
  cutoff : ∀ {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (Two : TwoEarlySeedCharts (S := S) (K := K) (z := z)),
    Sec13CutoffIndependence (S := S) D.tangent Two.C1.toEarlySeedCharts
  scalar_naturality : ∀ {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (Two : TwoEarlySeedCharts (S := S) (K := K) (z := z)) (Φ : ModelCylinderIsometry),
    ChartTransitionConverges (S := S) (K := K) (z := z) Two.C1 Two.C2 Φ →
      Sec13ScalarProfileNaturality (S := S) D.tangent Two.C1.toEarlySeedCharts
        Two.C2.toEarlySeedCharts Φ

/-- `lem:fast-response-charts` from the explicit fast-response inputs.  The limit
comparison is proved: the transformation rules for the clock, the shape coefficient
and the reflected `dx²` coefficient follow from `Sec13CoefficientDifferenceLimits`
and the two `ChartLimits`; the cutoff and scalar-coefficient clauses are the two
remaining bridges in `Sec13FastResponseInputs`. -/
theorem lemFastResponseCharts_of (T₀ : ℝ) (hT₀ : 0 < T₀)
    (H : Sec13FastResponseInputs (M := M)) :
    LemFastResponseChartsStatement (M := M) (T := T₀) (hT := hT₀) := by
  intro S K z _hCyl D Two _hq1 _hq2 L1 L2
  obtain ⟨Φ, hT⟩ := H.transition Two
  have hD := H.coeffDiff D Two Φ hT
  refine ⟨Φ, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sec13_clock_limit_eq L1 L2 (H.exists_solution S) hD.1
  · intro _hq
    exact fun v => (sec13_shape_limit_eq_reflected L1 L2 (H.exists_solution S)
      (hD.2.1 _hq) v).symm
  · intro hq
    exact sec13_shape_limit_eq_signed L1 L2 Φ (H.exists_solution S) (hD.2.2.1 hq)
  · intro hq
    exact fun v => (sec13_dx2_limit_eq L1 L2 hq (H.exists_solution S)
      (hD.2.2.2 hq) v).symm
  · exact (H.cutoff D Two).1
  · exact (H.cutoff D Two).2.1
  · exact (H.cutoff D Two).2.2
  · intro c1 c2 hc1 hc2
    exact sec13_scalarCoefficientRule_of_naturality D.tangent
      Two.C1.toEarlySeedCharts Two.C2.toEarlySeedCharts Φ
      (H.scalar_naturality D Two Φ hT) c1 c2 hc1 hc2

/-! ## The two proved analytic sources -/

/-- The two analytic inputs already proved in the project, packaged for the
early-seed response bridge: Anderson--Chow pinching with a variable starting time
(`lem:ac-uniform-start`) and the bounded-interval unit parabolic energy estimate
(`unit-parabolic-form`). -/
structure Sec13AnalyticSources where
  ac_uniform_start : LemAcUniformStartStatement.{u}
  unit_parabolic_energy : Sec13UnitParabolicEnergyEstimateStrongStatement

/-- The packaged analytic sources are available unconditionally from the two proved
Section 13 modules. -/
theorem sec13AnalyticSources_nonempty : Nonempty (Sec13AnalyticSources.{u}) :=
  ⟨{ ac_uniform_start := lem_ac_uniform_start
     unit_parabolic_energy := sec13_unit_parabolic_energy_estimate_strong }⟩

/-! ## A variant of the proposition whose response bridge may use the sources -/

/-- `prop:proper-early-seed` where the response bridge is allowed to consume the two
proved analytic sources.  This records the intended flow of dependencies: the
Anderson--Chow pinching and the unit energy estimate are available to the bridge; the
bridge itself is the remaining linear-response/spectral input. -/
theorem propProperEarlySeed_of_coherent_sources
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (R : Sec13LinearResponse (M := M) (S := S))
    (H : Sec13AnalyticSources.{u} →
      ∀ (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
        (hz : IsFastEndpoint (S := S) (K := K) z),
        Sec13ResponseLimits (S := S) R
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).tangent
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z := by
  intro _hS hK hz
  exact ⟨ProperEarlySeedData.ofParts R
    (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK hDens hz)
    (H { ac_uniform_start := lem_ac_uniform_start
         unit_parabolic_energy := sec13_unit_parabolic_energy_estimate_strong } hK hz)⟩

/-- The same variant with the analytic sources already discharged by the two proved
theorems. -/
theorem propProperEarlySeed_of_coherent_available
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (R : Sec13LinearResponse (M := M) (S := S))
    (H : ∀ (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
      (hz : IsFastEndpoint (S := S) (K := K) z),
        Sec13ResponseLimits (S := S) R
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).tangent
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z)
            hCoh hK hDens hz).charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z :=
  propProperEarlySeed_of_coherent_sources hCoh hDens R (fun _ => H)

/-! ## Density from the terminal-measure lemma -/

omit [T3Space M] in
/-- The smooth-density conclusion of `lem:br-terminal-measures` (paper lines 667--674),
specialized to dimension three.  This is the Section 5 statement
`LemBrTerminalMeasuresStatement`, not an extra geometric hypothesis. -/
theorem sec13_hasSmoothDensity_of_terminalMeasures
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hTM : LemBrTerminalMeasuresStatement (E := M3) (H := M3) (I := I3)
      (S := S) (K := K))
    (z : TerminalKernel (S := S) (K := K)) :
    HasSmoothDensity (S := S) (K := K) z := by
  obtain ⟨-, hconv, -⟩ := hTM (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp) h
  obtain ⟨x, t, _ht, _hlim, ρ, hρ, _hdens⟩ := hconv z
  intro s hs
  refine ⟨ρ s, hρ.1 s hs, hρ.2.1 s hs, ?_⟩
  rw [TerminalKernel.measureVal_of_mem z hs]
  exact hρ.2.2 s hs

/-- `prop:proper-early-seed` from the Section 10 coherent-chart conclusion and the
terminal-measure lemma `lem:br-terminal-measures`, with the response bridge.  The
smooth-density hypothesis of the Section 10 statement is derived from the terminal-measure
lemma instead of being assumed separately. -/
theorem propProperEarlySeed_of_coherent_terminalMeasures
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hTM : LemBrTerminalMeasuresStatement (E := M3) (H := M3) (I := I3)
      (S := S) (K := K))
    (R : Sec13LinearResponse (M := M) (S := S))
    (H : ∀ (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
      (hz : IsFastEndpoint (S := S) (K := K) z),
        Sec13ResponseLimits (S := S) R
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK
            (sec13_hasSmoothDensity_of_terminalMeasures hK hTM z) hz).tangent
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK
            (sec13_hasSmoothDensity_of_terminalMeasures hK hTM z) hz).charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z := by
  intro _hS hK hz
  exact ⟨ProperEarlySeedData.ofParts R
    (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK
      (sec13_hasSmoothDensity_of_terminalMeasures hK hTM z) hz)
    (H hK hz)⟩

/-! ## Primitive dual response data and derived functionals -/

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- Linearity of the divergence in a constant scalar, used to show that the
divergence-free variation constructed from the dual tensor is divergence-free. -/
theorem sec13_covDiv0SField_smul
    (g : SmoothRiemannianMetric I3 M) (c : ℝ)
    (V : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) g (c • V) =
      c • DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) g V := by
  simp [DifferentialGeometry.RicciFlow.covDiv0SField,
    DifferentialGeometry.RicciFlow.metricNabla0S_smul,
    DifferentialGeometry.Tensor.RSTensor.metricTraceFirstTwoField_smul]

/-- Primitive dual data for the two functionals of `prop:proper-early-seed`
(paper lines 13289--13325, Steps 3--4).  The functionals are not fields: they are
defined by pairing an initial tensor with the smooth dual tensors `AT`, `AL`, `AC`.
The pairing `pair` extends the Riemannian volume pairing `initialL2Inner (S.base.metric 0)`
linearly in the test argument (`pair_add_right`, `pair_smul_right`, `pair_eq_l2`); it does
**not** assume pointwise positive definiteness on arbitrary discontinuous `InitialTensor M`.
Instead, strict positivity of `Lfun v` in `existsShape` is proved directly from the actual
Riemannian volume pairing `initialL2Inner_self_pos_of_ne_zero` on the smooth symmetric
dual tensor `AL`. -/
structure Sec13DualResponseData
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T3Space M]
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) where
  pair : InitialTensor M → InitialTensor M → ℝ
  pair_add_right : ∀ a b c : InitialTensor M, pair a (b + c) = pair a b + pair a c
  pair_smul_right : ∀ (r : ℝ) (a b : InitialTensor M), pair a (r • b) = r * pair a b
  AT : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
    (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  AL : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
    (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  AC : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
    (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  pair_bound_T : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : InitialTensor M,
    ENNReal.ofReal |pair (fun x => AT x) h| ≤
      ENNReal.ofReal C * c0NormAt (S.base.metric 0) h
  pair_bound_L : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : InitialTensor M,
    ENNReal.ofReal |pair (fun x => AL x) h| ≤
      ENNReal.ofReal C * c0NormAt (S.base.metric 0) h
  pair_bound_C : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : InitialTensor M,
    ENNReal.ofReal |pair (fun x => AC x) h| ≤
      ENNReal.ofReal C * c0NormAt (S.base.metric 0) h
  T_time : pair (fun x => AT x) (metricAsTensor (S.base.metric 0)) = T
  T_translation : pair (fun x => AT x)
    ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 1
  L_time : pair (fun x => AL x) (metricAsTensor (S.base.metric 0)) = 0
  L_translation : pair (fun x => AL x)
    ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 0
  T_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3)
          (S.base.metric 0) Y x u w) →
    pair (fun x => AT x) hY = 0
  L_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3)
          (S.base.metric 0) Y x u w) →
    pair (fun x => AL x) hY = 0
  pair_eq_l2 : ∀ (A h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), A x (vec2 u w) = A x (vec2 w u)) →
    (∀ (x : M) (u w : TangentSpace I3 x), h x (vec2 u w) = h x (vec2 w u)) →
    pair (fun x => A x) (fun x => h x) =
      initialL2Inner (S.base.metric 0) (fun x => A x) (fun x => h x)
  AT_symm : ∀ (x : M) (u w : TangentSpace I3 x), AT x (vec2 u w) = AT x (vec2 w u)
  AT_div : DifferentialGeometry.RicciFlow.covDiv0SField (I := I3)
    (S.base.metric 0) AT = 0
  AL_symm : ∀ (x : M) (u w : TangentSpace I3 x), AL x (vec2 u w) = AL x (vec2 w u)
  AL_div : DifferentialGeometry.RicciFlow.covDiv0SField (I := I3)
    (S.base.metric 0) AL = 0
  AL_ne_zero : (fun x => AL x) ≠ 0
  tangent : Sec10CylinderQuotient

namespace Sec13DualResponseData

variable {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}

/-- The clock functional defined from the dual tensor `AT`. -/
noncomputable def Tfun (D : Sec13DualResponseData (M := M) (S := S)) :
    InitialTensor M → ℝ :=
  fun h => D.pair (fun x => D.AT x) h

/-- The shape functional defined from the dual tensor `AL`. -/
noncomputable def Lfun (D : Sec13DualResponseData (M := M) (S := S)) :
    InitialTensor M → ℝ :=
  fun h => D.pair (fun x => D.AL x) h

/-- The reflected `dx^2` functional defined from the dual tensor `AC`. -/
noncomputable def cfun (D : Sec13DualResponseData (M := M) (S := S)) :
    InitialTensor M → ℝ :=
  fun h => D.pair (fun x => D.AC x) h

omit [CompactSpace M] [ConnectedSpace M] in
lemma T_linear (D : Sec13DualResponseData (M := M) (S := S)) :
    ∀ (a b : ℝ) (h k : InitialTensor M),
      D.Tfun (a • h + b • k) = a * D.Tfun h + b * D.Tfun k := by
  intro a b h k
  change D.pair (fun x => D.AT x) (a • h + b • k) =
    a * D.pair (fun x => D.AT x) h + b * D.pair (fun x => D.AT x) k
  rw [D.pair_add_right, D.pair_smul_right, D.pair_smul_right]

omit [CompactSpace M] [ConnectedSpace M] in
lemma L_linear (D : Sec13DualResponseData (M := M) (S := S)) :
    ∀ (a b : ℝ) (h k : InitialTensor M),
      D.Lfun (a • h + b • k) = a * D.Lfun h + b * D.Lfun k := by
  intro a b h k
  change D.pair (fun x => D.AL x) (a • h + b • k) =
    a * D.pair (fun x => D.AL x) h + b * D.pair (fun x => D.AL x) k
  rw [D.pair_add_right, D.pair_smul_right, D.pair_smul_right]

omit [CompactSpace M] [ConnectedSpace M] in
lemma c_linear (D : Sec13DualResponseData (M := M) (S := S)) :
    ∀ (a b : ℝ) (h k : InitialTensor M),
      D.cfun (a • h + b • k) = a * D.cfun h + b * D.cfun k := by
  intro a b h k
  change D.pair (fun x => D.AC x) (a • h + b • k) =
    a * D.pair (fun x => D.AC x) h + b * D.pair (fun x => D.AC x) k
  rw [D.pair_add_right, D.pair_smul_right, D.pair_smul_right]

omit [CompactSpace M] [ConnectedSpace M] in
lemma T_continuous (D : Sec13DualResponseData (M := M) (S := S)) :
    IsContinuousInitialFunctional (S.base.metric 0) D.Tfun := by
  obtain ⟨C, hC, hbound⟩ := D.pair_bound_T
  exact ⟨C, hC, hbound⟩

omit [CompactSpace M] [ConnectedSpace M] in
lemma L_continuous (D : Sec13DualResponseData (M := M) (S := S)) :
    IsContinuousInitialFunctional (S.base.metric 0) D.Lfun := by
  obtain ⟨C, hC, hbound⟩ := D.pair_bound_L
  exact ⟨C, hC, hbound⟩

omit [CompactSpace M] [ConnectedSpace M] in
lemma c_continuous (D : Sec13DualResponseData (M := M) (S := S)) :
    IsContinuousInitialFunctional (S.base.metric 0) D.cfun := by
  obtain ⟨C, hC, hbound⟩ := D.pair_bound_C
  exact ⟨C, hC, hbound⟩

omit [CompactSpace M] [ConnectedSpace M] in
lemma T_lie_zero (D : Sec13DualResponseData (M := M) (S := S)) :
    ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
      (∀ (x : M) (u w : TangentSpace I3 x),
        hY x (vec2 u w) =
          DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3)
            (S.base.metric 0) Y x u w) →
      D.Tfun hY = 0 :=
  D.T_lie

omit [CompactSpace M] [ConnectedSpace M] in
lemma L_lie_zero (D : Sec13DualResponseData (M := M) (S := S)) :
    ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
      (∀ (x : M) (u w : TangentSpace I3 x),
        hY x (vec2 u w) =
          DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3)
            (S.base.metric 0) Y x u w) →
      D.Lfun hY = 0 :=
  D.L_lie

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- The Levi-Civita divergence of a Riemannian metric tensor vanishes identically
(`∇ g = 0 ⇒ div_g g = 0`). -/
theorem sec13_covDiv0SField_metricTensorField
    (g : SmoothRiemannianMetric I3 M) :
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) g
      (Tensor0SBundle.metricTensorField (I := I3) g) = 0 := by
  rw [DifferentialGeometry.RicciFlow.covDiv0SField,
    DifferentialGeometry.Geometry.Connection.metricNabla0S_self]
  simpa using (DifferentialGeometry.Tensor.RSTensor.metricTraceFirstTwoField_smul
    (I := I3) g (0 : ℝ) 0)

omit [ConnectedSpace M] in
/-- The positive-`Lambda` **symmetric** divergence-free variation of `paper:13712--13717`:
`v = A_Λ - (𝓣(A_Λ)/T) g₀`, constructed directly from the dual tensor `AL` and the initial
metric tensor `g₀ = S.base.metric 0`.  Positivity `0 < Λ(v) = ∫_M |A_Λ|_{g₀}² dVol_{g₀}`
is derived directly from the actual Riemannian volume pairing `initialL2Inner_self_pos_of_ne_zero`
(without any impossible pointwise definiteness axiom on `InitialTensor M`). -/
theorem existsShape (D : Sec13DualResponseData (M := M) (S := S)) :
    ∃ (vField : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), vField x (vec2 u w) = vField x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3)
      (S.base.metric 0) vField = 0 ∧
    D.Tfun (fun x => vField x) = 0 ∧ 0 < D.Lfun (fun x => vField x) := by
  classical
  let g0Field : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
    Tensor0SBundle.metricTensorField (I := I3) (S.base.metric 0)
  let a : ℝ := D.pair (fun x => D.AT x) (fun x => D.AL x)
  let c : ℝ := a / T
  let vField : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2 := D.AL - c • g0Field
  have hv_eq :
      (fun x => vField x) =
        (fun x => D.AL x) + (-c) • metricAsTensor (S.base.metric 0) := by
    funext x
    simp [vField, g0Field, metricAsTensor, sub_eq_add_neg, neg_smul]
  have hsymm : ∀ (x : M) (u w : TangentSpace I3 x),
      vField x (vec2 u w) = vField x (vec2 w u) := by
    intro x u w
    have hg0_symm : g0Field x (vec2 u w) = g0Field x (vec2 w u) := by
      change (Tensor0SBundle.metricTensorField (I := I3) (S.base.metric 0)) x ![u, w] =
        (Tensor0SBundle.metricTensorField (I := I3) (S.base.metric 0)) x ![w, u]
      rw [Tensor0SBundle.metricTensorField_apply, Tensor0SBundle.metricTensorField_apply]
      exact (S.base.metric 0).symm x u w
    change D.AL x (vec2 u w) - c * g0Field x (vec2 u w) =
      D.AL x (vec2 w u) - c * g0Field x (vec2 w u)
    rw [D.AL_symm x u w, hg0_symm]
  have hdiv : DifferentialGeometry.RicciFlow.covDiv0SField (I := I3)
      (S.base.metric 0) vField = 0 := by
    change DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0)
      (D.AL - c • g0Field) = 0
    rw [DifferentialGeometry.RicciFlow.covDiv0SField_sub, D.AL_div,
      sec13_covDiv0SField_smul, sec13_covDiv0SField_metricTensorField]
    simp
  have hTv : D.Tfun (fun x => vField x) = 0 := by
    change D.pair (fun x => D.AT x) (fun x => vField x) = 0
    rw [hv_eq, D.pair_add_right, D.pair_smul_right, D.T_time]
    change a + (-c) * T = 0
    dsimp [c]
    field_simp [hT.ne']
    ring
  have hLv : D.Lfun (fun x => vField x) = D.pair (fun x => D.AL x) (fun x => D.AL x) := by
    change D.pair (fun x => D.AL x) (fun x => vField x) =
      D.pair (fun x => D.AL x) (fun x => D.AL x)
    rw [hv_eq, D.pair_add_right, D.pair_smul_right, D.L_time]
    ring
  have hL2 : D.pair (fun x => D.AL x) (fun x => D.AL x) =
      initialL2Inner (S.base.metric 0) (fun x => D.AL x) (fun x => D.AL x) :=
    D.pair_eq_l2 D.AL D.AL D.AL_symm D.AL_symm
  have hpos : 0 < initialL2Inner (S.base.metric 0) (fun x => D.AL x) (fun x => D.AL x) :=
    initialL2Inner_self_pos_of_ne_zero (S.base.metric 0) D.AL D.AL_ne_zero
  refine ⟨vField, hsymm, hdiv, hTv, ?_⟩
  rw [hLv, hL2]
  exact hpos

/-- Convert primitive dual data into the linear response structure.  The functionals
are defined by pairing; linearity, continuity, gauge vanishing, normalisation and the
positive divergence-free shape variation are proved. -/
noncomputable def toLinearResponse (D : Sec13DualResponseData (M := M) (S := S)) :
    Sec13LinearResponse (M := M) (S := S) where
  Tfun := D.Tfun
  Lfun := D.Lfun
  cfun := D.cfun
  T_linear := D.T_linear
  L_linear := D.L_linear
  c_linear := D.c_linear
  T_continuous := D.T_continuous
  L_continuous := D.L_continuous
  c_continuous := D.c_continuous
  T_time := D.T_time
  T_translation := D.T_translation
  L_time := D.L_time
  L_translation := D.L_translation
  T_lie := D.T_lie_zero
  L_lie := D.L_lie_zero
  T_l2_rep := ⟨D.AT, D.AT_symm, D.AT_div, fun h hh => D.pair_eq_l2 D.AT h D.AT_symm hh⟩
  L_l2_rep := ⟨D.AL, D.AL_symm, D.AL_div, fun h hh => D.pair_eq_l2 D.AL h D.AL_symm hh⟩
  exists_shape := D.existsShape
  tangent := D.tangent

end Sec13DualResponseData

/-- `prop:proper-early-seed` from primitive dual response data, an endpoint-indexed
chart certificate and the uniform response estimates.  The functionals passed to
`ProperEarlySeedData` are defined from the dual tensors, not assumed. -/
theorem propProperEarlySeed_of_dual
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : Sec13DualResponseData (M := M) (S := S))
    (G : EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z))
    (H : Sec13ResponseLimits (S := S) D.toLinearResponse G.tangent G.charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z :=
  propProperEarlySeed_of_charts D.toLinearResponse G H

/-- `prop:proper-early-seed` from primitive dual response data, the Section 10
coherent-growing-chart conclusion, and the terminal-measure lemma.  The chart certificate
and the smooth density are constructed, and the functionals are defined by pairing; only
the uniform response estimates remain as a separate bridge. -/
theorem propProperEarlySeed_of_dual_coherent
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : Sec13DualResponseData (M := M) (S := S))
    (hCoh : PropCoherentGrowingChartsStatement (S := S) (K := K) z)
    (hTM : LemBrTerminalMeasuresStatement (E := M3) (H := M3) (I := I3)
      (S := S) (K := K))
    (H : ∀ (hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
      (hz : IsFastEndpoint (S := S) (K := K) z),
        Sec13ResponseLimits (S := S) D.toLinearResponse
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK
            (sec13_hasSmoothDensity_of_terminalMeasures hK hTM z) hz).tangent
          (earlySeedChartsOfCoherent (S := S) (K := K) (z := z) hCoh hK
            (sec13_hasSmoothDensity_of_terminalMeasures hK hTM z) hz).charts) :
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z :=
  propProperEarlySeed_of_coherent_terminalMeasures hCoh hTM D.toLinearResponse H

/-- Construct an endpoint-indexed `EarlySeedChartCertificate` directly from a supplied
reference chart family satisfying `HasUniformReferenceChartBounds` (keeping the exact
supplied `Ccharts` without re-creating or modifying the charts). -/
noncomputable def earlySeedChartCertificateOfUniform
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {q : Sec10CylinderQuotient} {Ccharts : EarlySeedCharts (S := S)}
    {J rfac m0 p0 c0 : ℝ} {k0 : ℕ}
    (hJ : 0 < J) (hrfac : 1 < rfac)
    (hU : HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts J rfac m0 p0 c0 k0) :
    EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z) where
  tangent := q
  charts := Ccharts
  tangent_spec := hU.1
  charts_quotient := hU.2.2.1
  charts_embedding := by
    obtain ⟨_, _, _, hm0, _, _, _, _, _, _, _, _, hB⟩ := hU
    filter_upwards [eventually_ge_atTop J, eventually_gt_atTop (0 : ℝ)] with s hsJ hspos
    have hsm : s ^ Ccharts.m0 ≤ rfac * s ^ m0 := by
      rw [hm0]
      have hpos : 0 < s ^ m0 := Real.rpow_pos_of_pos hspos m0
      nlinarith
    exact sec10QuotientTubeEmbedding_mono hsm (hB s hsJ).1
  charts_center := by
    obtain ⟨_, _, _, _, _, hc0, _, _, _, _, _, _, hB⟩ := hU
    filter_upwards [eventually_ge_atTop J] with s hsJ p hp
    simpa [hc0] using (hB s hsJ).2.2.2 p hp
  charts_cutoff_standard := by
    obtain ⟨_, _, _, hm0, _, _, hcut, _⟩ := hU
    intro s hs y
    rw [hm0]
    exact hcut s hs y
  charts_smooth_onset := J
  charts_local_smooth_on := hU.charts_local_smooth hJ hrfac

/-- Assembly of the compact-family uniform linear estimate
`PropProperEarlySeedLinearUniformStatement` (`paper/generic-type-i.tex:13182, 13314--13325,
13385`): given universal sufficiently large thresholds `(rfacMin, pMin, kMin)`, one
compact-family rate `ω₁ → 0`, one constant `C ≥ 0`, and per-flow linear response +
response-limit data anchored to `ω₁`, `C`, and the supplied reference charts `Ccharts`,
`ProperEarlySeedData.ofParts` produces `D` with `D.charts = Ccharts`, `D.onset = J`,
`D.uniformRate = ω₁`, and `D.unitConstant = C`. -/
theorem propProperEarlySeedLinearUniform_of_parts
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    (hData :
      letI : IsManifold I3 1 M :=
        IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
        (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
        ∀ (T : ℝ) (hT : 0 < T) (q : Sec10CylinderQuotient)
          (Kfam : Set (DifferentialGeometry.SpaceOfMetrics.Met I3 M)),
          IsCompact Kfam →
          (∀ g ∈ Kfam, ENNReal.ofReal T ≤ maximalTime (I := I3) (M := M) g.toMetric) →
          ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
            0 < J → Real.exp (-J) ≤ T → 2 ≤ m0 → rfacMin m0 ≤ rfac →
              pMin m0 ≤ p0 → 0 ≤ c0 → kMin m0 ≤ k0 →
            ∃ (ω1 : ℝ → ℝ) (C : ℝ),
              (∀ s : ℝ, 0 ≤ ω1 s) ∧ Tendsto ω1 atTop (𝓝 0) ∧ 0 ≤ C ∧
              ∀ (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
                (K : M → ℝ → M → ℝ → ℝ)
                (z : TerminalKernel (S := S) (K := K))
                (Ccharts : EarlySeedCharts (S := S)),
                IsSolutionOn (I := I3) S →
                (⟨S.base.metric 0⟩ : DifferentialGeometry.SpaceOfMetrics.Met I3 M) ∈ Kfam →
                IsClosedRicciFlowHeatKernel (S := S) (K := K) →
                IsFastEndpoint (S := S) (K := K) z →
                HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts
                  J rfac (m0 : ℝ) p0 c0 k0 →
                ∃ (R : Sec13LinearResponse (M := M) (S := S))
                  (H : Sec13ResponseLimits (S := S) R q Ccharts),
                  H.onset = J ∧ H.uniformRate = ω1 ∧ H.unitConstant = C) :
    PropProperEarlySeedLinearUniformStatement (M := M) := by
  obtain ⟨rfacMin, pMin, kMin, hMin, hAll⟩ := hData
  refine ⟨rfacMin, pMin, kMin, hMin, ?_⟩
  intro T hT q Kfam hKfam hKtime J rfac p0 c0 m0 k0 hJ hJT hm0 hrfac hp0 hc0 hk0
  obtain ⟨ω1, C, hω1_nn, hω1_lim, hC_nn, hInst⟩ :=
    hAll T hT q Kfam hKfam hKtime J rfac p0 c0 m0 k0 hJ hJT hm0 hrfac hp0 hc0 hk0
  refine ⟨ω1, C, hω1_nn, hω1_lim, hC_nn, ?_⟩
  intro S K z Ccharts hS hSmem hK hz hU
  obtain ⟨R, H, hOn, hRate, hUnit⟩ := hInst S K z Ccharts hS hSmem hK hz hU
  have hrfac1 : 1 < rfac := lt_of_lt_of_le (hMin m0 hm0).1 hrfac
  let G := earlySeedChartCertificateOfUniform (S := S) (K := K) (z := z) hJ hrfac1 hU
  exact ⟨ProperEarlySeedData.ofParts R G H, rfl, rfl,
    by simp [ProperEarlySeedData.ofParts, G, earlySeedChartCertificateOfUniform, hOn], hRate, hUnit⟩

/-! ## Primitive measurement and uniform coefficient estimates -/

/-- Primitive first-variation comparison between the scalar measurements and the
linearized coefficients: `M_rho` is asymptotic to `-A_s` and
`M_psi - theta M_rho` is asymptotic to `e^{lambda s} L_i(v_s)`, both with `o(1)` error
in the `C^0` norm.  This is the scalar first-variation step of paper lines
14308--14325, separated from the spectral coefficient limits. -/
structure Sec13ScalarMeasurementData
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (ρ ψ : Sec10Cyl → ℝ) where
  theta : ℝ → ℝ
  theta_bound : ∃ C β : ℝ, 0 < β ∧ 0 ≤ C ∧
    ∀ᶠ s in atTop, |theta s| ≤ C * Real.exp (-β * s)
  clock_measure : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal
          |Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W +
            Real.exp (-s) * earlySeedTimeCoeff (S := S) D.charts W s| ≤
        ENNReal.ofReal ε * c0NormAt D.g0 v
  shape_measure : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal
          |Real.exp (-(earlyLambda D.tangent) * s) *
              (sec13ScalarMeasureAt (S := S) D ψ s W -
                theta s * sec13ScalarMeasureAt (S := S) D ρ s W) -
            Real.exp (-(earlyLambda D.tangent) * s) *
              earlySeedShapeCoeff (S := S) D.tangent D.charts W s| ≤
        ENNReal.ofReal ε * c0NormAt D.g0 v

/-- Uniform convergence of the linearized coefficients to the response functionals,
in the `C^0` norm.  This is the output of the spectral/energy part of
`prop:proper-early-seed` (paper lines 13298--13325), separated from the scalar
measurement comparison. -/
structure Sec13UniformCoefficientLimits
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) where
  clock_coeff : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal
          |Real.exp (-s) * earlySeedTimeCoeff (S := S) D.charts W s - D.Tfun v| ≤
        ENNReal.ofReal ε * c0NormAt D.g0 v
  shape_coeff : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
    ∀ (v : InitialTensor M) (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal
          |Real.exp (-(earlyLambda D.tangent) * s) *
              earlySeedShapeCoeff (S := S) D.tangent D.charts W s - D.Lfun v| ≤
        ENNReal.ofReal ε * c0NormAt D.g0 v

/-- The uniform scalar expansion follows from the primitive measurement comparison and
the uniform coefficient limits by the triangle inequality. -/
theorem sec13UniformScalarExpansions_of
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (ρ ψ : Sec10Cyl → ℝ)
    (hCoeff : Sec13UniformCoefficientLimits (S := S) D)
    (hMeasure : Sec13ScalarMeasurementData (S := S) D ρ ψ) :
    Sec13UniformScalarExpansions (S := S) D ρ ψ := by
  obtain ⟨C, β, hβ, hC, hθ⟩ := hMeasure.theta_bound
  refine ⟨hMeasure.theta, C, β, hβ, hC, hθ, ?_⟩
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hc := hCoeff.clock_coeff (ε / 2) hε2
  have hm := hMeasure.clock_measure (ε / 2) hε2
  have hs := hCoeff.shape_coeff (ε / 2) hε2
  have hsm := hMeasure.shape_measure (ε / 2) hε2
  filter_upwards [hc, hm, hs, hsm] with s hc hm hs hsm
  intro v W
  have htri : ∀ a b : ℝ,
      ENNReal.ofReal |a + b| ≤ ENNReal.ofReal |a| + ENNReal.ofReal |b| := by
    intro a b
    calc
      ENNReal.ofReal |a + b| ≤ ENNReal.ofReal (|a| + |b|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le a b)
      _ = ENNReal.ofReal |a| + ENNReal.ofReal |b| := by
        rw [ENNReal.ofReal_add (abs_nonneg a) (abs_nonneg b)]
  have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  constructor
  · let A := Real.exp (-s) * earlySeedTimeCoeff (S := S) D.charts W s
    have hEq : Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W + D.Tfun v =
        (Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W + A) +
          (D.Tfun v - A) := by ring
    rw [hEq]
    calc
      ENNReal.ofReal
          |(Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W + A) +
            (D.Tfun v - A)| ≤
          ENNReal.ofReal
              |Real.exp (-s) * sec13ScalarMeasureAt (S := S) D ρ s W + A| +
            ENNReal.ofReal |D.Tfun v - A| := htri _ _
      _ ≤ ENNReal.ofReal (ε / 2) * c0NormAt D.g0 v +
            ENNReal.ofReal (ε / 2) * c0NormAt D.g0 v :=
          add_le_add (by simpa [A] using hm v W)
            (by simpa [A, abs_sub_comm] using hc v W)
      _ = ENNReal.ofReal ε * c0NormAt D.g0 v := by
        rw [← add_mul, hhalf]
  · let L := Real.exp (-(earlyLambda D.tangent) * s) *
      earlySeedShapeCoeff (S := S) D.tangent D.charts W s
    have hEq :
        Real.exp (-(earlyLambda D.tangent) * s) *
            (sec13ScalarMeasureAt (S := S) D ψ s W -
              hMeasure.theta s * sec13ScalarMeasureAt (S := S) D ρ s W) - D.Lfun v =
          (Real.exp (-(earlyLambda D.tangent) * s) *
              (sec13ScalarMeasureAt (S := S) D ψ s W -
                hMeasure.theta s * sec13ScalarMeasureAt (S := S) D ρ s W) - L) +
            (L - D.Lfun v) := by ring
    rw [hEq]
    calc
      ENNReal.ofReal
          |(Real.exp (-(earlyLambda D.tangent) * s) *
                (sec13ScalarMeasureAt (S := S) D ψ s W -
                  hMeasure.theta s * sec13ScalarMeasureAt (S := S) D ρ s W) - L) +
              (L - D.Lfun v)| ≤
          ENNReal.ofReal
              |Real.exp (-(earlyLambda D.tangent) * s) *
                (sec13ScalarMeasureAt (S := S) D ψ s W -
                  hMeasure.theta s * sec13ScalarMeasureAt (S := S) D ρ s W) - L| +
            ENNReal.ofReal |L - D.Lfun v| := htri _ _
      _ ≤ ENNReal.ofReal (ε / 2) * c0NormAt D.g0 v +
            ENNReal.ofReal (ε / 2) * c0NormAt D.g0 v := add_le_add (hsm v W) (hs v W)
      _ = ENNReal.ofReal ε * c0NormAt D.g0 v := by
        rw [← add_mul, hhalf]

/-- `cor:initial-synchronous-observations` from the primitive measurement comparison
and uniform coefficient limits. -/
theorem corInitialSynchronousObservations_of_estimates
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (ρ ψ : Sec10Cyl → ℝ)
    (hCoeff : ∀ D : ProperEarlySeedData (M := M) (S := S) K z,
      IsScalarTestPair D.tangent ρ ψ → Sec13UniformCoefficientLimits (S := S) D)
    (hMeasure : ∀ D : ProperEarlySeedData (M := M) (S := S) K z,
      IsScalarTestPair D.tangent ρ ψ → Sec13ScalarMeasurementData (S := S) D ρ ψ) :
    CorInitialSynchronousObservationsLinearStatement (M := M) (S := S) K z ρ ψ :=
  corInitialSynchronousObservations_of_expansions S K z ρ ψ
    (fun D hTest => sec13UniformScalarExpansions_of D ρ ψ
      (hCoeff D hTest) (hMeasure D hTest))

end GenericTypeI
