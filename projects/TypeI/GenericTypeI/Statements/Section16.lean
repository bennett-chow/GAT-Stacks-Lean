module

public import GenericTypeI.Defs.FurtherComparisons
public import GenericTypeI.Defs.ProjectiveAreaClock
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp

/-!
# Statements of Section 16 (*Further comparisons and consequences*)

This file states the 25 results of Section 16 of `paper/generic-type-i.tex`
(lines 18233--27105) as `def ...Statement : Prop`, on the real Section 14--15 interfaces of
`GenericTypeI.Defs.Marking`:

* `Marking` and `MarkedWitness` (the marking, the chart, the fast terminal kernel, the
  material graph, the functionals `𝓣_b, Λ_b` and their normalization identities);
* `ChartFunctionals` applied to the genuine normalized secant
  `h = (b' - b)/γ` (`sec16Time`, `sec16Shape`);
* `HarmonicComparisonMap` (the harmonic comparison `φ_s` with its PDE energy monotonicity);
* `ReflectedPlaneClass` and `ModTwoClass (OrientationDoubleCover M) 2` (the mod-two plane class);
* the fast endpoint `IsFastCylindricalEndpoint` and the terminal kernel `w.terminal`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 16, lines 18233--27105.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open scoped BigOperators ENNReal Topology Manifold ContDiff

namespace GenericTypeI

/-- The little-`o` statement for real sequences. -/
def Sec16LittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in Filter.atTop, |f j| ≤ ε * g j

section Sec16Statements

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T3Space M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]

local instance sec16MeasurableSpace : MeasurableSpace M := borel M
local instance sec16BorelSpace : BorelSpace M := ⟨rfl⟩

/-! ## Auxiliary objects used by the repaired statements -/

/-- The heat-kernel measure at a pole `(x,t)` on a fixed past slice of the normalized flow of a
marked witness.  This is the `poleKernelMeasure` of the Appendix E statement layer, written for
the normalized flow `b = g/T(g)`; it is used to state the Type II pole-limit hypothesis of
`prop:genuine-type-ii-kernel-count` (`paper/generic-type-i.tex`, lines 26805--26813). -/
noncomputable def sec16PoleKernelMeasure {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (x : M) (t : ℝ) (s : Set.Ico (0 : ℝ) 1) : Measure M :=
  (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
    (w.flow.base.metric s.1)).withDensity
      (fun y => ENNReal.ofReal (w.kernel x t y s.1))

/-- A terminal kernel of the normalized flow of `w` which is a limit of pole kernels
`(x i, t i)` with `t i ↑ 1` and `(1 - t i) |Rm|(x i, t i) → ∞`.  This is the Type II
pole-limit set of `prop:genuine-type-ii-kernel-count`
(`paper/generic-type-i.tex`, lines 26805--26813). -/
def Sec16TypeIIPoleKernel {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (z : TerminalKernel w.flow w.kernel) : Prop :=
  ∃ (x : ℕ → M) (t : ℕ → ℝ),
    (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
      Tendsto t atTop (𝓝 1) ∧
      Tendsto (fun i => (1 - t i) *
        curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
          (w.flow.base.metric 0) (t i) (x i)) atTop atTop ∧
      ∀ (s : Set.Ico (0 : ℝ) 1) (f : M → ℝ), Continuous f →
        Tendsto (fun i => ∫ y, f y ∂(sec16PoleKernelMeasure w (x i) (t i) s))
          atTop (𝓝 (∫ y, f y ∂(z.measure s).toMeasure))

/-- A metric carries a fast reflected endpoint of the fixed marking: a marked witness of that
metric whose terminal kernel has a coherent chart family of reflected cylinder type, and which
is fast in the sense of `IsFastCylindricalEndpoint`.  This is the set measured in the first
conclusion of `paper/generic-type-i.tex`, lines 22576--22583. -/
def Sec16FastReflectedEndpoint (X : CylinderExponents)
    (L : Marking X (M := M))
    (g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  ∃ w : MarkedWitness X L,
    w.metric = g ∧ IsFastCylindricalEndpoint X g ∧
      ∃ kind : CylinderType,
        kind.isReflected ∧ HasCoherentChartFamily X w.flow w.kernel w.terminal kind

/-- A Bryant blow-up of the metric of `w` along poles whose heat kernels converge to the same
terminal kernel `z`.  This links the Bryant sequence to `z`, unlike the bare
`HasBryantBlowUp` predicate (`paper/generic-type-i.tex`, lines 22578--22583). -/
def Sec16BryantBlowUpAlongPoles {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (z : TerminalKernel w.flow w.kernel) : Prop :=
  HasBryantBlowUp w.metric.toMetric ∧
    ∃ (x : ℕ → M) (t : ℕ → ℝ),
      (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        Tendsto t atTop (𝓝 1) ∧
        Tendsto (fun i => (1 - t i) *
          curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
            (w.flow.base.metric 0) (t i) (x i)) atTop atTop ∧
        ∀ (s : Set.Ico (0 : ℝ) 1) (f : M → ℝ), Continuous f →
          Tendsto (fun i => ∫ y, f y ∂(sec16PoleKernelMeasure w (x i) (t i) s))
            atTop (𝓝 (∫ y, f y ∂(z.measure s).toMeasure))

/-- The chart coordinate at time `s` of the central material point of `w`: the point of the
material graph over the base point of the central sphere.  This is a reference material point
that always exists, also on a reflected axis, and its comparison image defines the target
coordinate `t_j` of `cor:original-secants` (`paper/generic-type-i.tex`, lines 25016--25024). -/
noncomputable def sec16CentralChartCoord {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (s : ℝ) : Cylinder :=
  (baseSphere, tensor0Fun (w.graph s) baseSphere)

/-- The axial target coordinate, at time `s`, of the comparison image of the central reference
material point of `w`: `axial (u_s^{-1}(z_ref))`, the `t_j` of `cor:original-secants`
(`paper/generic-type-i.tex`, lines 25016--25024). -/
noncomputable def sec16ComparisonTargetAxial {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (s : ℝ) : ℝ :=
  axial (comp.u_inv s (sec16CentralChartCoord w s))

/-- The normalized axial response coefficient `c_z(v)/c_z(L.tensor)`, the formal
representative in the interface of the paper's coefficient `c_z(v)` of `dx²` in
`Π_λ y(h)/d(h)` (`paper/generic-type-i.tex`, lines 25930--25932 and 26038--26040).  The
marking tensor `L.tensor` is nonzero by `MarkedWitness.response`, so the normalization is
well defined on the marked data. -/
noncomputable def sec16ResponseCoefficient {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w : MarkedWitness X L) (v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : ℝ :=
  w.functionals.shape v / w.functionals.shape L.tensor

/-- The stopped-comparison data `data` is the data of the given comparison map `comp` and the
marked witnesses: its reference metric is the chart metric, its target metric is the rescaled
pullback, and its axial displacement is the comparison image of the central material point. -/
def Sec16StoppedDataOf {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (data : Sec16StoppedData X) : Prop :=
  (∀ s : ℝ, data.Q s = sec16Chart w s) ∧
    (∀ s : ℝ, data.G s =
      scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)) ∧
    (∀ s : ℝ, data.xi s = axial (comp.u_inv s (sec16CentralChartCoord w s)))

/-- The chart error of a harmonic comparison map at time `s`: the `C⁰` size of
`φ_s^*g_1 - Q_0`, the quantity controlled by the map exponent of `lem:signed-long-harmonic`
(`paper/generic-type-i.tex`, lines 16020--16039 and 24401--24404). -/
noncomputable def sec16ComparisonMapError {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (s : ℝ) : ℝ :=
  tensorCNormSup cylinderMetric 0
    ((scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)).toSymmTensor02Field -
      (sec16Chart w s).toSymmTensor02Field)

/-- The clock vector `C_F^♯ = 2 Ric(Q_F) + X(F)` of the decomposition in
`lem:critical-overlap` (`paper/generic-type-i.tex`, lines 24750--24757), with the clock
correction `X(F)` explicit; the correction is constrained below to stay close to `g_S`. -/
noncomputable def sec16ClockTensor (Q : SmoothRiemannianMetric CylinderModel Cylinder)
    (X : CylinderTensor 2) : CylinderTensor 2 :=
  (2 : ℝ) • metricRicci (I := CylinderModel) Q + X

/-- The map-exponent hypothesis of `lem:signed-long-harmonic`: the comparison chart error is at
most `C s^{-Pmap}` from the marking onset.  This is a separate exponent from the chart-accuracy
power `CylinderExponents.P` (`paper/generic-type-i.tex`, lines 24401--24404: "the map exponent
of Lemma~
ef{lem:signed-long-harmonic} satisfies `P>	heta+2`"). -/
def Sec16MapExponent {X : CylinderExponents}
    {L : Marking X (M := M)}
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (Pmap : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s ≥ (L.J : ℝ),
    sec16ComparisonMapError w w' comp s ≤ C * s ^ (-Pmap)

/-- The form-error part `b_u` of the block error of `lem:projection-under-HF`
(`paper/generic-type-i.tex`, lines 16700--16715): the reference and target chart metric errors
and the two velocity-form errors at the block time `u`.  These are the concrete form/velocity
quantities exposed by `Sec16HFHypothesis`. -/
noncomputable def sec16BlockFormError {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} (u : ℝ) : ℝ :=
  CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 u) 2 (sec16Chart w u) cylinderMetric cylinderMetric +
    CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
      (axialTube 1 1 u) 2 (sec16Chart w' u) cylinderMetric cylinderMetric +
    oneFormCNormSupOn (axialTube 1 1 u) 0 (w.velocityForm u) +
    oneFormCNormSupOn (axialTube 1 1 u) 0 (w'.velocityForm u)

/-- The independent-forcing `L²` time norm `ε_u` of the block estimate
`lem:projection-under-HF` (`paper/generic-type-i.tex`, lines 16700--16704):
`(∫_u^{u+1} ∫ |f_s|² dμ̄ ds)^{1/2}`.  This is the paper's `L²` time norm, not a pointwise
supremum. -/
noncomputable def sec16BlockForcing {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} (hHF : Sec16HFHypothesis X L w w') (u : ℝ) : ℝ :=
  Real.sqrt (∫ s in u..u + 1,
    ∫ p : Cylinder, (hHF.forcing s p) ^ 2 ∂cylinderGaussianMeasure)

/-- The block error `b_u + ε_u` of `lem:projection-under-HF`
(`paper/generic-type-i.tex`, line 16701--16703), with the form error and the `L²` forcing as its
two components. -/
noncomputable def sec16BlockError {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} (hHF : Sec16HFHypothesis X L w w') (u : ℝ) : ℝ :=
  sec16BlockFormError (w := w) (w' := w') u + sec16BlockForcing hHF u

/-- The sum `σ_J = ∑_u (b_u + ε_u/d(u))` of the block form errors and of the `L²` independent
forcing divided by `d(u) = γ e^{λu}` (`paper/generic-type-i.tex`, lines 16700--16724), summed
over the integer blocks of `[J,F]`. -/
noncomputable def sec16BlockErrorSum {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} (hHF : Sec16HFHypothesis X L w w') (J F : ℝ) : ℝ :=
  ∑' n : ℕ,
    if J + (n : ℝ) ≤ F then
      sec16BlockFormError (w := w) (w' := w') (J + (n : ℝ)) +
        sec16BlockForcing hHF (J + (n : ℝ)) /
          sec16ScaleFun hHF.gamma (axisLambda L.kind) (J + (n : ℝ))
    else 0

/-- The forward/backward response estimate on `[J,F]` associated with the projection lemma:
both responses are bounded by the block-error sum (`paper/generic-type-i.tex`, lines
23518--23528: "the forward and backward estimates ... hold on `[J,F]`"). -/
def Sec16ForwardBackwardEstimate {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} (hHF : Sec16HFHypothesis X L w w') (J F Cf : ℝ) : Prop :=
  ∀ s ∈ Set.Icc J F,
    |sec16Time w w' hHF.gamma| + |sec16Shape w w' hHF.gamma| ≤
      Cf * (1 + sec16BlockErrorSum hHF J F)

/-! ## 1. Line 18792: a material arc near the central surface -/

/-- Theorem (unnumbered), lines 18792--18812: *A material arc near the central surface*.

Suppose the material point `p'` lies in `F_s({|x| ≤ C₀})` throughout `J ≤ s ≤ H`, and the
chart metric `Q_s = e^s F_s^*g(t_s)` differs from the product by at most `C s^{-P}` in `C²`
on `|x| < C₀+3`, with `P > 1` and `J` sufficiently large.  For a fixed material arc `α` from
`p'` to `p` of physical length `d = length_{g_J}(α)` there are `c, C' > 0`, depending only on
`C₀`, `C`, `P` and a lower bound for `J` (in particular independent of `H`), such that
`e^{H/2}d < c` implies that the arc remains in `F_s({|x| < C₀+2})`, that
`length_{g_s}(α) ≤ C'd`, and that `d_{e^s g_s}(p,p') ≤ C'e^{s/2}d` for `J ≤ s ≤ H`. -/
def Sec16MaterialArcStatement : Prop :=
  ∀ (C0 C P J0 : ℝ), 0 < C0 → 0 < C → 1 < P → 0 < J0 →
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧
      ∀ (X : CylinderExponents) (L : Marking X (M := M))
        (w : MarkedWitness X L) (D : MaterialArcData X L w),
        D.C0 = C0 → D.C = C → D.P = P →
        J0 ≤ D.J → D.J ≤ D.H →
        D.IsNearCentralSurface → IsMaterialPoint X w.chart (L.J : ℝ) (L.cstar : ℝ) D.p' →
        D.IsMaterialArc → (∀ s, Continuous (D.alpha s)) → D.ChartBound →
        Real.exp (D.H / 2) * D.initialLength < c →
          D.RemainsInTube ∧ D.LengthBound C' ∧ D.DistanceBound C'

/-! ## 2. Line 19011: harmonic comparison with a prescribed material point -/

/-- Theorem (unnumbered), lines 19011--19030: *Harmonic comparison with a prescribed
material point*.

Under the assumptions of lines 18491--19011: for `k ≥ 4`, `0 < α < 1`, `K > 1`, `S ≥ 1`,
`δ > 0`, two chart metrics `Q₀, Q₁` that are `δ`-close in `C^{k+3}` on the tube and velocities
of size `≤ δ`, with `S²δ < 1`, there is `C > 0` such that for every initial map `u_S` with the
prescribed material point and the small-distortion bounds there is a smooth solution `u` of
`∂_s u = τ_{Q_1,Q_0}(u) + du(V_1) - V_0∘u` up to `KS`, unique among bounded solutions, each
slice a diffeomorphism, with distortion `≤ C S δ` and `C^{k-1}` closeness `≤ C S δ`. -/
def Sec16HarmonicComparisonMaterialPointStatement : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (α : ℝ), 0 < α → α < 1 → ∀ (K : ℝ), 1 < K →
    ∀ (S δ : ℝ), 1 ≤ S → 0 < δ →
      ∀ (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
        (V0 V1 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
        (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p),
        (∀ (p : Cylinder) (i j : Fin 3),
          cylinderMetric.inner p (frame p i) (frame p j) = if i = j then 1 else 0) →
        (∀ s ∈ Set.Icc S (K * S),
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 1 1) (k + 3) (Q0 s) cylinderMetric cylinderMetric ≤ δ) →
        (∀ s ∈ Set.Icc S (K * S),
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 1 1) (k + 3) (Q1 s) cylinderMetric cylinderMetric ≤ δ) →
        (∀ (s : ℝ) (_hs : s ∈ Set.Icc S (K * S)) (p : Cylinder),
          cylinderMetric.inner p (V0 s p) (V0 s p) ≤ δ ^ 2) →
        (∀ (s : ℝ) (_hs : s ∈ Set.Icc S (K * S)) (p : Cylinder),
          cylinderMetric.inner p (V1 s p) (V1 s p) ≤ δ ^ 2) →
        S ^ 2 * δ < 1 →
          ∃ C : ℝ, 0 < C ∧
            ∀ (y₀ : ℝ) (p' : Cylinder) (uS : Cylinder → Cylinder),
              (huS : ContMDiff CylinderModel CylinderModel ∞ uS) →
              (hiS : ∀ p, Function.Injective (mfderiv CylinderModel CylinderModel uS p)) →
              uS p' = (p'.1, axial p' + y₀) →
              (∀ p : Cylinder, axial p ∉ Set.Icc (-1) 1 →
                uS p = (p.1, axial p + y₀)) →
              (∀ p : Cylinder,
                (riemannianEDistOf cylinderMetric (uS p) (p.1, axial p + y₀)).toReal ≤ δ) →
              (∀ (p : Cylinder) (v : TangentSpace CylinderModel p),
                cylinderMetric.inner (uS p)
                    (mfderiv (I := CylinderModel) (I' := CylinderModel) uS p v)
                    (mfderiv (I := CylinderModel) (I' := CylinderModel) uS p v)
                  ≤ (1 + δ) * cylinderMetric.inner p v v) →
              mapCloseness (k + 1) uS huS hiS ≤ δ →
                ∃ u : ℝ → Cylinder → Cylinder,
                  (∀ s ∈ Set.Icc S (K * S), ContMDiff CylinderModel CylinderModel ∞ (u s)) ∧
                  FastIsHarmonicMapHeatFlow S K Q0 Q1 V0 V1 u ∧
                  (∀ p : Cylinder, u S p = uS p) ∧
                  (∀ s ∈ Set.Icc S (K * S), Function.Bijective (u s) ∧
                    ∀ p : Cylinder, Function.Injective
                      (mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p)) ∧
                  DistortionBound Q0 Q1 u (C * S * δ) ∧
                  (∀ (s : ℝ) (_hs : s ∈ Set.Icc S (K * S))
                    (hsm : ContMDiff CylinderModel CylinderModel ∞ (u s))
                    (him : ∀ p : Cylinder, Function.Injective
                      (mfderiv CylinderModel CylinderModel (u s) p)),
                    mapCloseness (k - 1) (u s) hsm him ≤ C * S * δ) ∧
                  (∀ s ∈ Set.Icc S (K * S),
                    sec16HolderClose α (Q0 s) (Q1 s) (u s) frame (C * S * δ)) ∧
                  (∀ (u' : ℝ → Cylinder → Cylinder),
                    (∀ s ∈ Set.Icc S (K * S),
                      ContMDiff CylinderModel CylinderModel ∞ (u' s)) →
                    FastIsHarmonicMapHeatFlow S K Q0 Q1 V0 V1 u' →
                    (∀ p : Cylinder, u' S p = uS p) → BoundedOnUnitBlocks k α u' →
                    ∀ s ∈ Set.Icc S (K * S), ∀ p : Cylinder, u' s p = u s p)

/-! ## 3. Line 19568: the two-flow implication for first singularities -/

/-- Theorem (unnumbered), lines 19568--19593: *The two-flow implication for first
singularities*.  (H1) every initial metric with a Type II first singularity admits a marked
witness of the marking; (H2) at every reflected such witness the fixed-slab scalar decay
`|R(Q_s) - 1| ≤ C e^{-βs}` holds; (H3) the proper-early-seed conclusions hold on these charts
(they are the `charts`, `graph` and `functionals` fields of `MarkedWitness`).  Then the set of
smooth initial metrics with a Type II first singularity is meagre. -/
def Sec16TwoFlowImplicationStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M)) (β : ℝ),
    0 < β →
      (∀ g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
        HasTypeIISingularity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric →
          ∃ w : MarkedWitness X L, w.metric = g ∧
            FastHasCylindricalTangent X w.flow w.kernel w.terminal) →
      (∀ w : MarkedWitness X L, L.kind.isReflected →
        ∃ C : ℝ, 0 < C ∧ ∀ s ≥ (1 : ℝ),
          ∫ x in cylinderSlab 2,
            (metricScalarAt (I := CylinderModel) (M := Cylinder) (sec16Chart w s) x - 1) ^ 2
              ∂cylinderGaussianMeasure ≤ C * Real.exp (-(2 * β * s))) →
      (∀ w w' : MarkedWitness X L,
        (∀ s ∈ Set.Icc (L.J : ℝ) ((L.J : ℝ) + 1),
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube (L.cstar : ℝ) X.m s) X.k (sec16Chart w s) cylinderMetric cylinderMetric
            ≤ (L.Cstar : ℝ) * s ^ (-X.P)) ∧
        w.functionals.time w.metric.toMetric.toSymmTensor02Field = w.T ∧
        w.functionals.shape w.metric.toMetric.toSymmTensor02Field = 0 ∧
        (∀ ε > 0, ∃ J : ℝ, ∀ s ≥ J,
          ∃ (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
            (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
              (fun t : ℝ => w'.flow.base.metric t)),
            comp.S = s ∧
            SeededCoefficientData χ hχ (witnessChartPullbackAt w s)
              (scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)) ∧
            |seededScalarRemainder s χ hχ w w' comp (1 / 2)| ≤ ε)) →
        IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          HasTypeIISingularity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) g.toMetric}

/-! ## 4. Line 19672: shape after subtracting the reference Ricci tensor -/

/-- Theorem (unnumbered), lines 19672--19723: *Shape after subtracting the reference Ricci
tensor*.  With `λ ∈ {0,½}`, `0 < β < 1-λ`, `D(λ+β) > 1`, `0 < a₀ < min{(E+1-λ)^{-1},
(2E-λ)^{-1}}`, `m ≥ 2`, `P > m+3`, `S = a₀ log(1/γ)`, `H = D log(1/γ)`, there is a modulus
`ω(γ) → 0` such that for small `γ` every harmonic comparison on `[S,H]` keeps the cutoff and
its image in the two charts, the normalized profile of `K(s) = φ_s^*g_1 - Q_0` is at most
`ω(γ)`, and `|𝓣_b(h)| + |Λ_b(h)| ≤ C γ^{D(λ+β)-1} + ω(γ)`. -/
def Sec16ShapeSubtractRicciStatement : Prop :=
  ∀ (lam β D a0 E C P B0 α α0 : ℝ) (m k : ℕ)
    (Kfam : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
    (lam = 0 ∨ lam = 1 / 2) → 0 < β → β < 1 - lam → 1 < D * (lam + β) → 0 < a0 →
      1 < E → a0 * (E + 1 - lam) < 1 → a0 * ((2 : ℝ) * E - lam) < 1 →
        2 ≤ m → m + 3 < P → D < 2 → D / 2 < α → α < 1 →
          (E - 1 / 2) * a0 < 1 - D / 2 → 0 < α0 → α0 < 1 → 0 < B0 → IsCompact Kfam →
        ∃ omega : ℝ → ℝ, Tendsto omega (𝓝 0) (𝓝 0) ∧
          ∀ᶠ γ in 𝓝[>] (0 : ℝ),
            ∀ (X : CylinderExponents)
              (L : Marking X (M := M))
              (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w')
              (comp : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t))
              (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
              (Csharp dx2 gS : CylinderTensor 2) (a b q : ℝ → ℝ) (r : ℝ → CylinderTensor 2)
              (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p),
              w.metric ∈ Kfam → w'.metric ∈ Kfam →
              (∀ (x : Cylinder) (i j : Fin 3),
                cylinderMetric.inner x (frame x i) (frame x j) = if i = j then 1 else 0) →
              sec16NormalizedQ w w' ≤ B0 * γ →
              comp.S = a0 * Real.log (1 / γ) →
              comp.H = D * Real.log (1 / γ) →
              SeededCoefficientData χ hχ (witnessChartPullbackAt w (a0 * Real.log (1 / γ)))
                (scaleMetric (Real.exp (a0 * Real.log (1 / γ)))
                  (Real.exp_pos _) (comp.pulledBack (a0 * Real.log (1 / γ)))) →
              (∀ s ∈ Set.Icc (a0 * Real.log (1 / γ)) (D * Real.log (1 / γ)),
                CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
                  (axialTube (L.cstar : ℝ) X.m s) (k + 3) (sec16Chart w s)
                  cylinderMetric cylinderMetric ≤ C * s ^ (-P)) →
              (∀ s ∈ Set.Icc (a0 * Real.log (1 / γ)) (D * Real.log (1 / γ)),
                Decomposes (fun p => axial p) (comp.pulledBack s) (sec16Chart w s)
                  Csharp dx2 gS (a s) (b s) (q s) (r s)) →
              (∀ s ∈ Set.Icc (a0 * Real.log (1 / γ)) (D * Real.log (1 / γ)),
                sec16HolderClose α0 (sec16Chart w s) (sec16Chart w' s) (fun p => p) frame
                  (C * s ^ (-P))) →
              (∀ s ∈ Set.Icc (a0 * Real.log (1 / γ)) (D * Real.log (1 / γ)),
                l2NormTensor (r s) ≤ C * s ^ (-P) * (γ * Real.exp (lam * s))) →
                |seededScalarRemainder (a0 * Real.log (1 / γ)) χ hχ w w' comp γ| ≤ omega γ ∧
                |sec16Time w w' γ| + |sec16Shape w w' γ| ≤
                  C * γ ^ (D * (lam + β) - 1) + omega γ

/-! ## 5. Line 20122: `lem:two-sums` -/

/-- Lemma (aux) `lem:two-sums`, lines 20122--20144 (with block setup at lines 20095--20117):
*Forward and backward sums on a stopped interval*.

1. **Weighted telescoping and absorption (lines 20128--20140, 20156--20183):**
   On a partitioned stopped interval `[J, F_*]` (`t 0 = J`, `t N = F_*`, `t` monotone) with
   scale `d(s) = γ e^{λs}` (`γ > 0`, `0 ≤ λ ≤ 1`), semigroup `‖flow r‖ ≤ e^{λr}`, and block
   evolution `(v_{j+1}, a_{j+1}) = (flow (t_{j+1} - t_j) v_j, e^{t_{j+1}-t_j} a_j) + (Zv_j, Za_j)`
   with `‖Zv_j‖ + |Za_j| ≤ Cblk * (b_j (‖v_j‖ + |a_j|) + ε_j)` and forcing sum
   `σ_J = ∑_{j < N} (b_j + ε_j / d(t_j))`, there exist `σ₀ > 0` and `C > 0` (depending only on
   `Cblk`) such that `σ_J ≤ σ₀` implies for every partition point `t_m` (`0 ≤ m ≤ N`), with
   `W(s) = d(s) + |a_N| e^{s - F_*}` and `M_J = 1 + ‖v_0‖ / d(J)`:
   `‖v_m‖ + |a_m| ≤ C M_J W(t_m)` and
   `‖v_m - flow (t_m - J) v_0‖ + |a_m - e^{t_m - F_*} a_N| ≤ C M_J σ_J W(t_m)`.

2. **Iterated limit `lim_{J→∞} limsup_{γ↓0} sup σ_J = 0` (lines 20111--20117, 20141--20143):**
   Under the manuscript's block forcing bounds (`P > 1`, `m > 1/2`, `a₀ E < 1`, fixed ratio
   `F/S = Kratio`, `S(γ) = a₀ log(1/γ)`, `S(γ)² δ(γ) → 0` as `γ ↓ 0`, at most `Kmult` partition
   points per unit integer interval), the forcing sum `σ_J` tends to `0` uniformly over all
   stops `F_* ∈ [S, F]` as `γ ↓ 0` followed by `J → ∞`. -/
def LemTwoSumsStatement : Prop :=
  (∀ (Cblk : ℝ), 0 < Cblk →
    ∃ σ0 C : ℝ, 0 < σ0 ∧ 0 < C ∧
      ∀ (𝓗 : Type) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
        (gam lam : ℝ) (flow : ℝ → 𝓗 →L[ℝ] 𝓗)
        (N : ℕ) (t : ℕ → ℝ) (v Zv : ℕ → 𝓗) (a Za b eps : ℕ → ℝ),
        0 < gam → 0 ≤ lam → lam ≤ 1 →
        flow 0 = ContinuousLinearMap.id ℝ 𝓗 →
        (∀ r : ℝ, 0 ≤ r → ‖flow r‖ ≤ Real.exp (lam * r)) →
        (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → ∀ x : 𝓗,
          flow r₁ (flow r₂ x) = flow (r₁ + r₂) x) →
        (∀ j : ℕ, j < N → t j ≤ t (j + 1)) →
        (∀ j : ℕ, j < N → 0 ≤ b j ∧ 0 ≤ eps j) →
        (∀ j : ℕ, j < N →
          v (j + 1) = flow (t (j + 1) - t j) (v j) + Zv j ∧
          a (j + 1) = Real.exp (t (j + 1) - t j) * a j + Za j ∧
          ‖Zv j‖ + |Za j| ≤ Cblk * b j * (‖v j‖ + |a j|) + Cblk * eps j) →
        let σJ := ∑ j ∈ Finset.range N, (b j + eps j / sec16ScaleFun gam lam (t j))
        let W : ℝ → ℝ := fun s =>
          sec16ScaleFun gam lam s + |a N| * Real.exp (s - t N)
        let MJ := 1 + ‖v 0‖ / sec16ScaleFun gam lam (t 0)
        σJ ≤ σ0 →
          (∀ m : ℕ, m ≤ N →
            ‖v m‖ + |a m| ≤ C * MJ * W (t m)) ∧
          (∀ m : ℕ, m ≤ N →
            ‖v m - flow (t m - t 0) (v 0)‖ +
              |a m - Real.exp (t m - t N) * a N| ≤ C * MJ * σJ * W (t m))) ∧
  (∀ (P m E lam a0 Kratio c q Ctail : ℝ) (Kmult : ℕ) (δ : ℝ → ℝ),
    1 < P → 1 / 2 < m → 0 ≤ lam → lam ≤ 1 → 0 < a0 → a0 * E < 1 →
    0 < Kratio → 0 < c → 0 ≤ q → 0 ≤ Ctail →
    Tendsto (fun γ : ℝ => (a0 * Real.log (1 / γ)) ^ 2 * δ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) →
    ∀ ε : ℝ, 0 < ε →
      ∃ J0 : ℝ, 1 ≤ J0 ∧ ∀ J : ℝ, J0 ≤ J →
        ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
          let S := a0 * Real.log (1 / γ)
          let F := Kratio * S
          ∀ (N : ℕ) (t b eps : ℕ → ℝ),
            t 0 = J → t N ≤ F →
            (∀ j : ℕ, j < N → t j ≤ t (j + 1)) →
            (∀ n : ℕ, ((Finset.range N).filter (fun j =>
              (n : ℝ) ≤ t j ∧ t j < (n : ℝ) + 1)).card ≤ Kmult) →
            (∀ j : ℕ, j < N → t j < S →
              b j + eps j / sec16ScaleFun γ lam (t j) ≤
                Ctail * ((t j) ^ (-P) +
                  (1 + t j) ^ q * Real.exp ((E - lam) * t j - c * (t j) ^ (2 * m)))) →
            (∑ j ∈ (Finset.range N).filter (fun j => S ≤ t j),
              (b j + eps j / sec16ScaleFun γ lam (t j))) ≤
              Ctail * (γ * Real.exp (E * S) + F * S * δ γ +
                F * S ^ q * Real.exp (-c * S ^ (2 * m)) / γ) →
            (∑ j ∈ Finset.range N, (b j + eps j / sec16ScaleFun γ lam (t j))) < ε)

/-! ## 6. Line 20902: separation of detected pairs -/

/-- Theorem (unnumbered), lines 20902--20926: *Separation of detected pairs*.  With
`λ = axisLambda L.kind` and `a₀(E+1-λ) < 1`, `a₀(E-1/2) < 1/3`, there are `k, γ₀ > 0` such
that for `0 < γ < γ₀` a marked-arc distance `d_y ≤ k√γ` forces the two functionals of the
genuine secant to miss the lower bound `c`; on a reflected axis with the same plane class the
same holds, and then the original singular times agree.  (The manuscript's conclusion
"detection forces `d_y > k√γ`" is the contrapositive.) -/
def Sec16SeparationDetectedPairsStatement : Prop :=
  ∀ (B0 a0 E c : ℝ),
    0 < B0 → 0 < a0 → 1 < E → a0 * (E - 1 / 2) < 1 / 3 → 0 < c →
      ∀ (X : CylinderExponents)
        (L : Marking X (M := M)),
        a0 * (E + 1 - axisLambda L.kind) < 1 →
      ∃ k γ0 : ℝ, 0 < k ∧ 0 < γ0 ∧
        ∀ (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w') (γ : ℝ),
          0 < γ → γ < γ0 → sec16NormalizedQ w w' ≤ B0 * γ →
            (L.kind.isReflected →
              ∃ (P : ReflectedPlaneClass X L w.chart) (P' : ReflectedPlaneClass X L w'.chart),
                P.planeClass = P'.planeClass) →
            sec16ArcGap w w' ≤ k * Real.sqrt γ →
              |sec16Time w w' γ| + |sec16Shape w w' γ| < c ∧
              (L.kind.isReflected → w'.T = w.T)

/-! ## 7. Line 21407: `prop:short-forward` -/

/-- Proposition `prop:short-forward`, lines 21407--21457: *Uniform comparison at and before
`log(1/γ)`*.  With `κ ≥ 0`, `0 < M < ∞`, `0 < a₀ < 1/(2E+2)`, `S = a₀ℓ`,
`H = ℓ - κ log ℓ`, `ℓ = log(1/γ)`, and `d_y ≤ M√γ ℓ^{κ/2}`, there are `r₀ > 0` and
`ω(r) → 0` such that for `0 < γ ≤ r ≤ r₀` the comparison map of the proper-pair section is
defined on `[S,H]` (it joins at `S` and ends at `H`), takes the support of the even cutoff `χ`
into the chart of the second witness, and the two functionals of the secant together with the
`H`-profile satisfy `|a(H)|/d(H) + |𝓣_b(h₀)| + |Λ_b(h₀)| ≤ ω(r)`, where
`a(H) = timeTranslationCoeff χ hχ Q_H (e^H φ_H^*g_1)` is the projection coefficient of the
cutoff difference on the cutoff Ricci tensor.  The even cutoff profile and its trim are chosen
existentially for the marking, as in the proof; the displayed coefficient is read only when its
denominator is positive, a nondegeneracy conclusion of `LemUniformFastSecants` rather than an
extra geometric hypothesis. -/
def PropShortForwardStatement : Prop :=
  ∀ (κ : ℕ) (Mbound a0 E B0 : ℝ),
    0 < Mbound → 0 < a0 → a0 * (2 * E + 2) < 1 → 0 < B0 → 1 < E →
      ∀ (X : CylinderExponents)
        (L : Marking X (M := M)),
        ∃ (eta : ℝ → ℝ) (ctrim : ℝ) (heta : IsEvenCutoffProfile eta),
          0 < ctrim ∧ ctrim ≤ 1 / 4 ∧
            ∃ r0 : ℝ, 0 < r0 ∧ ∃ omega : ℝ → ℝ,
              Tendsto omega (𝓝 0) (𝓝 0) ∧
                ∀ (r γ : ℝ), 0 < γ → γ ≤ r → r ≤ r0 →
                  ∀ (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w'),
                    let S : ℝ := a0 * Real.log (1 / γ)
                    let χ : Cylinder → ℝ := scaledAxialCutoff eta ctrim S X.m
                    let hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ :=
                      scaledAxialCutoff_smooth heta ctrim S X.m
                    let H : ℝ := Real.log (1 / γ) - κ * Real.log (Real.log (1 / γ))
                    ∃ (comp : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                        (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t)),
                      comp.S = S ∧ comp.H = H ∧ comp.chart0 = w.chart ∧ comp.chart1 = w'.chart ∧
                      ((∀ p : Cylinder, χ p ≠ 0 →
                        ∃ z' : Cylinder, comp.toFun H p = w'.chart H z') →
                      sec16NormalizedQ w w' ≤ B0 * γ →
                      sec16ArcGap w w' ≤ Mbound * Real.sqrt γ *
                        (Real.log (1 / γ)) ^ ((κ : ℝ) / 2) →
                      0 < l2InnerTensor (cutoffRicciTensor χ hχ (sec16Chart w H))
                          cylinderSphereTensor ∧
                      |timeTranslationCoeff χ hχ (sec16Chart w H)
                          (scaleMetric (Real.exp H) (Real.exp_pos H) (comp.pulledBack H))| /
                        sec16ScaleFun γ (axisLambda L.kind) H +
                        (|sec16Time w w' γ| + |sec16Shape w w' γ|) ≤ omega r)

/-! ## 8. Line 21802: comparison on a window about the critical time -/

/-- Theorem (unnumbered), lines 21802--21840: *Comparison on a window about the critical
time*.  For `A, B ≥ 0`, `L > 0`, `M > 0`, there are an integer `m` and `C_L` such that for
every marked pair with `d_y ≤ M√γ (log(1/γ))^B` and every comparison through
`G = ℓ + A log ℓ`, there is a bounded `c_γ`, zero on a signed axis, with
`sup_{|s-ℓ|≤A log ℓ} (|a(s)| + ‖v(s) - c_γ d(s)dx²‖)/d(s) ≤ C_L ℓ^{-L}`, where `a`, `v` are
the coefficients of the comparison profile, and the initial responses `𝓣_b(h₀), Λ_b(h₀)`
tend to zero uniformly as `γ ↓ 0` (recorded as an `ε`-`r₀` bound, not as `C_L ℓ^{-L}`). -/
def Sec16CriticalTimeWindowComparisonStatement : Prop :=
  ∀ (A B L Mbound B0 a0 E : ℝ),
    0 ≤ A → 0 ≤ B → 0 < L → 0 < Mbound → 0 < B0 → 0 < a0 → 1 < E →
    a0 * (2 * E + 2) < 1 →
      ∃ (m : ℕ) (CL : ℝ), 0 < CL ∧
        (∀ ε : ℝ, 0 < ε → ∃ r0 : ℝ, 0 < r0 ∧
          ∀ (γ : ℝ), 0 < γ → γ < r0 →
            ∀ (X : CylinderExponents)
              (Lm : Marking X (M := M))
              (w w' : MarkedWitness X Lm) (_hm : HasMark w) (_hm' : HasMark w') (C : ℝ),
              X.m ≤ m → 0 < C → sec16NormalizedQ w w' ≤ B0 * γ →
              sec16ArcGap w w' ≤ Mbound * Real.sqrt γ * (Real.log (1 / γ)) ^ B →
                |sec16Time w w' γ| + |sec16Shape w w' γ| ≤ ε) ∧
        (∀ (X : CylinderExponents)
          (Lm : Marking X (M := M)),
          ∃ (eta : ℝ → ℝ) (ctrim : ℝ) (heta : IsEvenCutoffProfile eta),
            0 < ctrim ∧ ctrim ≤ 1 / 4 ∧
              ∃ γ0 : ℝ, 0 < γ0 ∧
                ∀ (γ : ℝ), 0 < γ → γ < γ0 →
                  ∀ (w w' : MarkedWitness X Lm) (_hm : HasMark w) (_hm' : HasMark w')
                    (C : ℝ),
                    let S : ℝ := a0 * Real.log (1 / γ)
                    let χ : Cylinder → ℝ := scaledAxialCutoff eta ctrim S X.m
                    let hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ :=
                      scaledAxialCutoff_smooth heta ctrim S X.m
                    X.m ≤ m → 0 < C → sec16NormalizedQ w w' ≤ B0 * γ →
                    sec16ArcGap w w' ≤ Mbound * Real.sqrt γ * (Real.log (1 / γ)) ^ B →
                    ∃ (comp : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                        (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t)),
                      comp.S = S ∧
                      comp.H = Real.log (1 / γ) + A * Real.log (Real.log (1 / γ)) ∧
                      comp.chart0 = w.chart ∧ comp.chart1 = w'.chart ∧
                      ((∀ s ∈ Set.Icc (Real.log (1 / γ) - A * Real.log (Real.log (1 / γ)))
                          (Real.log (1 / γ) + A * Real.log (Real.log (1 / γ))),
                        CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel)
                          (M := Cylinder) (axialTube 1 m s) X.k (sec16Chart w s)
                          cylinderMetric cylinderMetric ≤ C * s ^ (-X.P)) →
                      (∀ s ∈ Set.Icc (Real.log (1 / γ) - A * Real.log (Real.log (1 / γ)))
                          (Real.log (1 / γ) + A * Real.log (Real.log (1 / γ))),
                        0 < l2InnerTensor (cutoffRicciTensor χ hχ (sec16Chart w s))
                          cylinderSphereTensor) ∧
                      ∃ cγ : ℝ, |cγ| ≤ CL ∧ (¬ Lm.kind.isReflected → cγ = 0) ∧
                          sec16IntervalSup (fun s =>
                              (|timeTranslationCoeff χ hχ (sec16Chart w s)
                                  (scaleMetric (Real.exp s) (Real.exp_pos s)
                                    (comp.pulledBack s))| +
                                tensorCNormSup cylinderMetric 0
                                  ((scaleMetric (Real.exp s) (Real.exp_pos s)
                                      (comp.pulledBack s)).toSymmTensor02Field -
                                    (sec16Chart w s).toSymmTensor02Field -
                                    (cγ * sec16ScaleFun γ (axisLambda Lm.kind) s) •
                                      cylinderMetric.toSymmTensor02Field)) /
                              sec16ScaleFun γ (axisLambda Lm.kind) s)
                            (Real.log (1 / γ) - A * Real.log (Real.log (1 / γ)))
                            (Real.log (1 / γ) + A * Real.log (Real.log (1 / γ))) ≤
                            CL * (Real.log (1 / γ)) ^ (-L)))

/-! ## 9. Line 22567: reflected fast kernels; conditional form -/

/-- Theorem (unnumbered), lines 22567--22584: *Reflected fast kernels; conditional form*.
If every fast axially reflected terminal kernel at a finite first singular time has the
coherent charts (R1) for all `m,N,k` orders, including the velocity bound, and satisfies the
projective-area-clock lifespan estimate (R2) of the small-plane paragraph
(`paper/generic-type-i.tex`, lines 14916--14984, encoded by `Sec16ProjectiveAreaClock`), then
the set of smooth metrics admitting such a kernel is meagre; if every terminal kernel which is
a limit of Type II poles is fast, the metrics having a Bryant blow-up along poles converging
to a reflected kernel also form a meagre set. -/
def Sec16ReflectedFastKernelsConditionalStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M)),
      (∀ w : MarkedWitness X L, L.kind.isReflected →
        ∀ (m N k : ℕ) (P : ℝ), 0 < P →
          ∃ (X' : CylinderExponents) (kind : CylinderType),
            X'.m = m ∧ N ≤ X'.k ∧ k ≤ X'.k ∧ P ≤ X'.P ∧ kind.isReflected ∧
              HasCoherentChartFamily X' w.flow w.kernel w.terminal kind) →
      (∀ w : MarkedWitness X L, L.kind.isReflected →
        Sec16ProjectiveAreaClock w.flow) →
        L.kind.isReflected →
        IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
          Sec16FastReflectedEndpoint X L g} ∧
        ((∀ (w : MarkedWitness X L) (z : TerminalKernel w.flow w.kernel),
            Sec16TypeIIPoleKernel w z →
              FastHasCylindricalTangent X w.flow w.kernel z) →
          IsMeagre {g : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
            ∃ (w : MarkedWitness X L) (z : TerminalKernel w.flow w.kernel),
              w.metric = g ∧ Sec16BryantBlowUpAlongPoles w z ∧
                ∃ kind : CylinderType,
                  kind.isReflected ∧ HasCoherentChartFamily X w.flow w.kernel z kind})

/-! ## 10. Line 22605: `lem:bounded-horizon-comparison` -/

/-- Lemma (aux) `lem:bounded-horizon-comparison`, lines 22605--22633: *Comparison on a bounded
horizon*.  Let `0 < T₋ ≤ T₊ < ∞`, `E > 1`, a reflected marking with onset `J₀ ≥ 1` and chart
radius `c_* s^m`, and a derivative order `k`.  There are `c > 0` and `C_k < ∞` (depending only
on the data), and for each `θ_*` a `δ₀(θ_*)>0`, such that for two marked witnesses of lifespan
`T ∈ [T₋,T₊]` with `δ = ‖b'-b‖_{C⁰} ≤ δ₀` there is a harmonic comparison `φ_s` on
`[J₀+1, log(1/θ_*)]` with `φ_s^*g_1 - g_0` bounded by `C_k δ e^{Es}` in `C^k` on
`{|x| ≤ c_* s^m}`, and a time-preserving diffeomorphism `Ψ` with `Ψ_0 = id` whose inverse
solves the harmonic map heat flow: (a) `Ψ` contains `F_s({|x| ≤ 2c s^m}) × {1-e^{-s}}` in
its domain for `J₀+1 ≤ s ≤ s_*`, and contains `M × [0,t]` whenever both flows have
`|Rm| ≤ c δ^{-1/E}` on `[0,t]`. -/
def LemBoundedHorizonComparisonStatement : Prop :=
  ∀ (Tm Tp E J0 : ℝ) (m k : ℕ) (Kfam : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
    0 < Tm → Tm ≤ Tp → 1 < E → 1 ≤ J0 → IsCompact Kfam →
      ∃ (c Ck : ℝ), 0 < c ∧ 0 < Ck ∧
        ∀ (θstar : ℝ), θstar ∈ Set.Ioc 0 (Real.exp (-J0 - 2)) →
          ∃ δ0 : ℝ, 0 < δ0 ∧
            ∀ (δ : ℝ) (X : CylinderExponents)
              (L : Marking X (M := M))
              (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w'),
              L.kind.isReflected → w.metric ∈ Kfam → w'.metric ∈ Kfam →
              (2 : ℝ) < (L.cstar : ℝ) * (J0 : ℝ) ^ m →
              0 < δ → δ ≤ δ0 → sec16Q w w' ≤ δ →
              w.T ∈ Set.Icc Tm Tp → w.T * (1 - θstar) < w'.T →
                ∃ (comp : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                    (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t))
                  (U U' : Set (M × ℝ)) (Ψ Ψinv : M × ℝ → M × ℝ),
                  comp.S = J0 + 1 ∧ comp.H = Real.log (1 / θstar) ∧
                  comp.chart0 = w.chart ∧ comp.chart1 = w'.chart ∧
                  ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ))
                    ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ)) ∞ Ψ ∧
                  ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ))
                    ((𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).prod 𝓘(ℝ, ℝ)) ∞ Ψinv ∧
                  IsOpen U ∧ IsOpen U' ∧
                  Set.MapsTo (fun q : M × ℝ => q.2) U (Set.Icc (0 : ℝ) (1 - θstar)) ∧
                  Set.MapsTo (fun q : M × ℝ => q.2) U' (Set.Icc (0 : ℝ) (1 - θstar)) ∧
                  Set.MapsTo Ψ U U' ∧ Set.MapsTo Ψinv U' U ∧
                  (∀ q ∈ U, Ψinv (Ψ q) = q) ∧ (∀ q ∈ U', Ψ (Ψinv q) = q) ∧
                  (∀ q ∈ U, (Ψ q).2 = q.2) ∧ (∀ q ∈ U', (Ψinv q).2 = q.2) ∧
                  (∀ x : M, (x, 0) ∈ U ∧ Ψ (x, 0) = (x, 0)) ∧
                  (∀ x : M, ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) (1 - θstar) →
                    Ψ (x, u) = (comp.earlierPhys u x, u)) ∧
                  (∀ u ∈ Set.Icc (0 : ℝ) (1 - θstar),
                    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
                        (comp.earlierPhys u) ∧
                      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
                        (comp.earlierPhys_inv u) ∧
                      Function.LeftInverse (comp.earlierPhys_inv u) (comp.earlierPhys u) ∧
                      Function.RightInverse (comp.earlierPhys_inv u) (comp.earlierPhys u)) ∧
                  (∀ u ∈ Set.Icc (0 : ℝ) (1 - θstar),
                    ∃ (frame : (x : M) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
                        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
                      (tau : (x : M) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                        (comp.earlierPhys_inv u x)),
                      IsClosedTensionField (w'.flow.base.metric u) (w.flow.base.metric u)
                        frame (comp.earlierPhys_inv u) tau ∧
                      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                        (fun t' : ℝ => comp.earlierPhys_inv t' x) u
                        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (tau x))) ∧
                  (∀ s ∈ Set.Icc (J0 + 1) (Real.log (1 / θstar)), ∀ p : Cylinder,
                    |axial p| ≤ 2 * c * s ^ m →
                      (w.chart s p, 1 - Real.exp (-s)) ∈ U ∧
                        ∃ z' : Cylinder,
                          Ψ (w.chart s p, 1 - Real.exp (-s)) =
                            (w'.chart s z', 1 - Real.exp (-s))) ∧
                  (∀ t : ℝ, 0 < t → t < 1 →
                    (∀ u ∈ Set.Icc (0 : ℝ) t, ∀ x : M,
                      curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                          (w.flow.base.metric 0) u x ≤ c * δ ^ (-1 / E) ∧
                        curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                          (w'.flow.base.metric 0) u x ≤ c * δ ^ (-1 / E)) →
                      ∀ x : M, ∀ u ∈ Set.Icc (0 : ℝ) t,
                        (x, u) ∈ U ∧ ∃ y : M, Ψ (x, u) = (y, u)) ∧
                  ∀ s ∈ Set.Icc (J0 + 1) (Real.log (1 / θstar)),
                    tensorCNormSup cylinderMetric k
                      ((comp.pulledBack s).toSymmTensor02Field -
                        (sec16Chart w s).toSymmTensor02Field) ≤
                      Ck * δ * Real.exp (E * s)

/-! ## 11. Line 22708: identification on a regular slice -/

/-- Lemma (aux), lines 22708--22718: *Identification on a regular slice*.  There are
`B_* < ∞` and `η₀ > 0` such that for two embeddings of the reflected slab with the same
mod-two class of the central section and `C^{3,α}`-close pulled-back metrics (within `η₀`),
the small odd minimal graphs are the same surface; on the marking interfaces the plane images
of the two `ReflectedPlaneClass`es coincide.  The chart transition `u` is the actual transition
between the two chart coordinates, not the identity. -/
def Sec16RegularSliceIdentificationStatement : Prop :=
  ∃ Bstar η0 : ℝ, 0 < Bstar ∧ 0 < η0 ∧
    ∀ (X : CylinderExponents)
      (L : Marking X (M := M))
      (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w')
      (P : ReflectedPlaneClass X L w.chart) (P' : ReflectedPlaneClass X L w'.chart)
      (lam1 lam2 : ℝ) (α : ℝ)
      (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
      (u u_inv : Cylinder → Cylinder),
      L.kind.isReflected → (hlam1 : 0 < lam1) → (hlam2 : 0 < lam2) →
        lam1 / lam2 ∈ Set.Icc (1 / 2) 2 →
        P.planeClass = P'.planeClass →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 1 Bstar) 3
            (scaleMetric (lam1⁻¹) (inv_pos.mpr hlam1) (sec16Chart w s))
            cylinderMetric cylinderMetric ≤ η0) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 1 Bstar) 3
            (scaleMetric (lam2⁻¹) (inv_pos.mpr hlam2) (sec16Chart w' s))
            cylinderMetric cylinderMetric ≤ η0) →
        ContMDiff CylinderModel CylinderModel ∞ u →
        ContMDiff CylinderModel CylinderModel ∞ u_inv →
        IsLocalDiffeomorph CylinderModel CylinderModel ∞ u →
        Function.LeftInverse u_inv u → Function.RightInverse u_inv u →
        (∀ p : Cylinder, w'.chart 0 (u p) = w.chart 0 p) →
        sec16HolderClose α
          (scaleMetric (lam1⁻¹) (inv_pos.mpr hlam1) (sec16Chart w 0))
          (scaleMetric (lam2⁻¹) (inv_pos.mpr hlam2) (sec16Chart w' 0)) u frame η0 →
        P.planeImage = P'.planeImage ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            w.chart s '' {p : Cylinder | ∃ q : CylinderSphere,
              p = (q, tensor0Fun (w.graph s) q)} =
            w'.chart s '' {p : Cylinder | ∃ q : CylinderSphere,
              p = (q, tensor0Fun (w'.graph s) q)})

/-! ## 12. Line 23509: `lem:projection-under-HF` -/

/-- Lemma (aux) `lem:projection-under-HF`, lines 23509--23529: *Projection estimates under
`(H_F)`*.  With `0 < a₀ < 1/(2E)`, `S = a₀ log(1/γ)`, `S ≤ F ≤ (2/a₀)S`, and Hypothesis
`(H_F)` on `[S,F]` with `δ ≤ C S^{-P}`, `P > 2`, the block-error sum
`σ_J = ∑_u (b_u + ε_u/d(u))` is bounded by the manuscript's expression, uniformly in the
stopping level and the target axial coordinate.  The form error `b_u` is the concrete
metric/velocity form error of the `(H_F)` data and `ε_u` is the `L²` time norm of the forcing,
not a pointwise supremum. -/
def LemProjectionUnderHFStatement : Prop :=
  ∀ (lam E a0 P C c : ℝ) (m : ℕ),
    0 < E → 0 < a0 → a0 < 1 / (2 * E) → 2 < P → 0 < C → 0 < c →
      ∃ J0 Cf : ℝ, 0 < J0 ∧ 0 < Cf ∧
        ∀ (J B0 : ℝ), J0 ≤ J → 0 < B0 →
        ∀ (γ S F δ : ℝ) (X : CylinderExponents)
          (L : Marking X (M := M))
          (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w')
          (hHF : Sec16HFHypothesis X L w w'),
          hHF.gamma = γ → hHF.S = S → hHF.F = F → hHF.δ = δ →
          S = a0 * Real.log (1 / γ) → 0 < γ → γ < 1 → S ≤ F → F ≤ (2 / a0) * S →
          sec16NormalizedQ w w' ≤ B0 * γ → δ ≤ C * S ^ (-P) →
            sec16BlockErrorSum hHF J F ≤
              Cf * (J ^ (1 - P) + γ ^ (1 - a0 * E) + (2 / a0) * S ^ 2 * δ +
                (2 / a0) * S ^ C * Real.exp (-c * S ^ (2 * m)) / γ) +
              Cf * ∑' n : ℕ, (1 + (J + n)) ^ C *
                Real.exp ((E - lam) * (J + n) - c * (J + n) ^ (2 * m)) ∧
            Sec16ForwardBackwardEstimate hHF J F Cf

/-! ## 13. Line 24384: secants from polynomial chart estimates -/

/-- Proposition (aux), lines 24384--24425: *Secants from polynomial chart estimates*.

Fix `p ≥ 0` and `ψ_p(d) = d/(log(e/d))^p`.  For pairs of marked witnesses with normalized
increments converging smoothly to the fixed background tensor `𝔏.tensor`, `γ_j → 0`,
`q_j = ‖g'_j - g_j‖_{C⁰}`, `d_j = |y'_j - y_j|`, the common-order metric and velocity chart
bounds, a common constant, and (under reflection) a common marked plane class.  The map
exponent `Pmap` of `lem:signed-long-harmonic` is a separate parameter with its own chart-error
bound `Sec16MapExponent`, and the paper's condition is `θ + 2 < Pmap`; the chart-accuracy power
`CylinderExponents.P` is not used as the map exponent.  Then
`|𝓣_{b_j}(Δg_j) - ΔT_j| + |Λ_{b_j}(Δg_j)| = o(q_j + ψ_p(d_j))`. -/
def Sec16SecantsPolynomialChartsStatement : Prop :=
  ∀ p : ℝ, 0 ≤ p →
    ∃ θ : ℝ, max p 1 < θ ∧
      ∀ (X : CylinderExponents)
        (L : Marking X (M := M))
        (gstar : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (Tstar : ℝ)
        (w w' : ℕ → MarkedWitness X L) (_hm : ∀ j, HasMark (w j))
        (_hm' : ∀ j, HasMark (w' j)) (γ : ℕ → ℝ) (Pmap : ℝ)
        (comp : (j : ℕ) → HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
          (fun t : ℝ => (w j).flow.base.metric t) (fun t : ℝ => (w' j).flow.base.metric t)),
        θ + 2 < Pmap →
        (∀ j, Sec16MapExponent (w j) (w' j) (comp j) Pmap) →
        (∀ j, (comp j).chart0 = (w j).chart ∧ (comp j).chart1 = (w' j).chart) →
        (∀ j, 0 < γ j) → Tendsto γ atTop (𝓝 0) →
        Tendsto (fun j => (w j).metric) atTop (𝓝 gstar) →
        Tendsto (fun j => (w' j).metric) atTop (𝓝 gstar) →
        Tendsto (fun j => (w j).T) atTop (𝓝 Tstar) →
        Tendsto (fun j => (w' j).T) atTop (𝓝 Tstar) →
        (∀ j, ∀ s ≥ (L.J : ℝ),
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 X.m s) (max X.k (Nat.ceil θ)) (sec16Chart (w j) s)
            cylinderMetric cylinderMetric ≤ (L.Cstar : ℝ) * s ^ (-X.P)) →
        (∀ j, ∀ s ≥ (L.J : ℝ),
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
            (axialTube 1 X.m s) (max X.k (Nat.ceil θ)) (sec16Chart (w' j) s)
            cylinderMetric cylinderMetric ≤ (L.Cstar : ℝ) * s ^ (-X.P)) →
        (∀ j, ∀ s ≥ (L.J : ℝ),
          oneFormCNormSupOn (axialTube 1 X.m s) (max X.k (Nat.ceil θ) - 1)
            ((w j).velocityForm s) ≤ (L.Cstar : ℝ) * s ^ (-X.P)) →
        (∀ j, ∀ s ≥ (L.J : ℝ),
          oneFormCNormSupOn (axialTube 1 X.m s) (max X.k (Nat.ceil θ) - 1)
            ((w' j).velocityForm s) ≤ (L.Cstar : ℝ) * s ^ (-X.P)) →
        (L.kind.isReflected →
          ∀ j : ℕ, ∃ (P : ReflectedPlaneClass X L (w j).chart)
            (P' : ReflectedPlaneClass X L (w' j).chart), P.planeClass = P'.planeClass) →
        Tendsto (fun j => sec16ArcGap (w j) (w' j)) atTop (𝓝 0) →
        (∀ᶠ j in Filter.atTop, 0 ≤ sec16ArcGap (w j) (w' j) ∧
          sec16ArcGap (w j) (w' j) < 1) →
          Sec16LittleO
            (fun j => |sec16TimeDiff (w j) (w' j) - sec16LifespanDiff (w j) (w' j)|
              + |sec16ShapeDiff (w j) (w' j)|)
            (fun j => sec16Q (w j) (w' j) + sec16Psi p (sec16ArcGap (w j) (w' j)))

/-! ## 14. Line 24737: `lem:critical-overlap` -/

/-- Lemma (aux) `lem:critical-overlap`, lines 24737--24758: *Critical mark separation*.

In the setting of `lem:stopped-chart-overlap` on a signed axis replace `d ≤ Cγ^α`,
`α > D/2`, by `d ≤ C₀√γ`, and require `(E-1/2)a₀ < 1/2`.  For all small `γ` the comparison
and cutoff equations hold on `[S, log(1/γ)+U]`; the axial displacement `ξ` and the endpoint
coefficient `a(F)` satisfy the displayed bounds; on every fixed reference slab the inverse
comparison has axial coordinate `x + ξ(F) + o(1)`; and there is the decomposition
`G_F - Q_F = a(F) C_F^♯ + γ e^{F/2} Λ_b(h) x g_S + o_{L²}(γ e^{F/2})`. -/
def LemCriticalOverlapStatement : Prop :=
  ∀ (E a0 C0 U : ℝ) (γ : ℝ) (X : CylinderExponents)
    (L : Marking X (M := M))
    (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w')
    (comp : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t))
    (data : Sec16StoppedData X) (δ B : ℝ),
    0 < E → 0 < a0 → (E - 1 / 2) * a0 < 1 / 2 → 0 < C0 → 0 < γ → γ < 1 →
      data.gamma = γ → data.S = a0 * Real.log (1 / γ) →
      data.H = Real.log (1 / γ) + U → 0 < δ → 0 < B →
      comp.S = data.S → comp.H = data.H →
      Sec16StoppedDataOf w w' comp data →
      sec16ArcGap w w' ≤ C0 * Real.sqrt γ → ¬ L.kind.isReflected →
      (∃ (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
          (Bfull Blin : ℝ → CylinderTensor 2 → CylinderTensor 2)
          (C_B Ccomm Cexp ccomm : ℝ),
        ∀ F ∈ Set.Icc data.S data.H,
          CutoffEquations X.m χ hχ data.Q data.G data.ctrim data.S F
            Bfull Blin C_B δ Ccomm Cexp ccomm) →
          ∃ CJ : ℝ, 0 < CJ ∧
            sec16IntervalSup (fun s => |data.xi s|) data.S data.H ≤
              CJ * Real.exp (U / 2) *
                (sec16ArcGap w w' / Real.sqrt γ +
                  γ ^ (1 / 2 - (E - 1 / 2) * a0) + Real.sqrt γ * Real.log (1 / γ)) +
                (L.Cstar : ℝ) * data.S * δ + (L.Cstar : ℝ) * data.S ^ (-X.P) ∧
            (∀ F ∈ Set.Icc (data.S + 4) data.H,
              |data.aF F| ≤ (L.Cstar : ℝ) * data.S * δ) ∧
            (∀ ε > 0, ∀ᶠ γ' in 𝓝[>] (0 : ℝ),
              ∀ (data' : Sec16StoppedData X)
                (comp' : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                  (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t)),
                data'.gamma = γ' → data'.S = a0 * Real.log (1 / γ') →
                data'.H = Real.log (1 / γ') + U → comp'.S = data'.S →
                comp'.H = data'.H → Sec16StoppedDataOf w w' comp' data' →
                ∀ F ∈ Set.Icc data'.S data'.H,
                  ∃ (X r : CylinderTensor 2),
                    Decomposes (fun p => axial p) (data'.G F) (data'.Q F)
                      (sec16ClockTensor (data'.Q F) X)
                      cylinderDx2Tensor cylinderSphereTensor (data'.aF F) 0
                      (γ' * Real.exp (F / 2) * sec16Shape w w' γ') r ∧
                    l2InnerTensor (X - cylinderSphereTensor) (X - cylinderSphereTensor) ≤
                      (ε * γ' * Real.exp (F / 2)) ^ 2 ∧
                    l2InnerTensor r r ≤ (ε * γ' * Real.exp (F / 2)) ^ 2) ∧
            (∀ ε > 0, ∀ᶠ γ' in 𝓝[>] (0 : ℝ),
              ∀ (data' : Sec16StoppedData X)
                (comp' : HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                  (fun t => w.flow.base.metric t) (fun t => w'.flow.base.metric t)),
                data'.gamma = γ' → data'.S = a0 * Real.log (1 / γ') →
                data'.H = Real.log (1 / γ') + U → comp'.S = data'.S →
                comp'.H = data'.H → Sec16StoppedDataOf w w' comp' data' →
                ∀ F ∈ Set.Icc data'.S data'.H, ∀ p : Cylinder, |axial p| ≤ B →
                  |axial (comp'.u_inv F p) - (axial p + data'.xi F)| ≤ ε)

/-! ## 15. Line 24866: `cor:original-secants` -/

/-- Corollary `cor:original-secants`, lines 24866--24929: *First-order constraints on two
singular times*.  For a sequence of marked pairs with `q_j = ‖g'_j - g_j‖_{C⁰} → 0` and
`d_j = |y'_j - y_j| → 0`, put `L_j = q_j + d_j²`, `Δg_j = g'_j - g_j`,
`ΔT_j = T'_j - T_j`.  Then `ΔT_j = 𝓣_{b_j}(Δg_j) + o(L_j)` and
`Λ_{b_j}(Δg_j) = o(L_j)`; on the reflected quotient or for `d_j = o(√(q_j+|ΔT_j|))` the
errors are `o(q_j)`; on a signed axis the cubic coefficients of the two charts converge and
their product with the axial target coordinate of the comparison image of the central material
point tends to zero.  The cubic conclusions are signed-axis only, as in the paper. -/
def CorOriginalSecantsStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M))
    (gstar : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (Tstar : ℝ)
    (w w' : ℕ → MarkedWitness X L) (_hm : ∀ j, HasMark (w j))
    (_hm' : ∀ j, HasMark (w' j)) (Lq : ℕ → ℝ)
    (comp : (j : ℕ) → HarmonicComparisonMap (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (fun t => (w j).flow.base.metric t) (fun t => (w' j).flow.base.metric t)),
    (∀ j, 0 < Lq j) →
    (∀ j, Lq j = sec16Q (w j) (w' j) + sec16ArcGap (w j) (w' j) ^ 2) →
    (∀ j, (comp j).S = X.a0 * Real.log (1 / (Lq j + |sec16LifespanDiff (w j) (w' j)|))) →
    (∀ j, (comp j).H = Real.log (1 / (Lq j + |sec16LifespanDiff (w j) (w' j)|))) →
    (∀ j, (comp j).chart0 = (w j).chart ∧ (comp j).chart1 = (w' j).chart) →
    Tendsto (fun j => (w j).metric) atTop (𝓝 gstar) →
    Tendsto (fun j => (w' j).metric) atTop (𝓝 gstar) →
    Tendsto (fun j => (w j).T) atTop (𝓝 Tstar) →
    Tendsto (fun j => (w' j).T) atTop (𝓝 Tstar) →
    Tendsto (fun j => sec16Q (w j) (w' j)) atTop (𝓝 0) →
    Tendsto (fun j => sec16ArcGap (w j) (w' j)) atTop (𝓝 0) →
      Sec16LittleO
          (fun j => |sec16TimeDiff (w j) (w' j) - sec16LifespanDiff (w j) (w' j)|
            + |sec16ShapeDiff (w j) (w' j)|)
          (fun j => sec16Q (w j) (w' j) + sec16ArcGap (w j) (w' j) ^ 2) ∧
        (∀ ε > 0, ∀ᶠ j in Filter.atTop,
          |sec16TimeDiff (w j) (w' j) - sec16LifespanDiff (w j) (w' j)| ≤
            ε * (sec16Q (w j) (w' j) + sec16ArcGap (w j) (w' j) ^ 2)) ∧
        ((L.kind.isReflected ∨
            Tendsto (fun j => sec16ArcGap (w j) (w' j) /
              Real.sqrt (sec16Q (w j) (w' j) + |sec16LifespanDiff (w j) (w' j)|))
              atTop (𝓝 0)) →
          Sec16LittleO
            (fun j => |sec16TimeDiff (w j) (w' j) - sec16LifespanDiff (w j) (w' j)|
              + |sec16ShapeDiff (w j) (w' j)|)
            (fun j => sec16Q (w j) (w' j))) ∧
        ((¬ L.kind.isReflected) →
          Tendsto (fun j =>
              sec16CubicCoeffAt (w j) (Real.log (1 / (Lq j +
                |sec16LifespanDiff (w j) (w' j)|))) -
              sec16CubicCoeffAt (w' j) (Real.log (1 / (Lq j +
                |sec16LifespanDiff (w j) (w' j)|)))) atTop (𝓝 0)) ∧
        ((¬ L.kind.isReflected) →
          Tendsto (fun j =>
              sec16CubicCoeffAt (w' j) (Real.log (1 / (Lq j +
                |sec16LifespanDiff (w j) (w' j)|))) *
              sec16ComparisonTargetAxial (w j) (w' j) (comp j)
                (Real.log (1 / (Lq j + |sec16LifespanDiff (w j) (w' j)|)))) atTop (𝓝 0)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ j in Filter.atTop,
          |sec16LifespanDiff (w j) (w' j)| ≤ C * Lq j) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ j,
          |sec16ComparisonTargetAxial (w j) (w' j) (comp j)
            (Real.log (1 / (Lq j + |sec16LifespanDiff (w j) (w' j)|)))| ≤ C) ∧
        ((∀ j, (w' j).T = (w j).T) →
          Sec16LittleO
            (fun j => |sec16TimeDiff (w j) (w' j)| + |sec16ShapeDiff (w j) (w' j)|)
            (fun j => Lq j))

/-! ## 16. Line 25220: `cor:line-replacements` -/

/-- Corollary `cor:line-replacements`, lines 25220--25241: *Exceptional parameters in a smooth
family*.  Let `G : Ω → Met(M)` be a smooth family, `k ≥ 1`, and at each parameter a marked
pair `w u, w' u` with `(w u).metric = G u`.  The parameters at which the shape functional of
the pair is nonzero are contained in countably many Lipschitz graphs over `(k-1)`-planes;
those at which the time functional is nonzero are contained in a countable union of compact
sets of zero `(k-1/2)`-dimensional Hausdorff measure. -/
def CorLineReplacementsStatement : Prop :=
  ∀ (k : ℕ) (Ω : Set (Fin k → ℝ))
    (G : (Fin k → ℝ) → Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (X : CylinderExponents)
    (L : Marking X (M := M))
    (w w' : (Fin k → ℝ) → MarkedWitness X L) (γ : (Fin k → ℝ) → ℝ)
    (e : Fin k → ℝ) (dShape dTime : (Fin k → ℝ) → ℝ),
    1 ≤ k → IsOpen Ω → Continuous G → e ≠ 0 →
      (∀ u ∈ Ω, (w u).metric = G u) → (∀ u ∈ Ω, 0 < γ u) →
      (∀ u ∈ Ω, 0 < (w u).T) →
      (∀ u ∈ Ω, FastHasCylindricalTangent X (w u).flow (w u).kernel (w u).terminal) →
      (∀ u ∈ Ω,
        HasDerivAt (fun t : ℝ => sec16Shape (w (u + t • e)) (w' (u + t • e))
          (γ (u + t • e))) (dShape u) 0) →
      (∀ u ∈ Ω,
        HasDerivAt (fun t : ℝ => sec16TimeDiff (w (u + t • e)) (w' (u + t • e)))
          (dTime u) 0) →
        sec16LipschitzGraphCover k {u : Fin k → ℝ | u ∈ Ω ∧ dShape u ≠ 0} ∧
          sec16HausdorffNullCover ((k : ℝ) - 1 / 2)
            {u : Fin k → ℝ | u ∈ Ω ∧ dTime u ≠ 0}

/-! ## 17. Line 25401: `cor:fixed-flow-cubic-endpoints` -/

/-- Corollary `cor:fixed-flow-cubic-endpoints`, lines 25401--25406: *Counting endpoints with a
nonzero cubic coefficient*.  On one fixed closed flow, the set of signed fast cylindrical
terminal kernels with nonzero cubic coefficient is at most countable. -/
def CorFixedFlowCubicEndpointsStatement : Prop :=
  ∀ (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (X : CylinderExponents)
    (L : Marking X (M := M)),
    Countable {p : (w : MarkedWitness X L) × TerminalKernel w.flow w.kernel //
      p.1.metric = g0 ∧ sec16CubicCoeffAt p.1 (L.J) ≠ 0}

/-! ## 18. Line 25459: `prop:reflected-plane-lipschitz` -/

/-- Proposition (aux) `prop:reflected-plane-lipschitz`, lines 25459--25476: *Lipschitz
dependence of a reflected material plane*.  For two reflected witnesses with the same plane
class, the Hausdorff distance of the plane images is at most `C` times the `C⁰` distance of the
initial metrics. -/
def PropReflectedPlaneLipschitzStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M)),
    ∃ q0 C : ℝ, 0 < q0 ∧ 0 < C ∧
      ∀ (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w')
        (P : ReflectedPlaneClass X L w.chart) (P' : ReflectedPlaneClass X L w'.chart),
        L.kind.isReflected → P.planeClass = P'.planeClass →
        sec16NormalizedQ w w' ≤ q0 →
          (letI : MetricSpace M := inducedMetricSpace
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) L.background;
            Metric.hausdorffDist P.planeImage P'.planeImage) ≤ C * sec16NormalizedQ w w'

/-! ## 19. Line 25591: `prop:marked-kernel-continuity` -/

/-- Proposition (aux) `prop:marked-kernel-continuity`, lines 25591--25617: *Terminal measures
on a fixed earlier slice*.  For a fixed regular time `u < 1`, two marked terminal kernels
`z, z'` of `b, b'` satisfy, whenever `max(u, 1-e^{-J}) < t < 1`,
`W_{1,g_bg}(ν_{z;u}, ν_{z';u}) ≤ C√(1-t) + ω_{u,t}(d∞(b,b')) + C_{u,t} d_y`. -/
def PropMarkedKernelContinuityStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M)) (u : ℝ),
    ∃ (C : ℝ) (Ctfun : ℝ → ℝ),
      0 < C ∧ (∀ t : ℝ, 0 < Ctfun t) ∧
      ∃ omega : ℝ → ℝ → ℝ → ℝ,
        (∀ u t : ℝ, Tendsto (omega u t) (𝓝 0) (𝓝 0)) ∧
          ∀ (w w' : MarkedWitness X L) (_hm : HasMark w) (_hm' : HasMark w') (J t : ℝ),
            max u (1 - Real.exp (-J)) < t → t < 1 → u ∈ Set.Ico (0 : ℝ) 1 →
              (letI : MetricSpace M := inducedMetricSpace
                (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) L.background;
                wassersteinOne ((w.terminal).measureVal u) ((w'.terminal).measureVal u)) ≤
                ENNReal.ofReal (C * Real.sqrt (1 - t)) +
                  ENNReal.ofReal (omega u t (sec16NormalizedQ w w')) +
                  ENNReal.ofReal (Ctfun t * sec16ArcGap w w')

/-! ## 20. Line 25798: `prop:fast-kernel-closure` -/

/-- Proposition (aux) `prop:fast-kernel-closure`, lines 25798--25806: *Limits of selected fast
kernels*.  A limit of fast cylindrical terminal kernels is fast and has the same cylindrical
action.  In the signed case the limiting point of the marked arc belongs to its material
surface; in the reflected case its plane has the original marked class. -/
def PropFastKernelClosureStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M))
    (w : MarkedWitness X L) (wi : ℕ → MarkedWitness X L),
    Tendsto (fun i => (wi i).metric) atTop (𝓝 w.metric) →
    Tendsto (fun i => (wi i).T) atTop (𝓝 w.T) →
    (∀ i, FastHasCylindricalTangent X (wi i).flow (wi i).kernel (wi i).terminal) →
    (∀ (s : Set.Ico (0 : ℝ) 1) (f : M → ℝ), Continuous f →
      Tendsto (fun i => ∫ y, f y ∂((wi i).terminal.measure s).toMeasure) atTop
        (𝓝 (∫ y, f y ∂(w.terminal.measure s).toMeasure))) →
      ∃ kind : CylinderType,
        FastHasCylindricalTangent X w.flow w.kernel w.terminal ∧
          HasCoherentChartFamily X w.flow w.kernel w.terminal kind ∧
          (∀ᶠ i in Filter.atTop,
            HasCoherentChartFamily X (wi i).flow (wi i).kernel (wi i).terminal kind) ∧
          (¬ L.kind.isReflected →
            ∀ (sa : SignedAxisData M) (_hsa : L.signed = some sa) (y : ℕ → ℝ) (y0 : ℝ),
              (∀ i, (wi i).mark_arc = some (y i)) → Tendsto y atTop (𝓝 y0) →
                w.mark_arc = some y0 ∧
                  IsMaterialPoint X w.chart (L.J : ℝ) (L.cstar : ℝ) (sa.ambientArc y0)) ∧
          (L.kind.isReflected →
            ∀ r : ReflectedAxisData M, L.reflected = some r →
              ∃ P : ReflectedPlaneClass X L w.chart, P.planeClass = r.planeClass)

/-! ## 21. Line 25922: `prop:marked-response-continuity` -/

/-- Proposition (aux) `prop:marked-response-continuity`, lines 25922--25939: *Linear responses
at limits of marked endpoints*.  For a convergent sequence of marked witnesses and secants,
the responses converge pointwise and in the operator norm on continuous initial tensors, the
signed value of `Λ` converges on a reflected axis, the sign is eventually the sign of the
limit, and a common lower bound on `|Λ|` passes to the limit.  The paper's coefficient
`c_z(v)` is represented by the normalized coefficient
`sec16ResponseCoefficient w v = Λ_z(v)/Λ_z(L.tensor)`.

**Chart-tied functionals.**  `MarkedWitness.functionals` is now tied to `w.chart` via
`IsChartResponseFunctionals`, so scaling `functionals.shape` while fixing `chart` is blocked
whenever a Lichnerowicz-heat solution exists (see `isChartResponseFunctionals_scale_shape_eq_one`
and `GenericTypeI/FurtherComparisons/LineReplacements.lean`).  `ChartFunctionals` carries
`(time, shape, reflectedCoeff)` (with `reflectedCoeff` pinned by `IsChartResponseFunctionals`
and `sec16ResponseCoefficient w v = Λ_z(v)/Λ_z(L.tensor)`). -/
def PropMarkedResponseContinuityStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M))
    (w : MarkedWitness X L) (wi : ℕ → MarkedWitness X L)
    (v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (vi : ℕ → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
    Tendsto (fun i => tensorCNormSup L.background 0
        ((wi i).metric.toMetric.toSymmTensor02Field -
          w.metric.toMetric.toSymmTensor02Field)) atTop (𝓝 0) →
      Tendsto (fun i => tensorCNormSup L.background 0 (vi i - v)) atTop (𝓝 0) →
      Tendsto (fun i => (wi i).functionals.time v) atTop (𝓝 (w.functionals.time v)) ∧
        Tendsto (fun i => (wi i).functionals.shape v) atTop (𝓝 (w.functionals.shape v)) ∧
        Tendsto (fun i => |(wi i).functionals.shape v|) atTop (𝓝 |w.functionals.shape v|) ∧
        Tendsto (fun i => (wi i).functionals.time (vi i)) atTop (𝓝 (w.functionals.time v)) ∧
        Tendsto (fun i => (wi i).functionals.shape (vi i)) atTop (𝓝 (w.functionals.shape v)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
          ∀ A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
            |((wi i).functionals.time - w.functionals.time) A| ≤
              ε * tensorCNormSup L.background 0 A ∧
            |((wi i).functionals.shape - w.functionals.shape) A| ≤
              ε * tensorCNormSup L.background 0 A) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
          |(wi i).functionals.time A| ≤ C * tensorCNormSup L.background 0 A ∧
          |(wi i).functionals.shape A| ≤ C * tensorCNormSup L.background 0 A) ∧
        (L.kind.isReflected →
          Tendsto (fun i => (wi i).functionals.shape v) atTop (𝓝 (w.functionals.shape v))) ∧
        Tendsto (fun i => sec16ResponseCoefficient (wi i) v) atTop
          (𝓝 (sec16ResponseCoefficient w v)) ∧
        Tendsto (fun i => sec16ResponseCoefficient (wi i) (vi i)) atTop
          (𝓝 (sec16ResponseCoefficient w v)) ∧
        (0 < w.functionals.shape L.tensor →
          ∀ᶠ i in Filter.atTop, 0 < (wi i).functionals.shape L.tensor) ∧
        (∀ n : ℕ, (∀ i, 1 / ((n : ℝ) + 1) <
            |(wi i).functionals.shape v|) →
          1 / ((n : ℝ) + 1) ≤ |w.functionals.shape v|)

/-! ## 22. Line 26097: `prop:uniform-closed-cover` -/

/-- Proposition (aux) `prop:uniform-closed-cover`, lines 26097--26109: *Closed exceptional sets
in the uniform norm*.  The marked metrics lie in countably many closed sets of
`SymmTensor02Field I M`, each null on every affine line in a nonzero direction. -/
def PropUniformClosedCoverStatement : Prop :=
  ∀ (X : CylinderExponents)
    (L : Marking X (M := M)),
    sec16UniformClosedCover {A : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
      ∃ hpos : IsPosDefTensor02 A,
        IsFastCylindricalEndpoint X (A.toMet hpos) ∧
          ∃ w : MarkedWitness X L, w.metric = A.toMet hpos}

/-! ## 23. Line 26383: `cor:small-perturbations` -/

/-- Corollary `cor:small-perturbations`, lines 26383--26393: *Small random perturbations of
the initial metric*.  In every neighborhood of `0` in `𝓔 = C^∞(M; Sym²T^*M)` and for every
initial metric `w`, there is a compactly supported Borel probability `μ` supported where
`w + v` is a metric, such that the set of `v` for which `w + v` has a Type II first
singularity has `μ`-measure zero. -/
def CorSmallPerturbationsStatement : Prop :=
  letI : MeasurableSpace (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
    borel (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
  ∀ (w : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (U : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
    U ∈ 𝓝 (0 : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) →
      ∃ (μ : Measure (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
        (Kset : Set (SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)),
        IsProbabilityMeasure μ ∧ IsCompact Kset ∧ μ Ksetᶜ = 0 ∧ Kset ⊆ U ∧
          (∀ v ∈ Kset, IsPosDefTensor02 (w + v)) ∧
          μ {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
            ∃ hpos : IsPosDefTensor02 (w + v),
              HasTypeIISingularity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
                ((w + v).toMet hpos).toMetric} = 0

/-! ## 24. Line 26490: `cor:joint-fast-responses` -/

/-- Corollary `cor:joint-fast-responses`, lines 26490--26523: *Simultaneous time and axial
responses*.  For `r` distinct fast cylindrical terminal kernels of one flow with their
functionals `𝓣_i, Λ_i`, the joint map is onto `ℝ^{2r}` and has a linear right inverse taking
values in the smooth `g(0)`-divergence-free tensors; in the setting of `cor:original-secants`
with `r` reflected endpoints the functionals satisfy the stated `o(q_j)` constraints, and when
the lifespans agree all `2r` time and axial functionals are `o(q_j)`. -/
def CorJointFastResponsesStatement : Prop :=
  (∀ (r : ℕ) (X : CylinderExponents)
    (L : Marking X (M := M))
    (w : Fin r → MarkedWitness X L)
    (frame : (x : M) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
    (hr : 1 ≤ r) →
    (hframe : ∀ (x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩).metric.toMetric.inner x
        (frame x i) (frame x j) = if i = j then 1 else 0) →
    (hfast : ∀ i : Fin r, FastHasCylindricalTangent X (w i).flow (w i).kernel (w i).terminal) →
    (hcommon : ∀ i : Fin r,
      (w i).metric = (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩).metric) →
    (hdistinct : ∀ i j : Fin r, i ≠ j → w i ≠ w j) →
      let i₀ : Fin r := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩
      let joint : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M → (Fin r → ℝ × ℝ) :=
        fun h i => ((w i).functionals.time h, (w i).functionals.shape h)
      Function.Surjective joint ∧
        (∀ (c d : Fin r → ℝ),
          (∀ h : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
            (∑ i : Fin r, c i * (w i).functionals.shape h) +
              (∑ i : Fin r, d i * ((w i).functionals.time h -
                (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩).functionals.time h)) = 0) →
          (∀ i : Fin r, c i = 0) ∧ (∀ i : Fin r, d i = 0)) ∧
        ∃ rightInverse : (Fin r → ℝ) → (Fin r → ℝ) →
            SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
          (∀ (cT cL : Fin r → ℝ) (i : Fin r),
            (w i).functionals.time (rightInverse cT cL) = cT i ∧
              (w i).functionals.shape (rightInverse cT cL) = cL i) ∧
          (∀ (cT cT' cL cL' : Fin r → ℝ),
            rightInverse (cT + cT') (cL + cL') =
              rightInverse cT cL + rightInverse cT' cL') ∧
          (∀ (a : ℝ) (cT cL : Fin r → ℝ),
            rightInverse (a • cT) (a • cL) = a • rightInverse cT cL) ∧
          (∀ (cT cL : Fin r → ℝ),
            sec16DivFree (w i₀).metric.toMetric frame (rightInverse cT cL))) ∧
  (∀ (r : ℕ) (X : CylinderExponents)
    (L : Marking X (M := M))
    (w w' : ℕ → Fin r → MarkedWitness X L) (q : ℕ → ℝ),
    (hr : 1 ≤ r) → L.kind.isReflected →
    (∀ j i, HasMark ((w j) i)) → (∀ j i, HasMark ((w' j) i)) →
    (∀ j, 0 < q j) →
    (∀ j i, q j = sec16Q ((w j) i) ((w' j) i)) →
    (∀ i : Fin r,
      Tendsto (fun j => sec16Q ((w j) i) ((w' j) i)) atTop (𝓝 0)) →
    (∀ i : Fin r,
      Tendsto (fun j => sec16ArcGap ((w j) i) ((w' j) i)) atTop (𝓝 0)) →
      (∀ i : Fin r,
        Sec16LittleO (fun j => |sec16ShapeDiff ((w j) i) ((w' j) i)|) q) ∧
      (∀ i : Fin r, i ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩ →
        Sec16LittleO
          (fun j => |sec16TimeDiff ((w j) i) ((w' j) i) -
            sec16TimeDiff ((w j) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩)
              ((w' j) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩)|) q) ∧
      ((∀ j i, ((w' j) i).T = ((w j) i).T) →
        ∀ i : Fin r,
          Sec16LittleO (fun j => |sec16TimeDiff ((w j) i) ((w' j) i)|) q))

/-! ## 25. Line 26805: `prop:genuine-type-ii-kernel-count` -/

/-- Proposition `prop:genuine-type-ii-kernel-count`, lines 26805--26818: *Counting limiting
kernels of Type II poles on one flow*.  Consider a fixed closed flow with finite first singular
time `T` (represented by a marked witness of metric `g0`).  Suppose every terminal kernel which
is a limit of poles `(p_i,t_i)`, `t_i ↑ T`, with `(T-t_i)|Rm|(p_i,t_i) → ∞`, admits a single
smooth family of charts with the estimates of Theorem `thm:survivor-fast-charts`.  Then at most
countably many terminal kernels are limits of such poles.  Fix one fast chart and a choice of
sign on each signed axis for these kernels; a residual set of smooth initial tensors `v`
satisfies `Λ_z(v) ≠ 0` at every one of the chosen kernels. -/
def PropGenuineTypeIIKernelCountStatement : Prop :=
  ∀ (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (X : CylinderExponents)
    (L : Marking X (M := M)),
    (∀ (w : MarkedWitness X L) (z : TerminalKernel w.flow w.kernel),
      w.metric = g0 → Sec16TypeIIPoleKernel w z →
        ∃ kind : CylinderType, HasCoherentChartFamily X w.flow w.kernel z kind) →
      Countable {p : (w : MarkedWitness X L) × TerminalKernel w.flow w.kernel //
        p.1.metric = g0 ∧ Sec16TypeIIPoleKernel p.1 p.2} ∧
      (∀ (Z : Set ((w : MarkedWitness X L) × TerminalKernel w.flow w.kernel)),
        (∀ p ∈ Z, p.1.metric = g0 ∧ Sec16TypeIIPoleKernel p.1 p.2) →
        Countable Z →
          IsMeagre {v : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M |
            ∀ p ∈ Z, p.1.functionals.shape v ≠ 0}ᶜ)

end Sec16Statements

end GenericTypeI
