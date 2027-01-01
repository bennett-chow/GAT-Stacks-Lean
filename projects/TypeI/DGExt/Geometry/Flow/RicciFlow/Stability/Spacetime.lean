module

public import DifferentialGeometry.Geometry.Boundary.SublevelMetric
public import DifferentialGeometry.Topology.Morse.Rearrangement.NegDual
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Metric.Completeness.PseudoEMetric
public import DifferentialGeometry.Geometry.Metric.Distance.Defs
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Curvature
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Geometry.Metric.CkCloseness
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling.Defs
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Restriction
public import DifferentialGeometry.Geometry.Metric.OnDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Stability

/-! ## Bamler--Kleiner Ricci flow spacetimes

This file formalizes Definition 5.1 (Ricci flow spacetimes), Definition 5.3
(completeness), Definition 5.5 (geometric closeness), Definition 5.6
(canonical neighborhoods) and Definition 6.1 (curvature scale) of
Bamler--Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
Acta Math. 228 (2022), using the arXiv v2 numbering of the source file
`sources/BK/src-1709.04122v2/uniqueness.tex`.

A Ricci flow spacetime is represented by an ambient boundaryless smooth
4-manifold `X` (the paper's `𝓜` together with a small collar on the negative
time side), a smooth time function `time : X → ℝ`, a smooth time vector field
`timeVec`, and a smooth Riemannian metric `metric` on `X`.  The spacetime
itself is the closed region `{x | 0 ≤ time x}`; its boundary is exactly the
initial slice `{x | time x = 0}`.  For `t ≥ 0` the time-`t` slice is the
regular level set `{x | time x = t}`, equipped with the metric induced by
`metric` (Definition 5.1(5)).  The ambient metric is the canonical extension
`g + dt ⊗ dt` of the spatial metric: it is uniquely determined by the spatial
metric together with `time` and `timeVec`, and the conditions
`metric.inner x (timeVec x) v = 0` for spatial `v` and
`metric.inner x (timeVec x) (timeVec x) = 1` state precisely that this is the
case.  This makes every clause of Definition 5.1 representable without
boundary-manifold boilerplate and without losing information.

BK's algebraic curvature constant is fixed once for the whole paper
(Definition 6.1, arXiv v2 line 1186).  This file proves the bound for
`c_0 = 1/10` (`BKCurvatureBound_one_tenth`), stores it in the certified
structure field `BKCurvatureConstant.c0_bound`, and uses the single
`BKCurvatureConstant.oneTenth` in every curvature scale; no spacetime,
comparison domain or κ-solution model can choose a different value.
-/

abbrev BKModel4 : Type := DifferentialGeometry.Topology.Morse.MorseModel 4
abbrev BKModel3 : Type := DifferentialGeometry.Topology.Morse.MorseModel 3

abbrev BKI4 : ModelWithCorners ℝ BKModel4 BKModel4 := 𝓘(ℝ, BKModel4)
abbrev BKI3 : ModelWithCorners ℝ BKModel3 BKModel3 := 𝓘(ℝ, BKModel3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
  [IsManifold BKI3 ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The scalar `R_+ = max (R, 0)` of Definition 6.1. -/
def scalarPlus (g : SmoothRiemannianMetric BKI3 N) (x : N) : ℝ :=
  max (metricScalarAt (I := BKI3) (M := N) g x) 0

/-- The norm `|Rm|` of the Riemann tensor of a 3-dimensional Riemannian metric. -/
def rmNorm (g : SmoothRiemannianMetric BKI3 N) (x : N) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := BKI3) (M := N) g x 4
    (metricRm04At (I := BKI3) (M := N) g x))

/-- The universal algebraic bound satisfied by Bamler--Kleiner's `c_0`:
at a point with positive scalar curvature and sectional curvatures at least
`-R/10`, one has `c_0 |Rm| ≤ R/3` (arXiv v2 line 1186).

The hypothesis `[T2Space N]` records the Hausdorff convention for manifolds
used throughout Bamler--Kleiner (and in the DG curvature API); the original
version of this definition omitted it, which made the three-dimensional
comparison theorem `sqrt_normSq0S_le_of_sectional_lower_scalar_upper`
inapplicable. -/
def BKCurvatureBound (c0 : ℝ) : Prop :=
  ∀ {N : Type} [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ((⊤ : ℕ∞) : WithTop ℕ∞) N] [T2Space N]
    (g : SmoothRiemannianMetric BKI3 N) (x : N),
    0 < metricScalarAt (I := BKI3) (M := N) g x →
    (∀ v w : TangentSpace BKI3 x,
      0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 →
      -(metricScalarAt (I := BKI3) (M := N) g x) / 10 ≤
        metricRm04StandardAt (I := BKI3) (M := N) g x v w w v /
          (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)) →
    c0 * rmNorm g x ≤ metricScalarAt (I := BKI3) (M := N) g x / 3

/-- The constant `c_0 = 1/10` satisfies Bamler--Kleiner's algebraic curvature
bound: at a point of positive scalar curvature `R` whose sectional curvatures
are at least `-R/10`, one has `|Rm| <= 2 sqrt 3 * (7 R / 10)`, hence
`(1/10) |Rm| <= R/3`.

The proof uses DG's three-dimensional sectional-to-scalar bound
`DimensionThree.sqrt_normSq0S_le_of_sectional_lower_scalar_upper`, which
diagonalizes the curvature operator in an orthonormal basis and bounds each
ordered sectional curvature `K_i` by `max B 0 / 2 + 2 k` under
`sec >= -k` and `R <= B`.  The statement of `BKCurvatureBound` uses its
Hausdorff hypothesis `[T2Space N]`; this is the BK convention (all manifolds in
the paper are smooth Hausdorff manifolds). -/
theorem BKCurvatureBound_one_tenth : BKCurvatureBound (1 / 10) := by
  intro N instTop instChart instManifold instT2 g x hR hsec
  let R : ℝ := metricScalarAt (I := BKI3) (M := N) g x
  have hRpos : 0 < R := hR
  have hsec' : SectionalBoundedBelowAt (I := BKI3) g x (-(R / 10)) := by
    intro v w
    by_cases hpos : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2
    · have h := (le_div_iff₀ hpos).mp (hsec v w hpos)
      have h' : -(R / 10) * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)
          ≤ metricRm04StandardAt g x v w w v := by
        nlinarith
      exact h'
    · have hdep : ¬ LinearIndependent ℝ ![(v : TangentSpace BKI3 x), w] := by
        intro hli
        have hco : IsCoercive
            (g.inner x : TangentSpace BKI3 x →L[ℝ] TangentSpace BKI3 x →L[ℝ] ℝ) :=
          ContinuousLinearMap.isCoercive_of_posDef _ (fun a ha => g.pos x a ha)
        have hden := DifferentialGeometry.Analysis.bilin_gram_pos_of_linearIndependent
          (B := (g.inner x : TangentSpace BKI3 x →L[ℝ] TangentSpace BKI3 x →L[ℝ] ℝ))
          (fun a b => g.symm x a b) hco hli
        exact hpos hden
      rw [DifferentialGeometry.Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent
        g x v w hdep]
      have hle : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≤ 0 :=
        le_of_not_gt hpos
      have hcs :=
        DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x v w
      have hgram0 : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 = 0 := by
        nlinarith
      rw [hgram0, mul_zero]
  have hfr : Module.finrank ℝ BKModel3 = 3 := by simp [BKModel3]
  have hbound := sqrt_normSq0S_le_of_sectional_lower_scalar_upper
    (I := BKI3) (M := N) g x hfr (k := R / 10) (B := R)
    (by positivity) hsec' (le_refl R)
  rw [rmNorm]
  have hmain : Real.sqrt (Tensor0SBundle.normSq0S (I := BKI3) (M := N) g x 4
      (metricRm04At (I := BKI3) (M := N) g x))
      ≤ 2 * Real.sqrt 3 * (R / 2 + 2 * (R / 10)) := by
    simpa [R, max_eq_left (le_of_lt hRpos)] using hbound
  have hsq3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hfinal : (1 / 10) * (2 * Real.sqrt 3 * (R / 2 + 2 * (R / 10))) ≤ R / 3 := by
    nlinarith [mul_nonneg (le_of_lt hRpos) (sub_nonneg.mpr hsq3)]
  calc
    (1 / 10) * Real.sqrt (Tensor0SBundle.normSq0S (I := BKI3) (M := N) g x 4
        (metricRm04At (I := BKI3) (M := N) g x))
        ≤ (1 / 10) * (2 * Real.sqrt 3 * (R / 2 + 2 * (R / 10))) := by
          exact mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ ≤ R / 3 := hfinal
    _ = metricScalarAt (I := BKI3) (M := N) g x / 3 := by rfl

/-- The `c_0` of Bamler--Kleiner, Definition 6.1 (line 1186).  The field
`c0_bound` certifies the universal algebraic bound, so every element of this
type carries the paper's inequality; the paper then fixes one such constant for
the remainder of the argument. -/
structure BKCurvatureConstant where
  c0 : ℝ
  c0_pos : 0 < c0
  c0_bound : BKCurvatureBound c0

/-- The single certified constant used throughout the Bamler--Kleiner API,
`c_0 = 1/10`; its algebraic bound is `BKCurvatureBound_one_tenth`.  There is no
per-spacetime or per-neighborhood-model choice of `c_0`. -/
def BKCurvatureConstant.oneTenth : BKCurvatureConstant where
  c0 := 1 / 10
  c0_pos := by norm_num
  c0_bound := BKCurvatureBound_one_tenth

/-- Every element of `BKCurvatureConstant` is certified to be positive and to
satisfy Bamler--Kleiner's algebraic curvature bound. -/
theorem BKCurvatureConstant.c0_pos_and_bound (c : BKCurvatureConstant) :
    0 < c.c0 ∧ BKCurvatureBound c.c0 :=
  ⟨c.c0_pos, c.c0_bound⟩

/-- `x^{-1/2}` with the convention `0^{-1/2} = ∞`, used in Definition 6.1. -/
def invSqrtENN (x : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 then ⊤ else ENNReal.ofReal ((Real.sqrt x)⁻¹)

@[simp] theorem invSqrtENN_zero : invSqrtENN 0 = ⊤ := by
  simp [invSqrtENN]

theorem invSqrtENN_pos {x : ℝ} (hx : 0 < x) :
    invSqrtENN x = ENNReal.ofReal ((Real.sqrt x)⁻¹) := by
  simp [invSqrtENN, not_le.mpr hx]

/-- Bamler--Kleiner's curvature scale, Definition 6.1 (arXiv v2 lines
1190--1200), at the fixed certified constant `BKCurvatureConstant.oneTenth`:
`ρ(x) = min { ((1/3) R_+(x))^{-1/2}, ((1/10) |Rm|(x))^{-1/2} }`,
with the convention `0^{-1/2} = ∞`.  Fixing the constant here (rather than
accepting a parameter) is BK's "We will fix c_0 for the remainder of this
paper" and prevents a spacetime or neighborhood model from choosing its own
value. -/
def curvatureScaleAt (g : SmoothRiemannianMetric BKI3 N) (x : N) : ℝ≥0∞ :=
  min (invSqrtENN ((1 / 3 : ℝ) * scalarPlus g x))
      (invSqrtENN (BKCurvatureConstant.oneTenth.c0 * rmNorm g x))

omit [T2Space N] [SigmaCompactSpace N] in
/-- A flat point (`R_+ = 0` and `|Rm| = 0`) has curvature scale `∞`, as required
by Definition 6.1's convention `0^{-1/2} = ∞`. -/
theorem curvatureScaleAt_eq_top_of_flat
    (g : SmoothRiemannianMetric BKI3 N) (x : N)
    (hR : scalarPlus g x = 0) (hRm : rmNorm g x = 0) :
    curvatureScaleAt g x = ⊤ := by
  simp [curvatureScaleAt, hR, hRm]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Definitional expansion of `curvatureScaleAt` at the fixed constant
`c_0 = 1/10`; this pins down that the same numerical constant is used in every
curvature scale of the API. -/
theorem curvatureScaleAt_oneTenth_formula
    (g : SmoothRiemannianMetric BKI3 N) (x : N) :
    curvatureScaleAt g x =
      min (invSqrtENN ((1 / 3 : ℝ) * scalarPlus g x))
        (invSqrtENN ((1 / 10 : ℝ) * rmNorm g x)) := rfl

/-- `ρ_{r_0} = min {ρ, r_0}` of Definition 6.1. -/
def curvatureScaleTruncated {r0 : ℝ} (_hr0 : 0 < r0)
    (g : SmoothRiemannianMetric BKI3 N) (x : N) : ℝ≥0∞ :=
  min (curvatureScaleAt g x) (ENNReal.ofReal r0)

/-! ### The ambient Lie derivative of a metric -/

/-- The chart coefficient of a smooth vector field, without the compact-support
hypothesis of `DifferentialGeometry.Geometry.Operator.chartCoeff`.  It is used
only to write the coordinate formula for the Lie derivative. -/
def vecChartCoeff {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ∞ X] (α : X) (V : (x : X) → TangentSpace BKI4 x)
    (i : Fin (Module.finrank ℝ BKModel4)) (x : X) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis BKModel4).repr
    ((trivializationAt BKModel4 (TangentSpace BKI4) α) ⟨x, V x⟩).2 i

def vecChartCoeffOnE {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ∞ X] (α : X) (V : (x : X) → TangentSpace BKI4 x)
    (i : Fin (Module.finrank ℝ BKModel4)) : BKModel4 → ℝ :=
  fun y => vecChartCoeff α V i ((extChartAt BKI4 α).symm y)

/-- Coordinate formula for the Lie derivative of a Riemannian metric along a
smooth vector field, for vector fields that are not assumed to have compact
support.  This is exactly the formula used in
`DifferentialGeometry.RicciFlow.DeTurck.lieDerivMetricMatrix`
(`Geometry/Metric/LieDerivative/Basic.lean`), with `chartCoeff` replaced by
`vecChartCoeff`. -/
def ambientLieDerivMatrix {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ∞ X] (g : SmoothRiemannianMetric BKI4 X)
    (V : (x : X) → TangentSpace BKI4 x) (α : X)
    (i j : Fin (Module.finrank ℝ BKModel4)) (x : X) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ BKModel4), vecChartCoeff (X := X) α V k x *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel4) k
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := BKI4) g α i j)
        (extChartAt BKI4 α x))
    + (∑ k : Fin (Module.finrank ℝ BKModel4),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := BKI4) g α x k j *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel4) i
            (vecChartCoeffOnE (X := X) α V k) (extChartAt BKI4 α x))
    + (∑ k : Fin (Module.finrank ℝ BKModel4),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := BKI4) g α x i k *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := BKModel4) j
            (vecChartCoeffOnE (X := X) α V k) (extChartAt BKI4 α x))

/-- The Lie derivative `L_V g` evaluated at `x` on `v` and `w`, in the chart at
`x`.  This is the standard coordinate formula; see `ambientLieDerivMatrix`. -/
def ambientLieDeriv {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ∞ X] (g : SmoothRiemannianMetric BKI4 X)
    (V : (x : X) → TangentSpace BKI4 x) (x : X)
    (v w : TangentSpace BKI4 x) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ BKModel4), ∑ j : Fin (Module.finrank ℝ BKModel4),
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := BKI4) x).repr v) i *
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := BKI4) x).repr w) j *
      ambientLieDerivMatrix (X := X) g V x i j x



/-! ### Ricci flow spacetimes (Definition 5.1) -/

/-- A Bamler--Kleiner Ricci flow spacetime, Definition 5.1 (arXiv v2 lines
1026--1044).  The ambient data `(X, time, timeVec, metric)` represents the
spacetime `𝓜 = {x | 0 ≤ time x}`, its time function, time vector field and
spatial metric; see the module docstring for the precise reading.

The algebraic curvature constant is deliberately not a field: BK fixes one
certified `c_0` (Definition 6.1, line 1186) for the whole paper, and the
curvature scales below use the single `BKCurvatureConstant.oneTenth`. -/
structure RicciFlowSpacetime where
  X : Type
  [top : TopologicalSpace X]
  [chart : ChartedSpace BKModel4 X]
  [smooth : IsManifold BKI4 ((⊤ : ℕ∞) : WithTop ℕ∞) X]
  [t2 : T2Space X]
  [sigmaCompact : SigmaCompactSpace X]
  time : X → ℝ
  time_contMDiff : ContMDiff BKI4 𝓘(ℝ, ℝ) ∞ time
  time_regular : ∀ x : X, 0 ≤ time x → ¬ IsCriticalPointAt BKI4 time x
  timeVec : (x : X) → TangentSpace BKI4 x
  timeVec_contMDiff : ContMDiff BKI4 BKI4.tangent ∞
    (fun x => (⟨x, timeVec x⟩ : TangentBundle BKI4 X))
  timeVec_time : ∀ x : X, mfderiv BKI4 𝓘(ℝ, ℝ) time x (timeVec x) = 1
  metric : SmoothRiemannianMetric BKI4 X
  metric_spatial : ∀ (x : X) (v : TangentSpace BKI4 x),
    mfderiv BKI4 𝓘(ℝ, ℝ) time x v = 0 → metric.inner x (timeVec x) v = 0
  metric_unit : ∀ x : X, metric.inner x (timeVec x) (timeVec x) = 1
  ricci_flow : ∀ (t : ℝ) (ht : 0 ≤ t),
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace
      BKI4 time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold
      BKI4 time t time_contMDiff
      (fun x hx => time_regular x (by rw [hx]; exact ht))
    ∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
      (u w : TangentSpace BKI3 y),
      ambientLieDeriv metric timeVec y.1
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y u)
        (mfderiv BKI3 BKI4
          (fun z : DifferentialGeometry.Topology.Morse.LevelSetSpace time t => z.1) y w)
      = -2 * ricciTensor (I := BKI3)
          (M := DifferentialGeometry.Topology.Morse.LevelSetSpace time t)
          (DifferentialGeometry.Topology.Morse.levelSetMetric BKI4 metric time t
            time_contMDiff
            (fun x hx => time_regular x (by rw [hx]; exact ht))) y u w

namespace RicciFlowSpacetime

instance (S : RicciFlowSpacetime) : TopologicalSpace S.X := S.top
instance (S : RicciFlowSpacetime) : ChartedSpace BKModel4 S.X := S.chart
instance (S : RicciFlowSpacetime) : IsManifold BKI4 ((⊤ : ℕ∞) : WithTop ℕ∞) S.X := S.smooth
instance (S : RicciFlowSpacetime) : T2Space S.X := S.t2
instance (S : RicciFlowSpacetime) : SigmaCompactSpace S.X := S.sigmaCompact

/-- The underlying smooth 4-manifold with boundary `𝓜` of Definition 5.1. -/
abbrev Space (S : RicciFlowSpacetime) : Type :=
  DifferentialGeometry.Topology.Morse.SublevelSpace (M := S.X)
    (fun x : S.X => -S.time x) 0

noncomputable instance (S : RicciFlowSpacetime) : TopologicalSpace S.Space :=
  inferInstanceAs (TopologicalSpace (DifferentialGeometry.Topology.Morse.SublevelSpace
    (M := S.X) (fun x : S.X => -S.time x) 0))

noncomputable instance (S : RicciFlowSpacetime) :
    ChartedSpace (EuclideanHalfSpace 4) S.Space :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace BKI4
    (fun x : S.X => -S.time x) 0 S.time_contMDiff.neg
    (fun x hx => (DifferentialGeometry.Topology.NegDual.isCriticalPointAt_neg_iff
      BKI4 S.time x).not.mpr (S.time_regular x (by linarith)))

noncomputable instance (S : RicciFlowSpacetime) :
    IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ S.Space :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold BKI4
    (fun x : S.X => -S.time x) 0 S.time_contMDiff.neg
    (fun x hx => (DifferentialGeometry.Topology.NegDual.isCriticalPointAt_neg_iff
      BKI4 S.time x).not.mpr (S.time_regular x (by linarith)))

/-- The time function of a Ricci flow spacetime. -/
def timeOn (S : RicciFlowSpacetime) (x : S.Space) : ℝ := S.time x.1

/-- The time function of the spacetime takes values in `[0,∞)`. -/
theorem timeOn_nonneg (S : RicciFlowSpacetime) (x : S.Space) : 0 ≤ S.timeOn x := by
  change 0 ≤ S.time x.1
  have h := x.2
  change -S.time x.1 ≤ 0 at h
  linarith

/-- The time function of the spacetime takes values in `[0,∞)`. -/
theorem timeOn_mem_Ici (S : RicciFlowSpacetime) (x : S.Space) :
    S.timeOn x ∈ Set.Ici 0 := S.timeOn_nonneg x

/-- The derivative of the inclusion `𝓜 → X` of the spacetime into its ambient
manifold, at a point of `𝓜`. -/
noncomputable def spaceInclusionMfderiv (S : RicciFlowSpacetime) (x : S.Space) :
    TangentSpace (modelWithCornersEuclideanHalfSpace 4) x →L[ℝ]
      TangentSpace BKI4 x.1 :=
  mfderiv (modelWithCornersEuclideanHalfSpace 4) BKI4
    (fun z : S.Space => z.1) x

/-- The inverse of the inclusion derivative `𝓜 → X`; it exists because the
spacetime is a four-dimensional manifold with boundary inside the ambient
four-manifold. -/
noncomputable def ambientToSpace (S : RicciFlowSpacetime) (x : S.Space) :
    TangentSpace BKI4 x.1 →ₗ[ℝ] TangentSpace (modelWithCornersEuclideanHalfSpace 4) x :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  (LinearEquiv.ofBijective (R := ℝ) (spaceInclusionMfderiv S x).toLinearMap
    (DifferentialGeometry.Topology.Morse.mfderiv_manifoldSublevelEuclideanInclusion_bijective
      BKI4 (fun z : S.X => -S.time z) 0 S.time_contMDiff.neg
      (fun z hz => (DifferentialGeometry.Topology.NegDual.isCriticalPointAt_neg_iff
        BKI4 S.time z).not.mpr (S.time_regular z (by linarith))) x)).symm

/-- The inclusion derivative `𝓜 → X`, as a function. -/
noncomputable def spaceToAmbient (S : RicciFlowSpacetime) (x : S.Space)
    (v : TangentSpace (modelWithCornersEuclideanHalfSpace 4) x) :
    TangentSpace BKI4 x.1 :=
  spaceInclusionMfderiv S x v

/-- The time-`t` slice `𝓜_t` of Definition 5.1. -/
abbrev Slice (S : RicciFlowSpacetime) (t : ℝ) : Type :=
  DifferentialGeometry.Topology.Morse.LevelSetSpace S.time t

/-- The regularity of the time function on the time-`t` slice, `t ≥ 0`. -/
theorem sliceRegular (S : RicciFlowSpacetime) (t : ℝ) (ht : 0 ≤ t) :
    ∀ x : S.X, S.time x = t → ¬ IsCriticalPointAt BKI4 S.time x :=
  fun x hx => S.time_regular x (by rw [hx]; exact ht)

/-- The manifold structure on the time-`t` slice. -/
@[instance_reducible] noncomputable def sliceChartedSpace
    (S : RicciFlowSpacetime) (t : ℝ) (ht : 0 ≤ t) :
    ChartedSpace BKModel3 (S.Slice t) :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace BKI4 S.time t
    S.time_contMDiff (S.sliceRegular t ht)

theorem sliceIsManifold (S : RicciFlowSpacetime) (t : ℝ) (ht : 0 ≤ t) :
    letI := S.sliceChartedSpace t ht
    IsManifold BKI3 ∞ (S.Slice t) :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  letI := S.sliceChartedSpace t ht
  DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold BKI4 S.time t
    S.time_contMDiff (S.sliceRegular t ht)

/-- The Riemannian metric `g_t` on the time-`t` slice, Definition 5.1(5). -/
noncomputable def sliceMetric (S : RicciFlowSpacetime) (t : ℝ) (ht : 0 ≤ t) :
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    SmoothRiemannianMetric BKI3 (S.Slice t) :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  DifferentialGeometry.Topology.Morse.levelSetMetric BKI4 S.metric S.time t
    S.time_contMDiff (S.sliceRegular t ht)

/-- The Riemannian metric on the spacetime manifold `𝓜` induced by the
ambient metric (the canonical extension `g + dt ⊗ dt`). -/
noncomputable def spaceMetric (S : RicciFlowSpacetime) :
    SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace 4) S.Space :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  DifferentialGeometry.Topology.Morse.sublevelMetric BKI4 S.metric
    (fun x : S.X => -S.time x) 0 S.time_contMDiff.neg
    (fun x hx => (DifferentialGeometry.Topology.NegDual.isCriticalPointAt_neg_iff
      BKI4 S.time x).not.mpr (S.time_regular x (by linarith)))

/-- The squared norm of the Riemann tensor of a four-dimensional metric. -/
def rmNormSq4 {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ((⊤ : ℕ∞) : WithTop ℕ∞) X]
    (g : SmoothRiemannianMetric BKI4 X) (x : X) : ℝ :=
  Tensor0SBundle.normSq0S (I := BKI4) (M := X) g x 4
    (metricRm04At (I := BKI4) (M := X) g x)

/-- The norm of the Riemann tensor of a four-dimensional metric. -/
noncomputable def rmNorm4 {X : Type} [TopologicalSpace X] [ChartedSpace BKModel4 X]
    [IsManifold BKI4 ((⊤ : ℕ∞) : WithTop ℕ∞) X]
    (g : SmoothRiemannianMetric BKI4 X) (x : X) : ℝ :=
  Real.sqrt (rmNormSq4 g x)

/-- The Riemannian metric induced on the time-`t` slice by an arbitrary
ambient metric `gH` (used for the perturbed metric `g+h` of Definition 6.20). -/
noncomputable def sliceMetricOf (S : RicciFlowSpacetime)
    (gH : SmoothRiemannianMetric BKI4 S.X) (t : ℝ) (ht : 0 ≤ t) :
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    SmoothRiemannianMetric BKI3 (S.Slice t) :=
  letI := S.top
  letI := S.chart
  letI := S.smooth
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  DifferentialGeometry.Topology.Morse.levelSetMetric BKI4 gH S.time t
    S.time_contMDiff (S.sliceRegular t ht)

noncomputable instance (S : RicciFlowSpacetime) :
    ChartedSpace BKModel3 (S.Slice 0) :=
  S.sliceChartedSpace 0 le_rfl

instance (S : RicciFlowSpacetime) : IsManifold BKI3 ∞ (S.Slice 0) :=
  S.sliceIsManifold 0 le_rfl

noncomputable instance (S : RicciFlowSpacetime) : SigmaCompactSpace (S.Slice 0) :=
  (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace

/-- The norm `|Rm|` of the slice at the time of `x`. -/
noncomputable def sliceRmNormAt (S : RicciFlowSpacetime) (x : S.Space) : ℝ :=
  let t := S.timeOn x
  let ht : 0 ≤ t := S.timeOn_nonneg x
  letI := S.top
  letI := S.chart
  letI := S.smooth
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  rmNorm (S.sliceMetric t ht) ⟨x.1, rfl⟩

/-- The standing orientability assumption of Bamler--Kleiner §4.1, expressed
on all time slices. -/
def IsOrientableSpacetime (S : RicciFlowSpacetime) : Prop :=
  ∀ (t : ℝ) (ht : 0 ≤ t),
    letI := S.top
    letI := S.chart
    letI := S.smooth
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    Nonempty (ManifoldOrientation BKI3 (S.Slice t) 3)

/-- The curvature scale `ρ` of Definition 6.1 on a Ricci flow spacetime. -/
noncomputable def rho (S : RicciFlowSpacetime) (x : S.Space) : ℝ≥0∞ :=
  let t := S.time x.1
  let ht : 0 ≤ t := by
    have h' := x.2
    change -S.time x.1 ≤ 0 at h'
    linarith
  letI := S.top
  letI := S.chart
  letI := S.smooth
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  curvatureScaleAt (S.sliceMetric t ht) ⟨x.1, rfl⟩

/-- Every spacetime's curvature scale is the fixed `curvatureScaleAt` at its
time slice, hence uses `BKCurvatureConstant.oneTenth`; there is no
spacetime-local constant to mismatch. -/
theorem rho_eq_curvatureScaleAt (S : RicciFlowSpacetime) (x : S.Space)
    (t : ℝ) (ht : 0 ≤ t) (hx : S.time x.1 = t) :
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    S.rho x = curvatureScaleAt (S.sliceMetric t ht) ⟨x.1, hx⟩ := by
  subst hx
  rfl

/-- The truncated curvature scale `ρ_{r_0}`. -/
noncomputable def rhoTruncated (S : RicciFlowSpacetime) {r0 : ℝ} (_hr0 : 0 < r0)
    (x : S.Space) : ℝ≥0∞ :=
  min (S.rho x) (ENNReal.ofReal r0)

end RicciFlowSpacetime



/-! ### Completeness (Definition 5.3) -/

/-- A path in a single time slice has finite length with respect to the slice metric. -/
def HasFiniteSliceLength (S : RicciFlowSpacetime) {s0 t : ℝ}
    (ht : 0 ≤ t) (γ : ℝ → S.Space)
    (hγ0 : S.timeOn (γ 0) = t)
    (hγt : ∀ s ∈ Set.Ico 0 s0, S.timeOn (γ s) = t) : Prop :=
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  letI : RiemannianBundle
      (fun x : S.Slice t => TangentSpace BKI3 x) :=
    ⟨(S.sliceMetric t ht).toRiemannianMetric⟩
  Manifold.pathELength BKI3
    (fun s : ℝ => if hs : s ∈ Set.Ico 0 s0 then
      (⟨γ s, hγt s hs⟩ : S.Slice t)
    else
      (⟨γ 0, hγ0⟩ : S.Slice t)) 0 s0 < ⊤

/-- A path is a trajectory of the time vector field `∂_t`. -/
def IsTimeTrajectory (S : RicciFlowSpacetime) {s0 : ℝ} (γ : ℝ → S.Space) : Prop :=
  ∀ s ∈ Set.Ico 0 s0,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) BKI4 (fun u : ℝ => (γ u).1) (Set.Ico 0 s0) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.timeVec (γ s).1))

/-- A path is a trajectory of `-∂_t`. -/
def IsNegativeTimeTrajectory (S : RicciFlowSpacetime) {s0 : ℝ}
    (γ : ℝ → S.Space) : Prop :=
  ∀ s ∈ Set.Ico 0 s0,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) BKI4 (fun u : ℝ => (γ u).1) (Set.Ico 0 s0) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-S.timeVec (γ s).1))

/-- `(r_0, t_0)`-completeness of a Ricci flow spacetime, Definition 5.3
(arXiv v2 lines 1085--1096).  Every smooth path `γ : [0,s_0) → 𝓜_{[0,t_0]}` whose scale is
bounded below by `r_0` and that either has finite length in a single time-slice
or is a trajectory of `±∂_t` has a limit as `s ↗ s_0`. -/
def IsComplete (S : RicciFlowSpacetime) (r0 t0 : ℝ) : Prop :=
  0 ≤ r0 ∧ 0 ≤ t0 ∧
  ∀ (s0 : ℝ) (_hs0 : 0 < s0) (γ : ℝ → S.Space),
    ContMDiffOn 𝓘(ℝ, ℝ) BKI4 ∞ (fun s : ℝ => (γ s).1) (Set.Ico 0 s0) →
    (∀ s ∈ Set.Ico 0 s0, S.timeOn (γ s) ∈ Set.Icc 0 t0) →
    ENNReal.ofReal r0 < (⨅ s ∈ Set.Ico 0 s0, S.rho (γ s)) →
    ((∃ t : ℝ, ∃ ht : 0 ≤ t, ∃ hγ0 : S.timeOn (γ 0) = t,
        ∃ hγt : ∀ s ∈ Set.Ico 0 s0, S.timeOn (γ s) = t,
        HasFiniteSliceLength (s0 := s0) S ht γ hγ0 hγt) ∨
      IsTimeTrajectory (s0 := s0) S γ ∨ IsNegativeTimeTrajectory (s0 := s0) S γ) →
    ∃ y : S.Space, Tendsto γ (𝓝[<] s0) (𝓝 y)

/-! ### Geometric closeness (Definition 5.5) -/

/-- The sum of the `C^0` norms of `h`, `∇h`, ..., `∇^k h` on a set `K`,
i.e. the paper's `C^k` norm of a metric difference.  DG's
`metricDerivNorm j` is the pointwise norm of `∇^j(h - hRef)`; this definition
takes the supremum over `K` at each order and sums the orders `0, ..., k`. -/
noncomputable def metricCkClosenessSupOn {M : Type} [TopologicalSpace M]
    [ChartedSpace BKModel3 M] [IsManifold BKI3 ∞ M] [T2Space M]
    (k : ℕ) (h hRef : SmoothRiemannianMetric BKI3 M) (K : Set M) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1),
    ⨆ x : K,
      ENNReal.ofReal
        (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j h hRef hRef x)

/-- `(M,g,x)` is `ε`-close to `(N,h,y)` at scale `λ`, Definition 5.5
(arXiv v2 lines 1133--1139).  The paper's arXiv text prints `< δ` in the
displayed norm while the definition is called `ε`-close; this is a typo, and
we use `< ε` (as on published p. 31).  The `C^{[ε^{-1}]}` norm is represented by
DG's `metricDerivNorm` of the scaled pullback metric against `h`, summed over
the covariant orders `0 ≤ j ≤ ⌊ε⁻¹⌋`. -/
def IsEpsClose {M N : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M]
    [IsManifold BKI3 ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace BKModel3 N]
    [IsManifold BKI3 ∞ N] [T2Space N] [SigmaCompactSpace N]
    (ε lam : ℝ) (_hε : 0 < ε) (hlam : 0 < lam)
    (g : SmoothRiemannianMetric BKI3 M) (h : SmoothRiemannianMetric BKI3 N)
    (x : M) (y : N) : Prop :=
  ∃ Φ : PartialDiffeomorph BKI3 BKI3 N M ∞,
    ∃ hsrc : Φ.source = riemannianBallOf (I := BKI3) h y ε⁻¹,
      (Φ : N → M) y = x ∧
      let U : TopologicalSpace.Opens N := ⟨Φ.source, Φ.open_source⟩
      let hU : (U : Set N) ⊆ Φ.source := fun _ hz => hz
      let scaled : SmoothRiemannianMetric BKI3 U :=
        scaleMetric (lam⁻¹ ^ 2) (by positivity)
          (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
      metricCkClosenessSupOn (Nat.floor (ε⁻¹)) scaled
        (h.restrictOpen U) (Set.univ : Set U) < ENNReal.ofReal ε



/-! ### κ-solutions and canonical neighborhoods (Definitions 5.5 and 5.6) -/

/-- The squared norm `|Rm|^2` of the Riemann tensor. -/
def rmNormSqAt (g : SmoothRiemannianMetric BKI3 N) (x : N) : ℝ :=
  Tensor0SBundle.normSq0S (I := BKI3) (M := N) g x 4
    (metricRm04At (I := BKI3) (M := N) g x)

omit [T2Space N] [SigmaCompactSpace N] in
theorem rmNormSqAt_nonneg (g : SmoothRiemannianMetric BKI3 N) (x : N) :
    0 ≤ rmNormSqAt g x := by
  exact Tensor0SBundle.normSq0S_nonneg (I := BKI3) (M := N) g x 4 _

/-- The ancient time interval `(-∞,0]` with regular part `(-∞,0)`, used for
κ-solutions (Definition 5.5). -/
noncomputable def ancientInterval : RealTimeInterval where
  carrier := Set.Iic 0
  regular := Set.Iio 0
  initial := 0
  initial_mem := by simp
  regular_subset := by intro t ht; exact le_of_lt ht
  regular_isOpen := isOpen_Iio
  regular_mem_nhds := by
    intro t ht
    exact mem_of_superset (Iio_mem_nhds ht) (fun s hs => le_of_lt hs)

/-- Bamler--Kleiner's definition of a 3-dimensional κ-solution, Definition 5.5
(arXiv v2 lines 1171--1187), for an ancient Ricci flow
`S : SolutionOn ... (-∞,0]`.  Besides the geometric clauses, `IsSolutionOn S`
records the Ricci flow equation `∂_t g_t = -2 Ric(g_t)` and the smooth
dependence of the family on time. -/
def IsBKkappaSolution [T3Space N] (κ : ℝ)
    (S : SolutionOn (I := BKI3) (M := N) ancientInterval) : Prop :=
  0 < κ ∧
  IsSolutionOn (I := BKI3) S ∧
  (∀ t : ℝ, t ≤ 0 → RiemannianMetricComplete (I := BKI3) (M := N) (S.base.metric t)) ∧
  (∀ T : ℝ, T ≤ 0 → ∃ C : ℝ, ∀ t ∈ Set.Icc T 0, ∀ x : N,
    rmNormSqAt (S.base.metric t) x ≤ C) ∧
  (∀ t : ℝ, t ≤ 0 → ∀ x : N, ∀ W T : TangentSpace BKI3 x,
    0 ≤ metricRm04StandardAt (I := BKI3) (M := N) (S.base.metric t) x W T T W) ∧
  (∀ t : ℝ, t ≤ 0 → ∀ x : N, 0 < metricScalarAt (I := BKI3) (M := N) (S.base.metric t) x) ∧
  (∀ t : ℝ, t ≤ 0 → ∀ x : N, ∀ r : ℝ, 0 < r →
    (∀ y ∈ riemannianBallOf (I := BKI3) (S.base.metric t) x r,
      rmNormSqAt (S.base.metric t) y ≤ (r ^ 4)⁻¹) →
    ENNReal.ofReal (κ * r ^ 3) ≤
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := BKI3) (M := N) (S.base.metric t))
        (riemannianBallOf (I := BKI3) (S.base.metric t) x r))

/-- A κ-solution together with its underlying manifold. -/
structure KappaSolutionModel (κ : ℝ) where
  N : Type
  [top : TopologicalSpace N]
  [chart : ChartedSpace BKModel3 N]
  [smooth : IsManifold BKI3 ((⊤ : ℕ∞) : WithTop ℕ∞) N]
  [t2 : T2Space N]
  [sigmaCompact : SigmaCompactSpace N]
  [t3 : T3Space N]
  S : SolutionOn (I := BKI3) (M := N) ancientInterval
  isKappa : IsBKkappaSolution (N := N) κ S

variable {M : Type} [TopologicalSpace M] [ChartedSpace BKModel3 M]
  [IsManifold BKI3 ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A pointed Riemannian manifold `(M,g,x)` satisfies the `ε`-canonical
neighborhood assumption, Definition 5.6 (arXiv v2 lines 1146--1156): there are
`κ > 0`, a κ-solution `(N,(h_t))`, and a point `x̄ ∈ N` with `ρ(x̄,0) = 1` such
that `(M,g,x)` is `ε`-close to `(N,h_0,x̄)` at some scale `λ > 0`.

The curvature scale of the model is taken at the same fixed certified constant
`BKCurvatureConstant.oneTenth` as the ambient spacetime; there is no model-local
`c_0`. -/
def SatisfiesCanonicalNeighborhoodAt (ε : ℝ) (hε : 0 < ε)
    (g : SmoothRiemannianMetric BKI3 M) (x : M) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ K : KappaSolutionModel κ,
    letI := K.top
    letI := K.chart
    letI := K.smooth
    letI := K.t2
    letI := K.sigmaCompact
    letI := K.t3
    ∃ x0 : K.N,
    curvatureScaleAt (N := K.N) (K.S.base.metric 0) x0 = 1 ∧
    ∃ lam : ℝ, ∃ hlam : 0 < lam,
      IsEpsClose ε lam hε hlam g (K.S.base.metric 0) x x0

/-- The ε-canonical neighborhood assumption at scales `(r_1,r_2)` for a
subset `X` of a Ricci flow spacetime, Definition 5.6 (arXiv v2 lines
1146--1156). -/
def SatisfiesCanonicalNeighborhood (S : RicciFlowSpacetime)
    (ε : ℝ) (hε : 0 < ε) (r1 r2 : ℝ) (X : Set S.Space) : Prop :=
  0 ≤ r1 ∧ r1 < r2 ∧
  ∀ x ∈ X,
    ENNReal.ofReal r1 < S.rho x → S.rho x < ENNReal.ofReal r2 →
    let t := S.time x.1
    let ht : 0 ≤ t := by
      have h' := x.2
      change -S.time x.1 ≤ 0 at h'
      linarith
    letI := S.top
    letI := S.chart
    letI := S.smooth
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    letI : SigmaCompactSpace (S.Slice t) :=
      (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace
    SatisfiesCanonicalNeighborhoodAt ε hε (S.sliceMetric t ht) ⟨x.1, rfl⟩

/-- The canonical-neighborhood assumption is true on the empty subset whenever
the scales satisfy `0 ≤ r1 < r2`.  This is only the empty-set case and is not a
non-vacuity witness for the definition. -/
theorem satisfiesCanonicalNeighborhood_empty (S : RicciFlowSpacetime)
    (ε : ℝ) (hε : 0 < ε) {r1 r2 : ℝ}
    (h0 : 0 ≤ r1) (hlt : r1 < r2) :
    SatisfiesCanonicalNeighborhood S ε hε r1 r2 ∅ :=
  ⟨h0, hlt, fun _ hx => by simp at hx⟩

end DifferentialGeometry.RicciFlow.Stability
