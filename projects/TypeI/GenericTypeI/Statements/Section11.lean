module

public import GenericTypeI.Statements.Section10
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Statement layer for Section 11 (exponential decay of the scalar curvature error)

This file states, as `def ...Statement : Prop`, the eight results of Section 11 of
`paper/generic-type-i.tex`, lines 10794--13059:

* `PropWeightedFastCurvatureStatement` (line 10804);
* `CorFastCenterBallsStatement` (line 11360);
* `PropEntropyMeanPrescribedStatement` (line 11638);
* `PropQuotientScalarRateStatement` (line 11913);
* `PropRoughCompactSlabStatement` (line 12352);
* `PropFastProductEntropyStatement` (line 12531);
* `PropExponentialSpatialFastStatement` (line 12725);
* `PropExponentialMaterialFastStatement` (line 12878).

The reusable definitions of the fast branch (charts, rescaled pullbacks, `C^k` errors,
`H_3`-centers, entropy deficit and the fast endpoint predicate) are imported from
`GenericTypeI.Statements.Section10`.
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
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec11LocalInst1 : MeasurableSpace M := borel M
local instance sec11LocalInst2 : BorelSpace M := ⟨rfl⟩

/-- The maximum sectional curvature at a point of a Riemannian three-manifold. -/
noncomputable def maxSectionalAtG (g : SmoothRiemannianMetric I3 M) (x : M) : ℝ :=
  sSup {r : ℝ | ∃ v w : TangentSpace I3 x,
    LinearIndependent ℝ ![v, w] ∧ r = sectionalCurvature g x v w}

/-- The norm of `∇Ric` in a Riemannian three-manifold. -/
noncomputable def ricciGradNormG (g : SmoothRiemannianMetric I3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) g x 3
    (metricNablaRic (I := I3) (M := M) g x))

/-- The norm of `∇^2 Ric` in a Riemannian three-manifold. -/
noncomputable def ricciHessNormG (g : SmoothRiemannianMetric I3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) g x 4
    (metricNabla2Ric (I := I3) (M := M) g x))

/-- The supremum of `curvatureErrorAt` on a tube, in `ℝ≥0∞`. -/
noncomputable def curvatureErrorSup (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal (curvatureErrorAt Q x)

/-- The supremum of `|R-1|` on a tube, in `ℝ≥0∞`. -/
noncomputable def scalarErrorSup (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1|

/-- The supremum of `slabCurvatureErrorAt` on a tube, in `ℝ≥0∞`. -/
noncomputable def slabCurvatureErrorSup (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal (slabCurvatureErrorAt Q x)

/-- The mean rescaled scalar curvature `R_z(s) = ∫ R(e^s g(T-e^{-s})) dν_{z;T-e^{-s}}`. -/
noncomputable def meanScalarRescaled
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) (s : ℝ) : ℝ :=
  ∫ p, Real.exp (-s) * S.scalar (T - Real.exp (-s)) p
    ∂(z.measureVal (T - Real.exp (-s)) : Measure M)

/-- The entropy drop `Δ(s) = D(s-h) - D(s+h)` with `h = log 2`. -/
noncomputable def sec11EntropyDrop
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) (s : ℝ) : ℝ :=
  entropyDeficit (S := S) (K := K) z (s - Real.log 2) -
    entropyDeficit (S := S) (K := K) z (s + Real.log 2)

/-- The entropy drop `E(s) = D(s-2h) - D(s+2h)` with `h = log 2`. -/
noncomputable def entropyDropWide
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) (s : ℝ) : ℝ :=
  entropyDeficit (S := S) (K := K) z (s - 2 * Real.log 2) -
    entropyDeficit (S := S) (K := K) z (s + 2 * Real.log 2)

/-- The nonnegative real power `max 0 x ^ r`. -/
noncomputable def nonnegRpow (x r : ℝ) : ℝ := (max 0 x) ^ r

/-- The cubic model polynomial `P_3(x) = x^3 + 6x`. -/
def scalarProfileCubic (x : ℝ) : ℝ := x ^ 3 + 6 * x

/-- The reflected model polynomial `P_4(x) = x^4 + 12x^2 - 36`. -/
def scalarProfileQuartic (x : ℝ) : ℝ := x ^ 4 + 12 * x ^ 2 - 36

/-- The model scalar profile `P` of `prop:quotient-scalar-rate`. -/
def scalarProfile : Sec10CylinderQuotient → ℝ → ℝ
  | .reflected => scalarProfileQuartic
  | _ => scalarProfileCubic

/-- The formal Gaussian probability on the cylinder.  The axial factor is `N(0,2)` and the
spherical factor is an arbitrary probability; all estimates involving this measure are
pointwise bounds on the slab, for which the spherical factor is immaterial. -/
noncomputable def modelSpherePoint : SpatialNeckSphere :=
  Classical.choice inferInstance

noncomputable def modelGaussianMeasure : ProbabilityMeasure Sec10Cyl :=
  MeasureTheory.ProbabilityMeasure.prod (diracProba modelSpherePoint)
    ⟨ProbabilityTheory.gaussianReal 0 2, by infer_instance⟩

/-- Proposition `prop:weighted-fast-curvature` (manuscript lines 10804--10842).

The flow and the scale `a` are the only parameters.  For each `a'` the exponent `β` is
chosen before `m`, the constant `Cc`, the chart family and the velocity, so it cannot depend
on them; this is the quantifier order of `paper:10825--10831`, where `β` depends only on
`a'/(4a)`.  The constant `C'` and the onset may depend on `a`, `m`, `a'`, the hypothesis
constant and the hypothesis onset. -/
def PropWeightedFastCurvatureStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a : ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a →
    ∃ β : ℝ, 0 < β ∧
      ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
        (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
        (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
          (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1),
        IsSolutionOn (I := I3) S →
        SmoothChartFamily F →
        IsMaterialVelocity (fun v => (F v).toFun) V →
        (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
          Vf s y (fun _ => w) =
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s).inner y
              (V s y - modelVelocity y) w) →
        0 < a → 1 / 2 < m → 0 ≤ Cc →
        (∀ᶠ s in atTop,
          metricCkError
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
            (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ))) ∧
          velocityCkError
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) 1
            (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ)))) →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s in atTop,
          curvatureErrorSup
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
            (tube (a' * s ^ m)) ≤ ENNReal.ofReal (C' * Real.exp (-β * s))

/-- Corollary `cor:fast-center-balls` (manuscript lines 11360--11388).

The rate is the universal constant `β = 1/9216` of `paper:11408--11412`, fixed before the
flow, the kernel and the endpoint; it is independent of `m`, the center and the flow.  The
smooth-density hypothesis is the conclusion of `lem:br-terminal-measures`
(`paper:667--674`) used by the paper: `IsFastEndpoint` records the cylindrical tangent and
the rapid entropy decay but not the density.  `maxSectionalAtG` is the supremum over
linearly independent tangent pairs; in dimension three it equals the supremum over
orthonormal pairs by Gram--Schmidt, which is the manuscript's `max sec`
(`paper:11359--11364`). -/
def CorFastCenterBallsStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    HasSmoothDensity (S := S) (K := K) z →
    IsFastEndpoint (S := S) (K := K) z →
    ∀ m : ℝ, 0 < m →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T,
        (∀ (o : M), Sec10IsH3CenterAt (S := S) (K := K) z t o →
          ∀ p : M,
            riemannianEDistOf (I := I3) (S.base.metric t) o p ≤
              ENNReal.ofReal (Real.sqrt (T - t) * (-Real.log (T - t)) ^ m) →
              |(T - t) * S.scalar t p - 1| +
                |2 * (T - t) * maxSectionalAtG (S.base.metric t) p - 1| +
                (T - t) ^ (3 / 2 : ℝ) * ricciGradNormG (S.base.metric t) p +
                (T - t) ^ 2 * ricciHessNormG (S.base.metric t) p +
                |(T - t) ^ 2 * deriv (fun u => S.scalar u p) t - 1| ≤
                  C * (T - t) ^ (1 / 9216 : ℝ)) ∧
        (∀ (p : ℕ → M) (tseq : ℕ → ℝ), (∀ i, tseq i < T) →
          Tendsto tseq atTop (𝓝 T) →
          Tendsto (fun i => (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (p i))
            atTop atTop →
          ∀ (o : ℝ → M), (∀ i, Sec10IsH3CenterAt (S := S) (K := K) z (tseq i) (o i)) →
            Tendsto (fun i =>
                (riemannianEDistOf (I := I3) (S.base.metric (tseq i)) (p i) (o i)).toReal /
                  (Real.sqrt (T - tseq i) * (-Real.log (T - tseq i)) ^ m)) atTop atTop)

/-- Proposition `prop:entropy-mean-prescribed` (manuscript lines 11638--11675). -/
def PropEntropyMeanPrescribedStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
        |entropyDeficit (S := S) (K := K) z s -
          (1 / 6) * (1 - meanScalarRescaled (S := S) z s) ^ 3| ≤
          C * nonnegRpow
            (min (solitonDefect (S := S) (K := K) z s)
              (sec11EntropyDrop (S := S) z s)) (1 - ε) ∧
        |1 - meanScalarRescaled (S := S) z s| ≤
          (Real.log 2) ^ (-(1 / 4 : ℝ)) *
              nonnegRpow (sec11EntropyDrop (S := S) z s) (1 / 4 : ℝ) +
            C * nonnegRpow (entropyDropWide (S := S) z s) (1 / 2 - ε) ∧
        (∀ δ : ℝ, 0 < δ → ∀ᶠ s in atTop,
          |1 - meanScalarRescaled (S := S) z s| ≤
            ((Real.log 2) ^ (-(1 / 4 : ℝ)) + δ) *
              nonnegRpow (sec11EntropyDrop (S := S) z s) (1 / 4 : ℝ))

/-- Proposition `prop:quotient-scalar-rate` (manuscript lines 11913--11940). -/
def PropQuotientScalarRateStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (q : Sec10CylinderQuotient) (F : ℝ → Sec10CylChart M) (a Cc : ℝ) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    IsFastEndpoint (S := S) (K := K) z →
    SmoothChartFamily F →
    (∀ s, (F s).quotient = q) →
    0 < a → 0 ≤ Cc →
    (∀ᶠ s in atTop,
      metricCkError
        (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
        (tube (4 * a * s ^ (1 / 2 : ℝ))) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ)))) →
    ∀ B : ℝ, 0 < B →
      ∃ C c : ℝ, 0 ≤ C ∧
        let ν : ℝ := if q = .reflected then 1 else 1 / 2
        (∀ᶠ s in atTop,
          scalarErrorSup
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
            (tube B) ≤ ENNReal.ofReal (C * Real.exp (-ν * s)) ∧
          (∀ η : Sec10Cyl → ℝ, ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ η →
            (∀ y, y ∉ tube B → η y = 0) →
            ENNReal.ofReal |∫ y, η y * (metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y - 1)
              ∂(modelGaussianMeasure : Measure Sec10Cyl)| ≤
              ENNReal.ofReal (C * Real.exp (-ν * s)) *
                (⨆ y, ENNReal.ofReal (|η y|))) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ y ∈ tube B,
            |(metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y - 1) +
              Real.exp (-ν * s) * c * scalarProfile q y.2| ≤
                ε * Real.exp (-ν * s)))

/-- Proposition `prop:rough-compact-slab` (manuscript lines 12352--12369). -/
def PropRoughCompactSlabStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (F : ℝ → Sec10CylChart M) : Prop :=
  ∃ β0 : ℝ, 0 < β0 ∧
    (IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      IsSolutionOn (I := I3) S →
      IsFastEndpoint (S := S) (K := K) z →
      SmoothChartFamily F →
      (∀ᶠ s in atTop, ∃ (m P C : ℝ), 0 < m ∧ 0 < P ∧ 0 ≤ C ∧
        metricCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
          (tube (s ^ m)) ≤ ENNReal.ofReal (C * s ^ (-P))) →
      ∀ B : ℝ, 0 < B →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
          slabCurvatureErrorSup
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
            (tube B) ≤ ENNReal.ofReal (C * Real.exp (-β0 * s)))

/-- Proposition `prop:fast-product-entropy` (manuscript lines 12531--12555). -/
def PropFastProductEntropyStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (β : ℝ) (F : ℝ → Sec10CylChart M) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    0 < β →
    (∀ᶠ s in atTop,
      metricCkError
        (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 3
        (tube s) ≤ ENNReal.ofReal (s ^ (-(1 : ℝ))) ∧
      curvatureErrorSup
        (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
        (tube (s / 2)) ≤ ENNReal.ofReal (Real.exp (-β * s))) →
    (∀ β' : ℝ, 0 < β' → β' < β →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
        entropyDeficit (S := S) (K := K) z s ≤ C * Real.exp (-β' * s)) ∧
    ∀ b : ℝ, 0 < b → b < 2 * Real.sqrt β → ∀ k : ℕ,
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ s in atTop,
        ∃ (G : Sec10CylChart M) (Ff : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
          (E := CylinderModelSpace) (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl)
          (n := (∞ : WithTop ℕ∞)) 0),
          metricCkError
            (scaledChartMetric G (S.base.metric (T - Real.exp (-s))) s) k
            (tube (b * Real.sqrt s)) ≤ ENNReal.ofReal (C * Real.exp (-c * s)) ∧
          (∀ y : Sec10Cyl, Ff y (fun i => Fin.elim0 i) =
            terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-s))
              (G.toFun y) - modelPotential G.quotient y) ∧
          scalarCkError
            (scaledChartMetric G (S.base.metric (T - Real.exp (-s))) s) Ff k
            (tube (b * Real.sqrt s)) ≤ ENNReal.ofReal (C * Real.exp (-c * s))

/-- Proposition `prop:exponential-spatial-fast` (manuscript lines 12725--12745).
`β` is the positive exponent supplied by `cor:fast-center-balls`; the statement
existentially fixes it rather than quantifying it universally. -/
def PropExponentialSpatialFastStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    IsFastEndpoint (S := S) (K := K) z →
    ∃ β : ℝ, 0 < β ∧
      ∀ (m : ℝ) (k : ℕ) (α : ℝ), 0 < m → 0 < α → α < β / 4 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
          ∃ G : Sec10CylChart M,
            metricCkError
              (scaledChartMetric G (S.base.metric (T - Real.exp (-s))) s) k
              (tube (s ^ m)) ≤ ENNReal.ofReal (C * Real.exp (-α * s)) ∧
            (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
              ∃ y : Sec10Cyl, y.2 = 0 ∧
                riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                  (G.toFun y) ≤ ENNReal.ofReal C)

/-- Proposition `prop:exponential-material-fast` (manuscript lines 12878--12905). -/
def PropExponentialMaterialFastStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) (κ : ℝ) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    IsFastEndpoint (S := S) (K := K) z →
    0 < κ →
    ∀ (m : ℝ) (k : ℕ), 0 < m → 2 ≤ k →
      (∀ᶠ s in atTop, ∃ G : Sec10CylChart M,
        metricCkError
          (scaledChartMetric G (S.base.metric (T - Real.exp (-s))) s) (k + 6)
          (tube (s ^ (m + 2))) ≤ ENNReal.ofReal (Real.exp (-κ * s)) ∧
        (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
          ∃ y : Sec10Cyl, y.2 = 0 ∧
            riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
              (G.toFun y) ≤ ENNReal.ofReal 1)) →
      ∀ κ' : ℝ, 0 < κ' → κ' < κ →
        ∃ (F : ℝ → Sec10CylChart M)
          (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
          (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
            (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1)
          (C : ℝ), 0 ≤ C ∧
          SmoothChartFamily F ∧
          IsMaterialVelocity (fun s => (F s).toFun) V ∧
          (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
            Vf s y (fun _ => w) =
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s).inner y
                (V s y - modelVelocity y) w) ∧
          ∀ᶠ s in atTop,
            metricCkError
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) k
              (tube (s ^ m)) ≤ ENNReal.ofReal (C * Real.exp (-κ' * s)) ∧
            velocityCkError
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
              (tube (s ^ m)) ≤ ENNReal.ofReal (C * Real.exp (-κ' * s)) ∧
            (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
              ∃ y : Sec10Cyl, y.2 = 0 ∧
                riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                  ((F s).toFun y) ≤ ENNReal.ofReal C)

end GenericTypeI
