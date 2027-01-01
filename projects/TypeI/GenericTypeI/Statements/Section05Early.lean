module

public import GenericTypeI.Defs.TerminalKernels
public import DGExt.Analysis.Measure.GromovProkhorov.Defs
public import DifferentialGeometry.Geometry.Metric.Scaling.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs

/-!
# Early Section 5 statements

This file states, as `def ...Statement : Prop` (not as axioms and not proved), the four
manuscript results of Section 5 requested by the packet:

* `LemBrTerminalMeasuresStatement` (manuscript lines 667--674): subsequential smooth-density
  convergence to a terminal kernel, the converse, and compact metrizability of `M_T`;
* `LemWeightedSliceLimitsStatement` (lines 937--996): continuity of the weighted-slice curve in
  the Gromov--Prokhorov metric and uniqueness of its limit isometry class under compactness and
  finiteness hypotheses;
* `LemBrEntropyTailStatement` (lines 1116--1160): the sharp weighted tail estimate at an
  `H_3`-center for a terminal kernel;
* `LemBrEntropyTailRegularStatement` (lines 1185--1240): the same tail estimate, and the
  chart-center estimate, for regular poles.

The statements use the definitions of `GenericTypeI.Defs.TerminalKernels`: `SmoothConvergesOn`
for `C^∞` density convergence, `TerminalKernel` for `M_T`, `terminalKernelPotential`,
`terminalNashEntropy`, `H3Const`, and `GenericTypeI.solitonDefect`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 5, lines 659--714, 937--996, 1116--1160,
  1185--1240.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

section Section05EarlyVars

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- The rescaled metric `g_τ = τ^{-1} g(T-τ)` used in the weighted-slice curve of
`lem:weighted-slice-limits` (line 941).  For `τ ≤ 0` the value is the unrescaled metric at time
`0`; only `0 < τ < T` is used in the statements. -/
noncomputable def weightedSliceMetric (τ : ℝ) : SmoothRiemannianMetric I M := by
  classical
  exact
    if h : 0 < τ then
      scaleMetric (τ⁻¹) (inv_pos.mpr h) (S.base.metric (T - τ))
    else S.base.metric 0

/-- The metric probability space `[M, d_{τ^{-1} g(T-τ)}, ν_{z;T-τ}]` of the weighted-slice
curve (line 941), with the Riemannian distance of the rescaled metric.  Full support is a
separate predicate in `LemWeightedSliceLimitsStatement`. -/
noncomputable def weightedSliceSpace
    (z : TerminalKernel S K) (τ : ℝ) : MetricProbabilitySpace.{u} :=
  let g : SmoothRiemannianMetric I M := weightedSliceMetric (S := S) (T := T) τ
  letI : MetricSpace M := (inducedMetricSpace g)
  { X := M
    metric := inferInstance
    complete := inferInstance
    separable := inferInstance
    measurable := borel M
    borel := ⟨rfl⟩
    μ := z.measureVal (T - τ) }

/-- The isometry class of `P` occurs as a Gromov--Prokhorov limit of the weighted-slice curve
along a sequence `τ_i ↓ 0`. -/
def IsWeightedSliceGPClusterPoint
    (z : TerminalKernel S K) (P : MetricProbabilitySpace.{u}) : Prop :=
  ∃ τseq : ℕ → ℝ,
    (∀ i, 0 < τseq i ∧ τseq i < T) ∧
      Tendsto τseq atTop (𝓝 0) ∧
      Tendsto (fun i => gromovProkhorovDist (weightedSliceSpace (S := S) (K := K) z (τseq i)) P)
        atTop (𝓝 0)



/-- A smooth positive density of a terminal kernel on every slice of `[0,T)`. -/
def HasSmoothDensityFunction (z : TerminalKernel S K) (ρ : ℝ → M → ℝ) : Prop :=
  (∀ s ∈ Set.Ico 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ s)) ∧
    (∀ s ∈ Set.Ico 0 T, ∀ y : M, 0 < ρ s y) ∧
    (∀ (s : ℝ) (hs : s ∈ Set.Ico 0 T), (z.measure ⟨s, hs⟩ : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
        (fun y => ENNReal.ofReal (ρ s y)))

/-- `C^∞` convergence of the heat-kernel densities `K(x_i,t_i; ·, ·)` to the terminal density
on `[0,T) × M`, jointly in the slice time and the space variable (lines 667--671 and 682--695). -/
def densityConvergesOnSpacetimeWith
    (I : ModelWithCorners ℝ E H) (T : ℝ) (K : M → ℝ → M → ℝ → ℝ)
    (x : ℕ → M) (t : ℕ → ℝ) (ρ : ℝ → M → ℝ) : Prop :=
  SmoothConvergesOn (I' := 𝓘(ℝ, ℝ).prod I) (N := ℝ × M)
    (Set.Ico 0 T ×ˢ (Set.univ : Set M))
    (fun i q => K (x i) (t i) q.2 q.1)
    (fun q => ρ q.1 q.2)

/-- `C^∞` convergence of the heat-kernel densities `K(x_i,t_i; ·, ·)` to the density of the
terminal kernel `z`. -/
def densityConvergesOnSpacetime
    (x : ℕ → M) (t : ℕ → ℝ) (z : TerminalKernel S K) : Prop :=
  densityConvergesOnSpacetimeWith I T K x t
    (fun s => terminalKernelDensity (S := S) (K := K) z s)

/-- Lemma `lem:br-terminal-measures` (manuscript lines 667--674).  A sequence of regular poles
`(x_i,t_i)` with `t_i → T` has a subsequence whose heat-kernel densities converge in `C^∞` on
`M` times every compact subinterval of `[0,T)` to a smooth positive density of a terminal kernel
with `Var_{g(s)}(ν_s) ≤ H_3 (T-s)`; conversely every such terminal kernel arises in this way;
and `M_T` is compact metrizable in the topology of convergence on each fixed past slice.

The regularity conclusion is expressed by `HasSmoothDensity`, because the structure
`TerminalKernel` is exactly the compatibility-and-variance object `M_T` of lines 667--674.
The compact-metrizable assertion is stated directly for the packet's all-slices
`TerminalKernel.topology`.  The countable determining family `s_n = T·n/(n+1)` used in the
manuscript's proof is provided as `TerminalKernel.countableTopology`, and
`TerminalKernel.topologyAgreesWithCountable` records the expected equality as a future proof
obligation (see `the project notes`). -/
def LemBrTerminalMeasuresStatement : Prop :=
  Module.finrank ℝ E = 3 →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    (∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico 0 T) →
      Tendsto t atTop (𝓝 T) →
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ z : TerminalKernel S K,
          HasSmoothDensity (S := S) (K := K) z ∧
            densityConvergesOnSpacetime (S := S) (K := K)
              (fun i => x (φ i)) (fun i => t (φ i)) z) ∧
    (∀ z : TerminalKernel S K,
      ∃ (x : ℕ → M) (t : ℕ → ℝ),
        (∀ i, t i ∈ Set.Ico 0 T) ∧ Tendsto t atTop (𝓝 T) ∧
          ∃ ρ : ℝ → M → ℝ,
            HasSmoothDensityFunction (S := S) (K := K) z ρ ∧
              densityConvergesOnSpacetimeWith I T K x t ρ) ∧
    @CompactSpace (TerminalKernel S K)
        (TerminalKernel.topology (S := S) (K := K)) ∧
      @TopologicalSpace.MetrizableSpace (TerminalKernel S K)
        (TerminalKernel.topology (S := S) (K := K))



/-- The pointed Riemannian manifold underlying a rescaled slice, with a fixed basepoint. -/
noncomputable def pointedSliceManifold (g : SmoothRiemannianMetric I M) (x : M) :
    CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I) where
  M := M
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := x
  metric := g

/-- The sequence of pointed rescaled slices `(M, τ_k^{-1}g(T-τ_k), x_k)` with possibly varying
approximating basepoints `x_k ∈ M`. -/
noncomputable def weightedSlicePointedSeq (τseq : ℕ → ℝ) (xseq : ℕ → M) :
    CheegerGromovCompactness.PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj := fun k => pointedSliceManifold
    (weightedSliceMetric (S := S) (T := T) (τseq k)) (xseq k)


/-- The model data of a smooth weighted limit: a complete pointed Riemannian manifold `L`, a
probability measure `μ`, and a smooth positive density `ρ` with `μ = ρ dV_L`. -/
def IsSmoothWeightedModel
    (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (μ : @Measure L.M (@borel L.M L.topology)) (ρ : L.M → ℝ) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : T2Space L.M := L.t2
  letI : MeasurableSpace L.M := borel L.M
  letI : BorelSpace L.M := ⟨rfl⟩
  CheegerGromovCompactness.MetricComplete L ∧ IsProbabilityMeasure μ ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y : L.M, 0 < ρ y) ∧
    (μ = (riemannianVolumeMeasure (I := I) (M := L.M) L.metric).withDensity
      (fun y => ENNReal.ofReal (ρ y)))

/-- Measure-preserving isometry of two smooth weighted models: an equivalence preserving the
Riemannian distance and pushing `μ₁` to `μ₂`. -/
def WeightedModelIsometric
    (L₁ : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (μ₁ : @Measure L₁.M (@borel L₁.M L₁.topology))
    (L₂ : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (μ₂ : @Measure L₂.M (@borel L₂.M L₂.topology)) : Prop :=
  letI : TopologicalSpace L₁.M := L₁.topology
  letI : ChartedSpace H L₁.M := L₁.charted
  letI : IsManifold I ∞ L₁.M := L₁.smooth
  letI : TopologicalSpace L₂.M := L₂.topology
  letI : ChartedSpace H L₂.M := L₂.charted
  letI : IsManifold I ∞ L₂.M := L₂.smooth
  letI : MeasurableSpace L₁.M := borel L₁.M
  letI : MeasurableSpace L₂.M := borel L₂.M
  letI : BorelSpace L₂.M := ⟨rfl⟩
  ∃ e : L₁.M ≃ L₂.M,
    (∀ x y, riemannianEDistOf (I := I) L₁.metric x y =
      riemannianEDistOf (I := I) L₂.metric (e x) (e y)) ∧
    Measurable e ∧ μ₂ = Measure.map e μ₁

/-- Smooth pointed weighted convergence of the rescaled slices to a complete model `L` with
probability measure `μ` and smooth positive density `ρ`, in the sense of the manuscript's
`lem:weighted-slice-limits`: the metrics converge in `C^∞` on compact sets
(`PointedRiemannianConverges`), the approximating basepoints `xseq` may vary with the sequence,
and on every compact `K ⊆ L.M`, restricting the slice measure to the chart target before
transporting via `(Φ.partialDiffeomorph k).invFun` yields the smooth density representative
`ρk k dV_L` on `K`, with `ρk → ρ` in `C^∞` on compact sets. -/
noncomputable def SmoothWeightedSliceConverges
    (z : TerminalKernel S K) (τseq : ℕ → ℝ) (φ : ℕ → ℕ) (xseq : ℕ → M)
    (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (μ : @Measure L.M (@borel L.M L.topology)) (ρ : L.M → ℝ) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : T2Space L.M := L.t2
  letI : MeasurableSpace L.M := borel L.M
  letI : BorelSpace L.M := ⟨rfl⟩
  CheegerGromovCompactness.MetricComplete L ∧ IsProbabilityMeasure μ ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y : L.M, 0 < ρ y) ∧
    (μ = (riemannianVolumeMeasure (I := I) (M := L.M) L.metric).withDensity
      (fun y => ENNReal.ofReal (ρ y))) ∧
    ∃ Φ : CheegerGromovCompactness.PointedRiemannianConvergenceMaps
        (weightedSlicePointedSeq (S := S) (T := T) τseq xseq) L φ,
      ∃ _ : CheegerGromovCompactness.PointedRiemannianConverges
        (weightedSlicePointedSeq (S := S) (T := T) τseq xseq) L φ Φ,
        ∃ ρk : ℕ → L.M → ℝ,
          (∀ k : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρk k)) ∧
          (∀ (k : ℕ) (y : L.M), 0 < ρk k y) ∧
          (∀ K : Set L.M, IsCompact K → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
            K ⊆ (Φ.partialDiffeomorph k).source ∧
            letI : MeasurableSpace
                ((weightedSlicePointedSeq (S := S) (T := T) τseq xseq).obj (φ k)).M := borel M
            Measure.restrict
              (Measure.map (Φ.partialDiffeomorph k).invFun
                (Measure.restrict (z.measureVal (T - τseq (φ k)) : Measure M)
                  (Φ.partialDiffeomorph k).target)) K =
              Measure.restrict
                ((riemannianVolumeMeasure (I := I) (M := L.M) L.metric).withDensity
                  (fun y => ENNReal.ofReal (ρk k y))) K) ∧
          SmoothConvergesOn (I' := I) (N := L.M) (U := Set.univ) ρk ρ

/-- Lemma `lem:weighted-slice-limits` (manuscript lines 937--996), stated for the
Gromov--Prokhorov metric on full-support metric probability spaces.

The curve `τ ↦ [M, d_{τ^{-1}g(T-τ)}, ν_{z;T-τ}]` is continuous on `(0,T)` (a conclusion, not a
hypothesis).  The subsequential hypothesis is the genuine smooth one:
`SmoothWeightedSliceConverges`, combining pointed metric convergence of the rescaled slices (with
possibly varying approximating basepoints) with `C^∞` convergence of the locally transported
densities on compact sets to a complete probability model of total mass one.  The finite-set
clause is a finite family of smooth weighted models up to `WeightedModelIsometric` (without
basepoint preservation).  Both the slice spaces and the GP cluster points `Plim`, `Qlim` carry
`FullSupport`, matching manuscript line 943. -/
def LemWeightedSliceLimitsStatement : Prop :=
  Module.finrank ℝ E = 3 →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    ∀ z : TerminalKernel S K,
      (∀ τ : ℝ, 0 < τ → τ < T →
        (weightedSliceSpace (S := S) (K := K) z τ).FullSupport) →
      (∀ τ0 : ℝ, 0 < τ0 → τ0 < T →
        Tendsto (fun τ : ℝ =>
          gromovProkhorovDist (weightedSliceSpace (S := S) (K := K) z τ)
            (weightedSliceSpace (S := S) (K := K) z τ0)) (𝓝 τ0) (𝓝 0)) ∧
      ((∀ τseq : ℕ → ℝ, (∀ i, 0 < τseq i ∧ τseq i < T) →
        Tendsto τseq atTop (𝓝 0) →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (xseq : ℕ → M)
            (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
            (μ : @Measure L.M (@borel L.M L.topology)) (ρ : L.M → ℝ),
              SmoothWeightedSliceConverges (S := S) (K := K) z τseq φ xseq L μ ρ) →
      (∃ (ι : Type u) (_ : Fintype ι)
        (Lf : ι → CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
        (μf : ∀ j : ι, @Measure (Lf j).M (@borel (Lf j).M (Lf j).topology))
        (ρf : ∀ j : ι, (Lf j).M → ℝ),
        (∀ j : ι, IsSmoothWeightedModel (Lf j) (μf j) (ρf j)) ∧
        ∀ (xseq : ℕ → M)
          (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
          (μ : @Measure L.M (@borel L.M L.topology)) (ρ : L.M → ℝ),
          (∃ (τseq : ℕ → ℝ) (φ : ℕ → ℕ),
            (∀ i, 0 < τseq i ∧ τseq i < T) ∧ Tendsto τseq atTop (𝓝 0) ∧
              StrictMono φ ∧
              SmoothWeightedSliceConverges (S := S) (K := K)
                z τseq φ xseq L μ ρ) →
            ∃ j : ι, WeightedModelIsometric (I := I) L μ (Lf j) (μf j)) →
      ∃ Plim : MetricProbabilitySpace.{u},
        Plim.FullSupport ∧
        IsWeightedSliceGPClusterPoint (S := S) (K := K) z Plim ∧
          ∀ Qlim : MetricProbabilitySpace.{u},
            Qlim.FullSupport →
            IsWeightedSliceGPClusterPoint (S := S) (K := K) z Qlim →
              MetricProbabilitySpace.MeasurePreservingIsometry Plim Qlim)


/-- `p` is an `H_3`-center for the probability measure `ν` on the Riemannian manifold `(M,g)` at
backward scale `τ`: `∫ d_g(p,y)^2 dν(y) ≤ H_3 τ`, written as
`Var(δ_p, ν) ≤ H_3 τ` with the Riemannian distance of `g`. -/
def IsH3CenterFor (g : SmoothRiemannianMetric I M) (ν : ProbabilityMeasure M)
    (τ : ℝ) (p : M) : Prop :=
  letI : MetricSpace M := (inducedMetricSpace g)
  variance (diracProba p) ν ≤ ENNReal.ofReal (H3Const * τ)

/-- `p` is an `H_3`-center at time `s` for the terminal kernel `z`:
`Var(δ_p, ν_{z;s}) ≤ H_3 (T-s)` with the Riemannian distance of `S.base.metric s`. -/
def IsH3CenterAt (z : TerminalKernel S K) (s : ℝ) (p : M) : Prop :=
  IsH3CenterFor (S.base.metric s) (z.measureVal s) (T - s) p

/-- The weighted tail integrand of Lemma `lem:br-entropy-tail` (lines 1124--1128):
`∫_{M \ B(p,L√τ)} (τ|R| + τ|∇f|² + τ|Δf| + |f|) dν`. -/
noncomputable def weightedTailIntegral
    (g : SmoothRiemannianMetric I M) (s τ : ℝ) (f : M → ℝ)
    (ν : Measure M) (p : M) (L : ℝ) : ℝ :=
  ∫ y in {y : M | y ∉ riemannianBallOf (I := I) g p (L * Real.sqrt τ)},
    (τ * |S.scalar s y| +
      τ * g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
      τ * |laplacianAt (I := I) (flowG (I := I) S) s f y| +
      |f y|) ∂ν

/-- The chart-center integrand at the end of the proof of Lemma `lem:br-entropy-tail`
(lines 1160--1170), in remaining-time units: `∫_{d_{g(s)}(p,·) ≥ L√τ}
(1 + τ|R| + τ|∇f|² + τ|Δf| + |f|) dν`. -/
noncomputable def chartCenterTailIntegral
    (g : SmoothRiemannianMetric I M) (s τ : ℝ) (f : M → ℝ)
    (ν : Measure M) (p : M) (L : ℝ) : ℝ :=
  ∫ y in {y : M | L * Real.sqrt τ ≤ (riemannianEDistOf (I := I) g p y).toReal},
    (1 + τ * |S.scalar s y| +
      τ * g.inner y (gradientFun (I := I) g f y) (gradientFun (I := I) g f y) +
      τ * |laplacianAt (I := I) (flowG (I := I) S) s f y| +
      |f y|) ∂ν

/-- The first moment `m_p = ∫ d_{g(s)}(p,y) dν(y)` used in the chart-center estimate. -/
noncomputable def meanDistance
    (g : SmoothRiemannianMetric I M) (ν : Measure M) (p : M) : ℝ :=
  ∫ y, (riemannianEDistOf (I := I) g p y).toReal ∂ν

end Section05EarlyVars

section Section05EarlyUniform

/-- Lemma `lem:br-entropy-tail` (manuscript lines 1116--1160): the sharp weighted tail estimate
for a terminal kernel `z` of a closed three-dimensional flow.

At time `s < T`, put `τ = T - s` and `dν = dν_{z;s} = (4πτ)^{-3/2} e^{-f} dV_{g(s)}`.
If `N_z(τ) ≥ -Y` and `τ R(·,u) ≥ -K` for all `s ≤ u < T`, and `p` is an `H_3`-center
(`Var(δ_p, ν) ≤ H_3 τ`), then for every `ε > 0` and `L ≥ 0`,
`∫_{M \ B(p,L√τ)} (τ|R| + τ|∇f|² + τ|Δf| + |f|) dν ≤ C(Y,K,ε) e^{-L²/(4+ε)}`.
The constant `C` is quantified before all manifold and flow data `(M, T, S, K, z, s, p, L)`, so
one choice applies uniformly to every flow with common `Y`, `K`, and `ε`.  Smoothness of the
terminal density is not assumed separately (it follows from `lem:br-terminal-measures`). -/
def LemBrEntropyTailStatement : Prop :=
  ∀ (Y Kc : ℝ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E]
        (H : Type uH) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H)
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M]
        [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
        letI : MeasurableSpace M := borel M
        letI : BorelSpace M := ⟨rfl⟩
        Module.finrank ℝ E = 3 →
        ∀ (T : ℝ) (hT : 0 < T)
          (S : SolutionOn (I := I) (M := M)
            (RealTimeInterval.closedOpen 0 T hT))
          (K : M → ℝ → M → ℝ → ℝ),
          IsClosedRicciFlowHeatKernel (S := S) (K := K) →
          ∀ (z : TerminalKernel S K)
            (s : ℝ) (_hs : s ∈ Set.Ico 0 T) (p : M) (L : ℝ), 0 ≤ L →
            -Y ≤ terminalNashEntropy (S := S) (K := K) z (T - s) →
            (∀ u ∈ Set.Ico s T, ∀ y : M, -Kc ≤ (T - s) * S.scalar u y) →
            IsH3CenterAt (S := S) (K := K) z s p →
            weightedTailIntegral (S := S) (T := T) (S.base.metric s) s (T - s)
                (terminalKernelPotential (S := S) (K := K) z s) (z.measure ⟨s, _hs⟩) p L ≤
              C * Real.exp (-(L ^ 2) / (4 + ε))


/-- Lemma `lem:br-entropy-tail-regular` (manuscript lines 1185--1240): the weighted-tail
estimate for regular poles `(x,t)`.

For `s < t`, put `τ = t - s` and `dν = dν_{x,t;s} = (4πτ)^{-3/2} e^{-f} dV_{g(s)}`.
If `N_{x,t}(τ) ≥ -Y` and `τ R(·,u) ≥ -K` for all `s ≤ u ≤ t`, then the estimate of
`lem:br-entropy-tail` holds for `ν` at every `H_3`-center `p`, and the chart-center estimate at
the end of its proof holds for `ν` at every point `p`, with constants depending only on `Y`, `K`
and (in the first estimate) `ε`.  The constants `C0` and `Ceps` are quantified before all manifold
and flow data `(M, T, S, K)`, so one choice applies uniformly across any sequence of manifolds,
flows, and regular poles with common `Y`, `K`, and `ε` (`paper/generic-type-i.tex:1193–1197`). -/
def LemBrEntropyTailRegularStatement : Prop :=
  ∀ (Y Kc : ℝ), ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (ε : ℝ), 0 < ε → ∃ Ceps : ℝ, 0 ≤ Ceps ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E]
        (H : Type uH) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H)
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M]
        [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
        letI : MeasurableSpace M := borel M
        letI : BorelSpace M := ⟨rfl⟩
        Module.finrank ℝ E = 3 →
        ∀ (T : ℝ) (hT : 0 < T)
          (S : SolutionOn (I := I) (M := M)
            (RealTimeInterval.closedOpen 0 T hT))
          (K : M → ℝ → M → ℝ → ℝ),
          ∀ (h : IsClosedRicciFlowHeatKernel (S := S) (K := K)),
          ∀ (x : M) (t : ℝ) (ht : t ∈ Set.Ico 0 T)
            (s : ℝ) (hs : s ∈ Set.Ico 0 T) (hst : s < t),
            let ν : ProbabilityMeasure M :=
              ⟨conjHeatKernelMeasure S K x t s,
                isProbabilityMeasure_conjHeatKernelMeasure_of_closed
                  (S := S) (K := K) h ht hs (le_of_lt hst)⟩
            let g : SmoothRiemannianMetric I M := S.base.metric s
            let f : M → ℝ := (fun y => conjHeatKernelPotential (E := E) K x t y s);
            -Y ≤ pointedNashEntropy (E := E) S K x t (t - s) →
            (∀ u ∈ Set.Icc s t, ∀ y : M, -Kc ≤ (t - s) * S.scalar u y) →
            (∀ (p : M) (L : ℝ), 0 ≤ L →
              IsH3CenterFor g ν (t - s) p →
              weightedTailIntegral (S := S) (T := T) g s (t - s) f
                  (ν : Measure M) p L ≤
                Ceps * Real.exp (-(L ^ 2) / (4 + ε))) ∧
            (∀ (p : M) (L : ℝ), 1 ≤ L →
              chartCenterTailIntegral (S := S) (T := T) g s (t - s) f
                  (ν : Measure M) p L ≤
                C0 * Real.exp (-((max 0 (L - 1 -
                  meanDistance g (ν : Measure M) p / Real.sqrt (t - s))) ^ 2) / 4))

end Section05EarlyUniform

end GenericTypeI
