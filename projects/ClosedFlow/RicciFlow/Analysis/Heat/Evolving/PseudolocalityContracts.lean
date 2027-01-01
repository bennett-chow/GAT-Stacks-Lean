/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.PerelmanV
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import DifferentialGeometry.Geometry.Metric.Scaling

/-!
# Exact proposed pseudolocality consumer interfaces

These are definitions of propositions, NOT proofs of those propositions.
In particular a declaration ending in `Statement` is an elaborated theorem TYPE.
It is not a theorem accepting or returning evidence of itself. This module has
no `sorry` or added axiom. The original existence scaffold remains separately
unproved. The same K occurs in all conclusions; actual g-dependent operators,
volume measures, Perelman potential and Perelman v are used throughout.

New public theorem names and exact target types are listed in INTERFACES.txt.
Internal general-potential construction choices remain with KernelFoundations;
the terminal-data consumer law is fixed below without requiring callers to
construct another kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

local instance : MeasurableSpace M := borel M

/-- Backward-time density with its pole fixed in the later variable. -/
def terminalDensity (K : KernelFunction M) (p : M) (T τ : ℝ) : M → ℝ :=
  fun y => K p T y (T - τ)

/-- The existing canonical potential, with dimension explicit at this scalar layer. -/
def terminalPotential (n : ℕ) (K : KernelFunction M) (p : M) (T τ : ℝ) : M → ℝ :=
  perelmanPotential n τ (terminalDensity K p T τ)

/-- Dimensionless terminal density; main contracts always set n=finrank E. -/
def normalizedTerminalDensity (n : ℕ) (K : KernelFunction M)
    (p : M) (T τ : ℝ) (y : M) : ℝ :=
  (4 * Real.pi * τ) ^ ((n : ℝ) / 2) * terminalDensity K p T τ y

/-- Earlier-time integral against terminal data, with identity at equal time. -/
def adjointEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) (φ : M → ℝ) (s : ℝ) (y : M) : ℝ :=
  if s = T then φ y else ∫ x, K x T y s * φ x ∂sliceVolume g T

/-- Actual adjoint terminal-data behavior, including the original left endpoint. -/
def AdjointTerminalDataLaw (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ φ : M → ℝ, Continuous φ →
    ContinuousOn (Function.uncurry (adjointEvolution g K T φ)) (Icc a T ×ˢ univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (adjointEvolution g K T φ)) (Ico a T ×ˢ univ) ∧
    (∀ s ∈ Ico a T, ∀ y, HasDerivWithinAt (fun r => adjointEvolution g K T φ r y)
      (-sliceLaplacian g s (adjointEvolution g K T φ s) y -
        volumeRateWithin g a b s y * adjointEvolution g K T φ s y) (Icc a T) s) ∧
    TendstoUniformly (fun s y => adjointEvolution g K T φ s y) φ (𝓝[Ico a T] T) ∧
    (ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (adjointEvolution g K T φ)) (Icc a T ×ˢ univ))

/-- Normalized upper envelope and terminal normal-coordinate leading Gaussian. -/
def ClosedDensityControl (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p : M,
    (∃ C ≥ 0, ∃ δ > 0, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      0 ≤ normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ∧
      normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ≤
        C * Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (4 * τ)) +
          C * τ ^ (Module.finrank ℝ E + 1)) ∧
    (∀ R > (0 : ℝ), TendstoUniformlyOn
      (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
        K p T τ (expMap (g T) p (Real.sqrt τ • v)))
      (fun v => Real.exp (-(g T).inner p v v / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2})

/-- The exact diagonal boundary used by the pseudolocality limit argument. -/
def DiagonalBoundaryLaw (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p : M,
    Tendsto (fun τ => terminalPotential (Module.finrank ℝ E) K p T τ p)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0) ∧
    Tendsto (fun τ => Real.sqrt τ * terminalPotential (Module.finrank ℝ E) K p T τ p)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0)

/-- Weighted terminal entropy. Only eventual integrability is claimed when the
weight is bounded only near the pole time. The weight may be signed. -/
def WeightedTerminalEntropyLaw (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p : M, ∀ w : ℝ → M → ℝ, ∀ w₀ : ℝ,
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ)) →
    (∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C) →
    Tendsto (Function.uncurry w) (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p))
      (𝓝 w₀) →
    (∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
        terminalDensity K p T τ y * w τ y) (sliceVolume g (T - τ))) ∧
    Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y *
      terminalDensity K p T τ y * w τ y ∂sliceVolume g (T - τ))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀))

/-- Weak terminal pairing with bounded, measurable, moving test functions. -/
def WeightedTerminalMassLaw (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p : M, ∀ w : ℝ → M → ℝ, ∀ w₀ : ℝ,
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ)) →
    (∃ C ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ C) →
    Tendsto (Function.uncurry w) (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p))
      (𝓝 w₀) →
    (∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0,
      Integrable (fun y => terminalDensity K p T τ y * w τ y) (sliceVolume g (T - τ))) ∧
    Tendsto (fun τ => ∫ y, terminalDensity K p T τ y * w τ y ∂sliceVolume g (T - τ))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 w₀)

/-- Absolute entropy envelope and the ordered small-time/large-radius tail law. -/
def ClosedEntropyControl (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p : M,
    (∃ C ≥ 0, ∃ δ > 0, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y| ≤
        C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (8 * τ)) +
            C * Real.sqrt τ) ∧
    (∀ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)),
        ∫ y in (riemannianBallOf (g T) p (A * Real.sqrt τ))ᶜ,
          |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y|
            ∂sliceVolume g (T - τ) ≤ ε)

/-- Same K, arbitrary smaller slab. No off-domain equality is requested. -/
def RestrictionLaw (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ c d, a ≤ c → c < d → d ≤ b → IsEvolvingHeatKernel g c d K

/-- All additional shared CLOSED analytic outputs refer to the same actual K. -/
structure ClosedAnalyticOutputs (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop where
  adjointData : AdjointTerminalDataLaw g K a b
  density : ClosedDensityControl g K a b
  diagonal : DiagonalBoundaryLaw (E := E) K a b
  weightedEntropy : WeightedTerminalEntropyLaw g K a b
  entropyControl : ClosedEntropyControl g K a b
  movingTest : WeightedTerminalMassLaw g K a b
  restriction : RestrictionLaw g K a b

/-- Main shared producer target TYPE. Its analytic outputs are conclusions. -/
def closedKernelForPseudolocalityStatement [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Prop :=
  a < b → MetricFamilyLocallySmoothOn g a b →
    ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K ∧
      ClosedAnalyticOutputs g K a b ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel g a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b)

/-- An equivalent consumer-oriented route: prove the additional laws for every
kernel satisfying the reviewed contract, and use the separate existence theorem. -/
def closedKernelAnalysisStatement [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Prop :=
  a < b → MetricFamilyLocallySmoothOn g a b →
    ∀ K : KernelFunction M, IsEvolvingHeatKernel g a b K → ClosedAnalyticOutputs g K a b

/-- Actual endpoint-safe forward differential residual, with zero potential. -/
def forwardResidual (g : ℝ → SmoothRiemannianMetric I M)
    (P : KernelFunction M) (b : ℝ) (x : M) (t : ℝ) (y : M) (s : ℝ) : ℝ :=
  derivWithin (fun r => P x r y s) (Icc s b) t -
    sliceLaplacian g t (fun z => P z t y s) x

/-- The signed parametrix's actual later-variable delta law and absolute-mass bound. -/
def SignedApproximateIdentity (g : ℝ → SmoothRiemannianMetric I M)
    (P : KernelFunction M) (a b : ℝ) : Prop :=
  (∀ s ∈ Ico a b, ∀ y, ∀ t ∈ Ioc s b,
    Integrable (fun x => P x t y s) (sliceVolume g t)) ∧
  (∀ s ∈ Ico a b, ∀ y, ∃ B ≥ 0,
    ∀ᶠ t in 𝓝[Ioc s b] s, (∫ x, |P x t y s| ∂sliceVolume g t) ≤ B) ∧
  (∀ s ∈ Ico a b, ∀ y, ∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun t => ∫ x, P x t y s * φ x ∂sliceVolume g t)
      (𝓝[Ioc s b] s) (𝓝 (φ y)))

/-- Actual pointwise residual bound; it is not an integral-operator norm bound. -/
def ResidualBound (g : ℝ → SmoothRiemannianMetric I M)
    (P : KernelFunction M) (a b : ℝ) (N : ℕ) (A h₀ : ℝ) : Prop :=
  ∀ s t, a ≤ s → s < t → t ≤ b → t - s ≤ h₀ → ∀ x y,
    |forwardResidual g P b x t y s| ≤ A * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)

/-- Duhamel identity, genuine integrability, and the numerical absolute error. -/
def FiniteRemainderLaw (g : ℝ → SmoothRiemannianMetric I M)
    (K P : KernelFunction M) (a b : ℝ) (N : ℕ) (A h₀ : ℝ) : Prop :=
  ∀ s t, a ≤ s → s < t → t ≤ b → t - s ≤ h₀ → ∀ x y,
    (∀ r ∈ Ioo s t, Integrable (fun z =>
      K x t z r * forwardResidual g P b z r y s) (sliceVolume g r)) ∧
    IntegrableOn (fun r => ∫ z, K x t z r * forwardResidual g P b z r y s
      ∂sliceVolume g r) (Ioo s t) ∧
    K x t y s - P x t y s =
      -(∫ r in Ioo s t, ∫ z, K x t z r * forwardResidual g P b z r y s ∂sliceVolume g r) ∧
    |K x t y s - P x t y s| ≤
      A / ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
        (t - s) ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2)

/-- General comparison engine TYPE, deliberately allowing a signed P. Applied
on each cap, the same supplied A must appear in the conclusion. -/
def finiteParametrixComparisonStatement (g : ℝ → SmoothRiemannianMetric I M)
    (K P : KernelFunction M) (a b : ℝ) (N : ℕ) (A h₀ : ℝ) : Prop :=
  a < b → MetricFamilyLocallySmoothOn g a b → IsEvolvingHeatKernel g a b K →
    KernelSmoothOn (I := I) P a b → SignedApproximateIdentity g P a b →
    (Module.finrank ℝ E : ℝ) / 2 < N → 0 ≤ A → 0 < h₀ →
    ResidualBound g P a b N A h₀ → FiniteRemainderLaw g K P a b N A h₀

/-- The actual constant metric scaling and affine forward time change. -/
def rescaledMetricFamily (g : ℝ → SmoothRiemannianMetric I M)
    (scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ) : ℝ → SmoothRiemannianMetric I M :=
  fun r => scaleMetric scale hscale (g (t₀ + r / scale))

/-- Rescale the density itself; no second kernel is selected. -/
def rescaledKernel (n : ℕ) (K : KernelFunction M) (scale t₀ : ℝ) : KernelFunction M :=
  fun x t y s => scale ^ (-(n : ℝ) / 2) * K x (t₀ + t / scale) y (t₀ + s / scale)

/-- Kernel equation, both pole laws, mass and analytic outputs after rescaling,
plus the exact identity of normalized potentials on the physical domain. -/
def parabolicKernelRescalingStatement (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ) : Prop :=
  a < b → MetricFamilyLocallySmoothOn g a b → IsEvolvingHeatKernel g a b K →
    let ĝ := rescaledMetricFamily g scale hscale t₀
    let Khat := rescaledKernel (Module.finrank ℝ E) K scale t₀
    IsEvolvingHeatKernel ĝ (scale * (a - t₀)) (scale * (b - t₀)) Khat ∧
    ClosedAnalyticOutputs ĝ Khat (scale * (a - t₀)) (scale * (b - t₀)) ∧
    ∀ T ∈ Ioc a b, ∀ p, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
      terminalPotential (Module.finrank ℝ E) Khat p (scale * (T - t₀)) (scale * τ) y =
        terminalPotential (Module.finrank ℝ E) K p T τ y



section RicciConsumer
variable {D : RealTimeInterval}

/-- Reuse the actual library Perelman v, with the actual reversed Ricci family. -/
def terminalV (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (p : M) (T : ℝ) : ℝ → M → ℝ :=
  perelmanV (reverseFamily (flowG S) T) (fun τ => S.scalar (T - τ))
    (terminalDensity K p T)

/-- The weighted Harnack pairing for the SAME forward heat evolution and K. -/
def harnackPairing (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (p : M) (T s₀ : ℝ) (φ : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ y, terminalV S K p T τ y * kernelEvolution S.base.metric K s₀ φ (T - τ) y
    ∂sliceVolume S.base.metric (T - τ)

/-- F in the terminal weighted entropy argument. -/
def entropyPairing (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (p : M) (T s₀ : ℝ) (φ : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y *
    kernelEvolution g K s₀ φ (T - τ) y ∂sliceVolume g (T - τ)

/-- D in the mixed term; no division by the test mass is made. -/
def laplacianPairing (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (p : M) (T s₀ : ℝ) (φ : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ y, terminalDensity K p T τ y *
    sliceLaplacian g (T - τ) (kernelEvolution g K s₀ φ (T - τ)) y
      ∂sliceVolume g (T - τ)

/-- Actual weighted identities and monotonicity, before the terminal argument. -/
def ClosedWeightedIdentities (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  ∀ T ∈ Ioc a b, ∀ p, ∀ s₀ ∈ Ico a T, ∀ φ : M → ℝ,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
    (∀ τ ∈ Ioc (0 : ℝ) (T - s₀),
      (∫ y, terminalDensity K p T τ y * kernelEvolution S.base.metric K s₀ φ (T - τ) y
        ∂sliceVolume S.base.metric (T - τ)) = kernelEvolution S.base.metric K s₀ φ T p) ∧
    (∀ τ ∈ Ioo (0 : ℝ) (T - s₀),
      HasDerivAt (entropyPairing S.base.metric K p T s₀ φ)
        ((∫ y, ((S.base.metric (T - τ)).inner y
          (gradientFun (S.base.metric (T - τ)) (terminalPotential (Module.finrank ℝ E) K p T τ) y)
          (gradientFun (S.base.metric (T - τ)) (terminalPotential (Module.finrank ℝ E) K p T τ) y) +
          S.scalar (T - τ) y) * terminalDensity K p T τ y *
            kernelEvolution S.base.metric K s₀ φ (T - τ) y ∂sliceVolume S.base.metric (T - τ)) -
          (Module.finrank ℝ E : ℝ) * kernelEvolution S.base.metric K s₀ φ T p / (2 * τ)) τ) ∧
    (∀ τ ∈ Ioo (0 : ℝ) (T - s₀),
      harnackPairing S K p T s₀ φ τ =
        τ * deriv (entropyPairing S.base.metric K p T s₀ φ) τ +
        entropyPairing S.base.metric K p T s₀ φ τ -
        (Module.finrank ℝ E : ℝ) / 2 * kernelEvolution S.base.metric K s₀ φ T p -
        2 * τ * laplacianPairing S.base.metric K p T s₀ φ τ) ∧
    ((∀ y, 0 ≤ φ y) → AntitoneOn (harnackPairing S K p T s₀ φ) (Ioc 0 (T - s₀)))

/-- The metric identity is an input; the same explicit density's v scaling is
the conclusion. Constructing the rescaled Ricci solution is a geometry task. -/
def ricciVRescalingStatement {Dhat : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Shat : SolutionOn (I := I) (M := M) Dhat)
    (K : KernelFunction M) (a b scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ) : Prop :=
  IsEvolvingHeatKernel S.base.metric a b K →
    (∀ r, Shat.base.metric r = rescaledMetricFamily S.base.metric scale hscale t₀ r) →
    ∀ T ∈ Ioc a b, ∀ p, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
      terminalV Shat (rescaledKernel (Module.finrank ℝ E) K scale t₀)
        p (scale * (T - t₀)) (scale * τ) y = scale ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          terminalV S K p T τ y

/-- Closed Ricci-flow outputs actually consumed by pseudolocality. -/
structure ClosedRicciOutputs (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (a b : ℝ) : Prop where
  weightedIdentities : ClosedWeightedIdentities S K a b
  volumeRate : ∀ s ∈ Icc a b, ∀ y,
    volumeRateWithin S.base.metric a b s y = -S.scalar s y
  equation : ∀ T ∈ Ioc a b, ∀ p, ∀ s ∈ Ico a T, ∀ y,
    HasDerivWithinAt (fun r => K p T y r)
      (-sliceLaplacian S.base.metric s (fun z => K p T z s) y +
        S.scalar s y * K p T y s) (Icc a T) s
  harnack : ∀ T ∈ Ioc a b, ∀ p, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y,
    terminalV S K p T τ y ≤ 0
  pairing : ∀ T ∈ Ioc a b, ∀ p, ∀ s₀ ∈ Ico a T, ∀ φ : M → ℝ,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ φ → (∀ y, 0 ≤ φ y) →
    (∀ τ ∈ Ioc (0 : ℝ) (T - s₀), Integrable
      (fun y => terminalV S K p T τ y * kernelEvolution S.base.metric K s₀ φ (T - τ) y)
      (sliceVolume S.base.metric (T - τ))) ∧
    (∀ τ ∈ Ioc (0 : ℝ) (T - s₀), harnackPairing S K p T s₀ φ τ ≤ 0) ∧
    Tendsto (harnackPairing S K p T s₀ φ) (𝓝[Ioc (0 : ℝ) (T - s₀)] 0) (𝓝 0)
  diagonalLower : ∀ T ∈ Ioc a b, ∀ p, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ C : ℝ,
    (∀ ρ ∈ Ioc (0 : ℝ) τ, S.scalar (T - ρ) p ≤ C) →
    terminalPotential (Module.finrank ℝ E) K p T τ p ≤ C * τ / 3 ∧
    (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-C * τ / 3) ≤
      terminalDensity K p T τ p

/-- Ricci consumer theorem TYPE. No Harnack, entropy or kernel conclusion is an
input. The geometric slab and endpoint-extension hypotheses are explicit. -/
def closedRicciKernelForPseudolocalityStatement [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (a b : ℝ) : Prop :=
  a < b → IsSolutionOn S → Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric a b →
    ∃ K : KernelFunction M, IsEvolvingHeatKernel S.base.metric a b K ∧
      ClosedAnalyticOutputs S.base.metric K a b ∧ ClosedRicciOutputs S K a b ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel S.base.metric a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b)

end RicciConsumer
end RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
local instance : MeasurableSpace M := borel M

/-- Retain the actual geometric parametrix, with the required variable order. -/
def atlasParametrix (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (J₀ J : Set ℝ)
    (atlas : HeatParametrix.NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (N : ℕ) : KernelFunction M :=
  fun x t y s => HeatParametrix.normalParametrix g atlas.coefficients atlas.domain
    atlas.radius N s (t, y, x)

/-- Actual geometric producer TYPE. A and h₀ are outputs; residual estimates are
not assumed as fields of the atlas. The headline above retains its general model. -/
def actualParametrixRemainderStatement
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (J₀ J : Set ℝ)
    (atlas : HeatParametrix.NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (a b : ℝ) : Prop :=
  a < b → Icc a b ⊆ J → MetricFamilyLocallySmoothOn g a b →
    ∀ N : ℕ, (Module.finrank ℝ E : ℝ) / 2 < N →
      let P := atlasParametrix basis g J₀ J atlas N
      KernelSmoothOn (I := I) P a b ∧ SignedApproximateIdentity g P a b ∧
      ∃ A ≥ 0, ∃ h₀ > 0, ResidualBound g P a b N A h₀ ∧
        ∀ K : KernelFunction M, IsEvolvingHeatKernel g a b K →
          FiniteRemainderLaw g K P a b N A h₀
end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
