import DifferentialGeometry.Geometry.Metric.DeTurck.HarmonicMapTension
import RicciFlow.Bamler.MetricFlow.Centers
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Proposed interfaces for the November 30 editorial edition. Each definition is a
formula or a predicate on supplied data. Existence and the geometric identification
of these data are separate nodes in the blueprint. -/
noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Pullback

namespace BamlerLai.Blueprint

/-- The spherical dimension and axial dimension are independent input parameters.
This avoids truncated natural subtraction in the coefficient of the cubic ODE. -/
def sphereScaleSq (d : ℕ) (t : ℝ) : ℝ := 2 * ((d : ℝ) - 1) * (-t)

/-- Original time of the pointed slice -1 when the metric is multiplied by λ². -/
def markedTime (t₀ : ℝ) (scale : ℝ) (_ : 0 < scale) : ℝ := t₀ - (scale ^ 2)⁻¹

/-- Spatial domain uses a strict ball; the inverse accuracy sets the jet order. -/
def neckOrder (δ : ℝ) : ℕ := ⌊δ⁻¹⌋₊

/-- Smooth chart and central-fiber clauses of Definition 2.6. F is the
spherical quotient. The tensor estimate for the pulled-back metric at scale r
belongs to the full neck predicate. -/
def IsMarkedNeckChart {k : ℕ} {E₁ E₂ H₁ H₂ F M : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace F] [TopologicalSpace M]
    [ChartedSpace H₁ F] [ChartedSpace H₂ M]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (δ : ℝ) (p : M) (chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k) × F) M) : Prop :=
  let Ic := (𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod I₁
  0 < δ ∧ δ < 1 ∧
    chart.source = Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ⁻¹ ×ˢ univ ∧
    ContMDiffOn Ic I₂ ∞ chart chart.source ∧ ContMDiffOn I₂ Ic ∞ chart.symm chart.target ∧
    ∃ y : F, (0, y) ∈ chart.source ∧ chart (0, y) = p

/-- The cylinder interpolation power. Apply with j < p and radius at least one. -/
def interpolationExponent (n p j : ℕ) : ℝ :=
  ((p : ℝ) - j) / ((p : ℝ) + (n : ℝ) / 2)

/-- Proposed theorem type for the scalar Euclidean part of the interpolation
lemma. H and D are upper bounds for the C^p and ordinary L² norms. Using
bounds avoids a convention about suprema of jets on an open ball. -/
def EuclideanInteriorInterpolation (n p : ℕ) : Prop :=
  let E := EuclideanSpace ℝ (Fin n)
  let B : Set E := Metric.ball 0 1
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), j < p → ∀ (v : E → ℝ) (H D : ℝ),
    0 ≤ H → 0 ≤ D → ContDiffOn ℝ p v B →
    (∀ l ≤ p, ∀ x ∈ B, ‖iteratedFDerivWithin ℝ l v B x‖ ≤ H) →
    (∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2)) ≤ ENNReal.ofReal (D ^ 2) →
    ∀ l ≤ j, ∀ x ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
      ‖iteratedFDerivWithin ℝ l v B x‖ ≤
        C * H ^ (1 - interpolationExponent n p j) * D ^ interpolationExponent n p j

/-- Equation (4.17) on a fixed material manifold with two time-dependent metrics.
Time differentiation is pointwise in the source. Smooth dependence of the maps
and inverses, estimates and the identity initial map are separate obligations. -/
def SatisfiesMovingHMHF {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (times : Set ℝ) (source target : ℝ → SmoothRiemannianMetric I M)
    (χ : ℝ → (M ≃ₘ⟮I, I⟯ M)) : Prop :=
  ∀ t ∈ times, ∀ x : M,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => χ s x) times t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (diffeoTension (source t) (target t) (χ t) (χ t x)))

/-- Existence and inverse-smoothness part of Claim 4.16. The same family
provides every time slice. The cylinder, graft bounds, Lipschitz uniqueness
class, displacement and pushed metric estimates are additional parts of 4.16. -/
def AdmitsSmoothIdentityGauge {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (a b : ℝ) (source target : ℝ → SmoothRiemannianMetric I M) : Prop :=
  a < b ∧ ∃ χ : ℝ → (M ≃ₘ⟮I, I⟯ M), χ a = Diffeomorph.refl I M ∞ ∧
    SatisfiesMovingHMHF (Icc a b) source target χ ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => χ q.1 q.2)
      (Icc a b ×ˢ univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (χ q.1).symm q.2)
      (Icc a b ×ˢ univ)

/-- Positive finite radii and infinity share one codomain. Radius lower bounds
and the C¹ property on the finite locus belong to the radius producer. -/
def cutoffTail (ε : ℝ) (R : ENNReal) : ℝ :=
  if R = ⊤ then 0 else Real.exp (-(((1 - ε) * R.toReal) ^ 2) / 8)

section Modes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V : Submodule ℝ H) [V.HasOrthogonalProjection]

/-- Input w is the localized tensor in the weighted Hilbert space. -/
def lowerAmplitude (η ε : ℝ) (R : ENNReal) (w : H) : ℝ :=
  ‖w - V.starProjection w‖ + η * cutoffTail ε R

/-- The passage to infinite radius controls the projected vector and augmented
norm uniformly in time on compact segments. This predicate supplies the
regularity needed to integrate the a.e. inequalities for the same witnesses. -/
def HasProjectedTimeControl (times : Set ℝ) (w : ℝ → H) (radius : ℝ → ENNReal)
    (η ε : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ times → ∃ K : NNReal,
    LipschitzOnWith K (fun t => V.orthogonalProjectionOnto (w t)) (Icc a b) ∧
    LipschitzOnWith K (fun t => lowerAmplitude V η ε (radius t) (w t)) (Icc a b)

/-- Both inequalities in (5.17)(b), with one localized field, one orthogonal
projection and one Taylor polynomial. The PDE node must construct w from the
metric and cutoff, V from the spectrum above λ, and T from the same jet map. -/
def SatisfiesProjectedODI (times : Set ℝ) (w : ℝ → H) (radius : ℝ → ENNReal)
    (L : V →L[ℝ] V) (T : V → H) (J : ℕ) (cut η ε Ccut Corder : ℝ) : Prop :=
  let v := fun t => V.orthogonalProjectionOnto (w t)
  let b := fun t => lowerAmplitude V η ε (radius t) (w t)
  ∀ᵐ t ∂volume.restrict times, ∃ (dv : V) (db : ℝ),
    HasDerivAt v dv t ∧ HasDerivAt b db t ∧
    ‖dv - L (v t) - V.orthogonalProjectionOnto (T (v t))‖ ≤
      Corder * ‖v t‖ ^ (J + 1) + Ccut * Real.sqrt η * b t ∧
    db ≤ (cut + Ccut * Real.sqrt η) * b t +
      ‖T (v t) - V.starProjection (T (v t))‖ + Corder * ‖v t‖ ^ (J + 1)
end Modes

/-- Metric-flow input to the endpoint-neck theorem. The two points inhabit
different time slices. The dimensional Hₙ is supplied at specialization. -/
abbrev EarlierCenter {I : Set ℝ} (F : Bamler.MetricFlow I) (H : NNReal)
    {s t : I} (hst : s ≤ t) (later : F.Slice t) (earlier : F.Slice s) : Prop :=
  F.IsHCenter H s t hst later earlier

/-- Vector field in (8.2); d = n − k. Matrix multiplication and trace are
essential here; entrywise products do not define this ODE. -/
def quadraticRHS {k : ℕ} (d : ℕ) (U : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (-Real.sqrt 2) • U ^ 2 + Matrix.trace (U ^ 2) • U + (4 - (d : ℝ)) • U ^ 3

/-- Componentwise formulation avoids choosing a matrix norm. Values of the
ambient representative outside the open interval do not enter any law. -/
def CubicTrajectoryOn {k : ℕ} (d : ℕ) (b : WithTop ℝ)
    (U : ℝ → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ t : ℝ, (t : WithTop ℝ) < b → (-(U t)).PosSemidef ∧ ∀ i j,
    HasDerivAt (fun s => U s i j) (quadraticRHS d (U t) i j) t) ∧
  ∀ i j, Filter.Tendsto (fun t => U t i j) Filter.atBot (nhds 0)

/-- Forward maximality on a negative ray; agreement is tested on the common
domain. Uniqueness of two maximal representatives must also be stated there. -/
def IsMaximalCubicTrajectory {k : ℕ} (d : ℕ) (b : WithTop ℝ)
    (U : ℝ → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  CubicTrajectoryOn d b U ∧ ∀ (c : WithTop ℝ) (V : ℝ → Matrix (Fin k) (Fin k) ℝ),
    b < c → CubicTrajectoryOn d c V →
    ¬ ∀ t : ℝ, (t : WithTop ℝ) < b → U t = V t

/-- Quantitative shadow of the actual projected matrix C on a negative tail.
Componentwise bounds are equivalent to a matrix-norm bound up to a constant
depending on k. The positive error constant is supplied by the producer. -/
def MatchesProjection {k : ℕ} (C U : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (terminal K : ℝ) (b : WithTop ℝ) : Prop :=
  0 < K ∧ ∀ t ≤ terminal - K, (t : WithTop ℝ) < b ∧ ∀ i j,
    |C t i j - U t i j| ≤ K / (terminal - t + 10) ^ 3

/-- Existence has a prescribed uniform error bound. For uniqueness allow
any finite error constant for the competing trajectory, as used in 8.23.
The two representatives agree everywhere on their maximal domain. -/
def HasUniqueCubicShadow {k : ℕ} (d : ℕ) (C : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (terminal K : ℝ) : Prop :=
  ∃ (b : WithTop ℝ) (U : ℝ → Matrix (Fin k) (Fin k) ℝ),
    IsMaximalCubicTrajectory d b U ∧ MatchesProjection C U terminal K b ∧
    ∀ (c : WithTop ℝ) (V : ℝ → Matrix (Fin k) (Fin k) ℝ),
      IsMaximalCubicTrajectory d c V → (∃ K', MatchesProjection C V terminal K' c) →
      b = c ∧ ∀ t : ℝ, (t : WithTop ℝ) < b → U t = V t

/-- Sorted invariant values as in Theorem 1.5, including k = 0 for padding. -/
abbrev OrderedInvariant (k : ℕ) := {q : Fin k → NNReal // Monotone q}

def zeroMultiplicity {k : ℕ} (q : OrderedInvariant k) : ℕ :=
  (Finset.univ.filter (fun i => q.val i = 0)).card

end BamlerLai.Blueprint
