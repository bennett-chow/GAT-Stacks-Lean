/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Operator.GradientPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-!
# Global capacity from native Hermitian SNC section profiles

The same physical Riemannian metric is transported through the supplied native SNC charts.
The localizations converge in gradient error, retaining the nonzero localization gradient.
-/
noncomputable section
open Set Filter MeasureTheory Bundle ContinuousAlternatingMap
open scoped Bundle Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.MixedMass
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.MixedLogCapacity
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
universe u v w

/-- The SAME single section profile, without a spatial localization factor. -/
def localProfile (n : ℕ) (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ) (k : ℕ) : Model (n + 2) → ℝ :=
  divisorProfile (SNCSectionCapacity.sectionFunction n s m a) ψ ((k : ℝ) + 1)

/-- The extra local estimate: derive the d(theta) term against the varying physical metric.
Only fixed smooth theta and the original C0 potential hypotheses are inputs. -/
def LocalizedErrorContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ), 0 < r → r < R → R ≤ 1 / 2 →
  ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
    Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
  ∀ (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ), (∀ i ∈ s, 0 < m i) →
  ∀ (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ),
    ContDiffOn ℂ ∞ a Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), a x ≠ 0) →
    ContDiffOn ℝ ∞ ψ Ω → ContDiffOn ℝ ∞ θ Ω →
    (∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R, 0 ≤ θ x ∧ θ x ≤ 1) →
    let D := regularSet n Ω s
    let J := UniformCrossingCapacity.innerRegion n Ω s r
    let p := localProfile n s m a ψ
    let e := fun (k : ℕ) (x : Model (n + 2)) => θ x * (p k x - 1)
    (∀ (k : ℕ) (x : D), fderiv ℝ (e k) x =
      θ x • fderiv ℝ (p k) x + (p k x - 1) • fderiv ℝ θ x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Type) (v : τ → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
      (∀ t, ContDiffOn ℝ ∞ (v t) Ω) → (∀ t, IsPSHOn (v t) Ω) →
      (∀ t x, x ∈ Metric.closedBall 0 R → |v t x| ≤ A) →
    ∀ g : τ → LocalMetric (n + 1) D,
      (∀ t, Hermitian (g t)) →
      (∀ t x, x ∈ (D : Set (Model (n + 2))) → fundamentalForm (g t) x = ddC (v t) x) →
      (∀ (t : τ) (k : ℕ),
        IntegrableOn (fun x : D => (p k x - 1)^2 * physicalEnergy (g t) θ x) J
          (physicalMeasure (g t)) ∧
        IntegrableOn (fun x : D => e k x ^ 2) J (physicalMeasure (g t)) ∧
        IntegrableOn (fun x : D => physicalEnergy (g t) (e k) x) J (physicalMeasure (g t)) ∧
        (∀ x : D, physicalEnergy (g t) (e k) x ≤
          2 * (θ x ^ 2 * physicalEnergy (g t) (p k) x +
            (p k x - 1)^2 * physicalEnergy (g t) θ x)) ∧
        (∫ x : D in J, (p k x - 1)^2 * physicalEnergy (g t) θ x ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1) ∧
        (∫ x : D in J, e k x ^ 2 ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
        (∫ x : D in J, physicalEnergy (g t) (e k) x ∂physicalMeasure (g t)) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1))

section Native
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

/-- Actual open nonvanishing locus, proved open by the frozen #734 producer. -/
def sectionDomain (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : TopologicalSpace.Opens M :=
  ⟨regular σ, isOpen_regular h σ⟩

/-- Native Riemannian volume on the ORIGINAL measurable open subtype.
Only the canonical Borel equality is used; local compactness is derived from charts. -/
def volumeOn (U : TopologicalSpace.Opens M)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) U) : Measure U := by
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace U := inferInstance
  have hb : (inferInstance : MeasurableSpace U) = borel U := BorelSpace.measurable_eq
  exact Eq.mp (congrArg (fun ms => @Measure U ms) hb.symm)
    (riemannianVolumeMeasure (I := 𝓘(ℝ, Model (n + 2))) (M := U) g)

/-- Original holomorphic charts, native frames and literal SNC coefficients.
No metric, transport, profile estimate or capacity conclusion is stored here. -/
structure SNCData (σ : HolSection (E := Model (n + 2)) (V := V)) (α : Type w) where
  /-- Original holomorphic invertible chart into the manifold. -/
  q : α → PartialDiffeomorph 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, Model (n + 2))
    (Model (n + 2)) M ∞
  /-- Open coordinate domain on which the SNC presentation holds. -/
  Ω : α → TopologicalSpace.Opens (Model (n + 2))
  /-- The coordinate domain is contained in the chart source. -/
  source_subset : ∀ i, (Ω i : Set (Model (n + 2))) ⊆ (q i).source
  /-- Inner localization radius. -/
  r : α → ℝ
  /-- Outer potential-control radius. -/
  R : α → ℝ
  /-- Strict positivity of the inner radius. -/
  r_pos : ∀ i, 0 < r i
  /-- Strict room between the inner and outer radii. -/
  r_lt_R : ∀ i, r i < R i
  /-- The original outer-radius normalization. -/
  R_le : ∀ i, R i ≤ 1 / 2
  /-- The outer closed ball lies in the coordinate domain. -/
  closedBall_subset : ∀ i, Metric.closedBall 0 (R i) ⊆ (Ω i : Set (Model (n + 2)))
  /-- Original open frame domain in the manifold. -/
  W : α → TopologicalSpace.Opens M
  /-- The chart sends the coordinate domain into the frame domain. -/
  mapsTo_frame : ∀ i, MapsTo (q i) (Ω i : Set (Model (n + 2))) (W i : Set M)
  /-- Actual native rank-one frame section. -/
  e : α → ∀ x : M, V x
  /-- Native local-frame witness on its stated open domain. -/
  frame : ∀ i, IsLocalFrameOn 𝓘(ℂ, Model (n + 2)) ℂ ∞
    (fun _ : Fin 1 => e i) (W i : Set M)
  /-- Selected coordinate divisor indices. -/
  s : α → Finset (Fin (n + 2))
  /-- Coordinate divisor multiplicities. -/
  m : α → Fin (n + 2) → ℕ
  /-- Every selected multiplicity is strictly positive. -/
  multiplicity_pos : ∀ i j, j ∈ s i → 0 < m i j
  /-- Actual holomorphic unit in each coordinate chart. -/
  a : α → Model (n + 2) → ℂ
  /-- Complex smoothness of each coordinate unit. -/
  unit_smooth : ∀ i, ContDiffOn ℂ ∞ (a i) (Ω i)
  /-- Nonvanishing of each unit on its coordinate domain. -/
  unit_ne_zero : ∀ i x, x ∈ (Ω i : Set (Model (n + 2))) → a i x ≠ 0
  /-- Literal native frame coefficient of the given section. -/
  coeff_eq : ∀ i x, x ∈ (Ω i : Set (Model (n + 2))) →
    (frame i).coeff 0 (q i x) (σ (q i x)) =
      SNCSectionCapacity.sectionFunction n (s i) (m i) (a i) x

/-- Original coordinate regular locus, before introducing any family of metrics. -/
def coordinateDomain {α : Type w} {σ : HolSection (E := Model (n + 2)) (V := V)}
    (d : SNCData σ α) (i : α) : TopologicalSpace.Opens (Model (n + 2)) :=
  regularSet n (d.Ω i) (d.s i)

/-- Actual localized profile on the actual regular manifold. -/
def localizedProfile (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ) (k : ℕ) :
    sectionDomain h σ → ℝ := fun x => χ x.val * globalProfile h σ k x.val

/-- This is the function whose gradient tends to zero. -/
def localizedError (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ) (k : ℕ) :
    sectionDomain h σ → ℝ := fun x => localizedProfile h σ χ k x - χ x.val

/-- Produced regular-chart geometry and both physical transport identities. -/
def PullbackLaws (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w} (d : SNCData σ α)
    (Q : ∀ i : α, coordinateDomain d i → sectionDomain h σ)
    (P : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ) →
      ∀ i : α, LocalMetric (n + 1) (coordinateDomain d i)) : Prop :=
  (∀ i (x : coordinateDomain d i), (Q i x).val = d.q i x.val) ∧
  (∀ i, Topology.IsOpenEmbedding (Q i) ∧
    ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞ (Q i) ∧
    (∀ x : coordinateDomain d i,
      Function.Bijective (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (Q i) x)) ∧
    Set.range (Q i) = {x : sectionDomain h σ | x.val ∈ d.q i '' (d.Ω i : Set (Model (n + 2)))}) ∧
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α),
    (∀ (x : coordinateDomain d i) (v w : Model (n + 2)),
      (P g i).inner x.val v w = g.inner (Q i x)
        (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (Q i) x v)
        (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (Q i) x w)) ∧
    Measure.map (Q i) (physicalMeasure (P g i)) =
      (volumeOn (sectionDomain h σ) g).restrict (Set.range (Q i)) ∧
    (∀ f : sectionDomain h σ → ℝ,
      ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ f →
      ∀ x : coordinateDomain d i,
        normGradSqFun (metricOnOpen (P g i)) (f ∘ Q i) x = normGradSqFun g f (Q i x)))

/-- Analytic conclusions use the native measure and gradient, never a supplied energy package. -/
def LocalizedBounds (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ))
    (C A : ℝ) : Prop :=
  ∀ k : ℕ,
    Integrable (fun x => localizedError h σ χ k x ^ 2) (volumeOn (sectionDomain h σ) g) ∧
    Integrable (normGradSqFun g (localizedError h σ χ k)) (volumeOn (sectionDomain h σ) g) ∧
    (∫ x, localizedError h σ χ k x ^ 2 ∂volumeOn (sectionDomain h σ) g) ≤
      C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
    (∫ x, normGradSqFun g (localizedError h σ χ k) x ∂volumeOn (sectionDomain h σ) g) ≤
      C * A ^ (n + 1) / ((k : ℝ) + 1)

/-- One fixed P is constructed before all localizations and all metric families.
Constants may depend on the fixed localization and geometric chart data, not on t,v,A,g. -/
def GlobalCapacityContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w}
    (d : SNCData σ α) : Prop :=
  ∃ (Q : ∀ i : α, coordinateDomain d i → sectionDomain h σ)
    (P : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ) →
      ∀ i : α, LocalMetric (n + 1) (coordinateDomain d i)),
    PullbackLaws h σ d Q P ∧
    (∀ χ : M → ℝ, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      (∀ x ∈ tsupport χ, ∃ i : α, x ∈ d.q i '' Metric.ball 0 (d.r i / 2)) →
      (∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (localizedProfile h σ χ k) ∧
        HasCompactSupport (localizedProfile h σ χ k) ∧
        tsupport (localizedProfile h σ χ k) ⊆
          {x : sectionDomain h σ | x.val ∈ tsupport χ} ∧
        (∀ x, 0 ≤ localizedProfile h σ χ k x ∧ localizedProfile h σ χ k x ≤ χ x.val)) ∧
      (∀ K : Set (sectionDomain h σ), IsCompact K →
        ∀ᶠ k in atTop, ∀ x ∈ K, localizedProfile h σ χ k x = χ x.val) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (τ : Type) (v : τ → α → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
        (∀ t i, ContDiffOn ℝ ∞ (v t i) (d.Ω i)) →
        (∀ t i, IsPSHOn (v t i) (d.Ω i)) →
        (∀ t i x, x ∈ Metric.closedBall 0 (d.R i) → |v t i x| ≤ A) →
      ∀ g : τ → SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ),
        (∀ t i, Hermitian (P (g t) i)) →
        (∀ t i x, x ∈ (coordinateDomain d i : Set (Model (n + 2))) →
          fundamentalForm (P (g t) i) x = ddC (v t i) x) →
        (∀ t, LocalizedBounds h σ χ (g t) C A) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t : τ,
          (∫ x, localizedError h σ χ k x ^ 2 ∂volumeOn (sectionDomain h σ) (g t)) < ε ∧
          (∫ x, normGradSqFun (g t) (localizedError h σ χ k) x
            ∂volumeOn (sectionDomain h σ) (g t)) < ε)) ∧
    (IsCompact (univ : Set M) →
      (∀ x : M, ∃ i : α, x ∈ d.q i '' Metric.ball 0 (d.r i / 2)) →
      let U := sectionDomain h σ
      let F := fun (k : ℕ) (x : U) => globalProfile h σ k x.val
      (∀ k, ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (F k) ∧
        HasCompactSupport (F k) ∧ (∀ x, 0 ≤ F k x ∧ F k x ≤ 1)) ∧
      (∀ K : Set U, IsCompact K → ∀ᶠ k in atTop, ∀ x ∈ K, F k x = 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (τ : Type) (v : τ → α → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
        (∀ t i, ContDiffOn ℝ ∞ (v t i) (d.Ω i)) →
        (∀ t i, IsPSHOn (v t i) (d.Ω i)) →
        (∀ t i x, x ∈ Metric.closedBall 0 (d.R i) → |v t i x| ≤ A) →
      ∀ g : τ → SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) U,
        (∀ t i, Hermitian (P (g t) i)) →
        (∀ t i x, x ∈ (coordinateDomain d i : Set (Model (n + 2))) →
          fundamentalForm (P (g t) i) x = ddC (v t i) x) →
        (∀ (t : τ) (k : ℕ),
          Integrable (fun x => (F k x - 1)^2) (volumeOn U (g t)) ∧
          Integrable (normGradSqFun (g t) (F k)) (volumeOn U (g t)) ∧
          (∫ x, (F k x - 1)^2 ∂volumeOn U (g t)) ≤ C * A^(n+2) / ((k : ℝ)+1) ∧
          (∫ x, normGradSqFun (g t) (F k) x ∂volumeOn U (g t)) ≤
            C * A^(n+1) / ((k : ℝ)+1)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t : τ,
          (∫ x, (F k x - 1)^2 ∂volumeOn U (g t)) < ε ∧
          (∫ x, normGradSqFun (g t) (F k) x ∂volumeOn U (g t)) < ε))

/-- Empty regular locus is handled without fictitious SNC charts for a zero section. -/
def ZeroSectionContract (h : LineMetric (E := Model (n + 2)) (V := V)) : Prop :=
  let σ : HolSection (E := Model (n + 2)) (V := V) := 0
  let U := sectionDomain h σ
  IsEmpty U ∧ ∀ (χ : M → ℝ) (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) U) (k : ℕ),
    localizedProfile h σ χ k = 0 ∧ localizedError h σ χ k = 0 ∧
    (volumeOn U g) = 0 ∧
    (∫ x, localizedError h σ χ k x ^ 2 ∂volumeOn U g) = 0 ∧
    (∫ x, normGradSqFun g (localizedError h σ χ k) x ∂volumeOn U g) = 0
end Native

/-- All original geometric classes are explicitly quantified once. In particular,
none of the seven #734 context antecedents may disappear through section elaboration. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
    (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
    (h : LineMetric (E := Model (n + 2)) (V := V)), IsHermitian h →
      ZeroSectionContract h ∧
      ∀ (σ : HolSection (E := Model (n + 2)) (V := V))
        (α : Type w) [Fintype α] (d : SNCData σ α), GlobalCapacityContract h σ d

/-- Entire geometric capacity family, with conclusions kept out of the supplied data. -/
def FullContract : Prop := LocalizedErrorContract ∧ NativeContract.{u, v, w}
end DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity

namespace DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity

/-- The actual single-section profile is smooth through its divisor. -/
theorem localProfile_contDiffOn {n : ℕ} (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (k : ℕ) :
    ContDiffOn ℝ ∞ (localProfile n s m a ψ k) Ω :=
  contDiffOn_divisorProfile Ω.isOpen (SNCSectionCapacity.sectionFunction_contDiffOn s m ha)
    hψ (by positivity)

/-- The localization gradient error contains both the profile and localization terms. -/
theorem fderiv_localized_profile_error {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ θ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hθ : ContDiffOn ℝ ∞ θ Ω) (k : ℕ) {x : Model (n + 2)} (hx : x ∈ Ω) :
    fderiv ℝ (fun y => θ y * (localProfile n s m a ψ k y - 1)) x =
      θ x • fderiv ℝ (localProfile n s m a ψ k) x +
        (localProfile n s m a ψ k x - 1) • fderiv ℝ θ x := by
  have ht := (hθ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp := ((localProfile_contDiffOn Ω s m ha hψ k).contDiffAt
    (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  simpa only [fderiv_sub_const] using fderiv_fun_mul ht (hp.sub_const (1 : ℝ))

/-- A positive mixed weight has the elementary quadratic two-term bound. -/
private theorem weightedPair_add_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤
      2 * (weightedPair T p p + weightedPair T q q) := by
  have hm := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right, weightedPair_symm hT.1 q p] at hm ⊢
  linarith

/-- The actual physical gradient obeys the localized product bound. -/
theorem physicalEnergy_localized_error_le {n : ℕ}
    (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ θ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hθ : ContDiffOn ℝ ∞ θ Ω) {g : LocalMetric (n + 1) (regularSet n Ω s)}
    (hg : Hermitian g) (k : ℕ) (x : regularSet n Ω s) :
    physicalEnergy g (fun y => θ y * (localProfile n s m a ψ k y - 1)) x ≤
      2 * (θ x ^ 2 * physicalEnergy g (localProfile n s m a ψ k) x +
        (localProfile n s m a ψ k x - 1)^2 * physicalEnergy g θ x) := by
  have hx : (x : Model (n + 2)) ∈ Ω := ((mem_regularSet_iff Ω s x).mp x.property).1
  have ht := (hθ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp := ((localProfile_contDiffOn Ω s m ha hψ k).contDiffAt
    (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ
      (fun y => θ y * (localProfile n s m a ψ k y - 1)) (x : Model (n + 2)) :=
    ht.mul (hp.sub_const (1 : ℝ))
  have hpos : 0 < ((n + 1).factorial : ℝ) * Kahler.density g x :=
    mul_pos (by positivity) (density_pos g x.property)
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hw := weightedPair_add_bound (positiveWeight hg x.property)
    (θ x • fderiv ℝ (localProfile n s m a ψ k) x)
    ((localProfile n s m a ψ k x - 1) • fderiv ℝ θ x)
  have heq := weightedEnergy_eq_physicalEnergy hg x he
  have hpq := weightedEnergy_eq_physicalEnergy hg x hp
  have htq := weightedEnergy_eq_physicalEnergy hg x ht
  dsimp only [weightedEnergy] at heq hpq htq
  rw [fderiv_localized_profile_error Ω s m ha hψ hθ k hx] at heq
  simp only [weightedPair_smul_left, weightedPair_smul_right] at hw
  rw [hpq, htq] at hw
  rw [← heq]
  nlinarith only [hw]
private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω) :
    tsupport (localCut n r hr) ⊆ Ω := by
  rw [(localCut n r hr).tsupport_eq]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

private theorem sectionError_tsupport {n : ℕ} (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ)
    (r : ℝ) (hr : 0 < r) (k : ℕ) :
    tsupport (SNCSectionCapacity.sectionError n s m a ψ r hr k) ⊆ tsupport (localCut n r hr) := by
  have he : SNCSectionCapacity.sectionError n s m a ψ r hr k = fun x => localCut n r hr x *
      (divisorProfile (SNCSectionCapacity.sectionFunction n s m a) ψ ((k : ℝ) + 1) x - 1) := by
    funext x
    dsimp [SNCSectionCapacity.sectionError, SNCSectionCapacity.sectionCut, divisorCut]
    ring
  rw [he]
  exact tsupport_mul_subset_left

private theorem sectionError_smooth_compact {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (k : ℕ) :
    ContDiff ℝ ∞ (SNCSectionCapacity.sectionError n s m a ψ r hr k) ∧
      HasCompactSupport (SNCSectionCapacity.sectionError n s m a ψ r hr k) :=
  ⟨(SNCSectionCapacity.sectionCut_contDiff s m ha hψ (localCut n r hr).contDiff
    (localCut_subset hr hR hb) k).sub (localCut n r hr).contDiff,
    (localCut n r hr).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (sectionError_tsupport s m a ψ r hr k)⟩


private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right


private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem local_fderiv_contDiff {n : ℕ} {Ω : Set (Model n)} (hΩ : IsOpen Ω)
    {u : Model n → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ u) Ω := by
  intro x hx
  exact ((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt

private theorem quadratic_ddC {d : ℕ} (x : Model d) :
    ddC (fun y : Model d => ‖y‖ ^ 2) x = (2 : ℝ) • omega d := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, omega, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ddC_apply, ddC_apply, fderiv_norm_sq]
  have hh (y : Model d) : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) y =
      2 • innerSL ℝ := (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh x, hh 0]
  simp only [smul_eq_mul]
  ring

private theorem quadratic_psh (d : ℕ) : IsPSHOn (fun y : Model d => ‖y‖ ^ 2) univ := by
  intro x _ w
  rw [ddC_norm_sq]
  positivity





/-- Fixed smooth localization data produce a mixed-weight error bound
uniformly in all potentials. -/
theorem localization_weighted_error (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hθ : ContDiffOn ℝ ∞ θ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Fin (n + 1) → Model (n + 2) → ℝ)
      (A : Fin (n + 1) → ℝ), PshFamily Ω R v A → ∀ k,
      Integrable (fun x => SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
        weightedEnergy (energyWeight v) θ x) ∧
      0 ≤ (∫ x, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
        weightedEnergy (energyWeight v) θ x) ∧
      (∫ x, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
        weightedEnergy (energyWeight v) θ x) ≤ C / ((k : ℝ) + 1) * ∏ i, A i := by
  obtain ⟨M, D, _, hD, hDb⟩ := HermitianGaugeCapacity.gauge_bounds n r R hr hR hR1 Ω hb
    (fun _ => θ) (fun _ => hθ)
  obtain ⟨B, hB, hBb⟩ := SNCSectionCapacity.mixed_section n r R hr hR hR1 Ω hb s m hm
    a ψ ha hne hψ
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro v A hv k
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons (fun x => ‖x‖ ^ 2) v
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hv.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hv.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hv.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hv.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hmass := (hBb.2.2.2.1 w A' ⟨hws, hwp, hA', hwB⟩).1 k
  let e := SNCSectionCapacity.sectionError n s m a ψ r hr k
  let F := fun x => e x ^ 2 * weightedEnergy (energyWeight v) θ x
  let G := fun x => e x ^ 2 * MixedLogMass.density w x
  have her := sectionError_smooth_compact hr hR hb s m ha hψ k
  have hsub := (sectionError_tsupport s m a ψ r hr k).trans
    (localCut_subset hr hR hb)
  have hd := local_fderiv_contDiff Ω.isOpen hθ
  have hi : Integrable F := by
    simpa only [F, e, pow_two, Pi.mul_apply, weightedEnergy] using compact_mul_integrable Ω.isOpen
      (her.1.continuous.mul her.1.continuous)
      (her.2.mul_right (f' := e)) (tsupport_mul_subset_left.trans hsub)
      (contDiffOn_weightedPair (energyWeight_contDiffOn Ω.isOpen hv.1) hd hd).continuousOn
  have hF0 (x) : 0 ≤ F x := by
    by_cases hx : x ∈ tsupport e
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg
        (energyWeight_positive Ω.isOpen hv.1 hv.2.1 (hsub hx)) _)
    · simp only [F, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact le_rfl
  have hdom (x) : F x ≤ D * G x := by
    by_cases hx : x ∈ tsupport e
    · have hxr : x ∈ Metric.closedBall 0 r := by
        have hh := sectionError_tsupport s m a ψ r hr k hx
        rw [(localCut n r hr).tsupport_eq] at hh
        exact hh
      have hT := energyWeight_positive Ω.isOpen hv.1 hv.2.1 (hsub hx)
      have hdθ := (hDb 0 x hxr).2.2.2.2 (energyWeight v x) hT
      have he0 := weightedPair_nonneg hT (fderiv ℝ θ x)
      have hden : MixedLogMass.density w x = 2 * weightedTrace (energyWeight v x)
          (omega (n + 2)) := by
        rw [show w = Fin.cons (fun x => ‖x‖ ^ 2) v from rfl,
          density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
      have htwo : weightedEnergy (energyWeight v) θ x ≤ D * MixedLogMass.density w x := by
        rw [hden]
        change weightedPair _ _ _ ≤ _
        nlinarith only [hdθ, he0]
      simpa only [F, G, mul_assoc, mul_left_comm D] using
        mul_le_mul_of_nonneg_left htwo (sq_nonneg (e x))
    · simp only [F, G, image_eq_zero_of_notMem_tsupport hx,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, le_refl]
  refine ⟨hi, integral_nonneg hF0, ?_⟩
  calc
    (∫ x, F x) ≤ ∫ x, D * G x := integral_mono hi (hmass.1.const_mul D) hdom
    _ = D * ∫ x, G x := integral_const_mul D G
    _ ≤ D * (B / ((k : ℝ) + 1) * ∏ i, A i) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      simpa only [G, e, A', Fin.prod_cons, one_mul] using hmass.2.2
    _ = _ := by ring

private theorem mixedWedge_const {d : ℕ} (α : RealForm d 2) (k : ℕ) :
    mixedWedge k (fun _ => α) = Kahler.wedgePower α k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mixedWedge, Kahler.wedgePower, ih]

/-- The varying physical gradient of the fixed localization is controlled by C0 mixed masses. -/
theorem localization_physical_extra (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (a : Model (n + 2) → ℂ) (ψ θ : Model (n + 2) → ℝ)
    (ha : ContDiffOn ℂ ∞ a Ω) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hθ : ContDiffOn ℝ ∞ θ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
      ContDiffOn ℝ ∞ v Ω → IsPSHOn v Ω →
      (∀ x ∈ Metric.closedBall 0 R, |v x| ≤ A) →
      ∀ g : LocalMetric (n + 1) (regularSet n Ω s), Hermitian g →
      (∀ x ∈ (regularSet n Ω s : Set (Model (n + 2))), fundamentalForm g x = ddC v x) →
      ∀ k,
      Integrable (fun x : regularSet n Ω s =>
        SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 * physicalEnergy g θ x)
        (physicalMeasure g) ∧
      (∫ x : regularSet n Ω s,
        SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 * physicalEnergy g θ x
        ∂physicalMeasure g) ≤ C * A ^ (n + 1) / ((k : ℝ) + 1) := by
  obtain ⟨C, hC, hCb⟩ := localization_weighted_error n r R hr hR hR1 Ω hb s m hm a ψ θ
    ha hne hψ hθ
  refine ⟨C, hC, ?_⟩
  intro v A hA hv hp hbA g hg hw k
  let u : Fin (n + 1) → Model (n + 2) → ℝ := fun _ => v
  have hu : PshFamily Ω R u (fun _ => A) :=
    ⟨fun _ => hv, fun _ => hp, fun _ => hA, fun _ => hbA⟩
  have hF := hCb u (fun _ => A) hu k
  let e := SNCSectionCapacity.sectionError n s m a ψ r hr k
  let F := fun x => e x ^ 2 * weightedEnergy (energyWeight u) θ x
  have hweight (x : regularSet n Ω s) : energyWeight u x = Kahler.weight g x := by
    change mixedWedge (n + 1) (fun _ => ddC v x) = _
    rw [mixedWedge_const, ← hw x x.property]
    rfl
  have hF0 (x) : 0 ≤ F x := by
    by_cases hx : x ∈ tsupport e
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg
        (energyWeight_positive Ω.isOpen hu.1 hu.2.1
          ((sectionError_tsupport s m a ψ r hr k).trans (localCut_subset hr hR hb) hx)) _)
    · simp only [F, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact le_rfl
  have heq (x : regularSet n Ω s) : F x = ((n + 1).factorial : ℝ) * Kahler.density g x *
      (e x ^ 2 * physicalEnergy g θ x) := by
    have hxΩ := ((mem_regularSet_iff Ω s x).mp x.property).1
    have hd := (hθ.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)
    have ht := weightedEnergy_eq_physicalEnergy hg x hd
    change weightedPair (Kahler.weight g x) _ _ = _ at ht
    dsimp only [F, weightedEnergy]
    rw [hweight x, ht]
    ring
  have ht := Semipositive.physical_integral_of_weighted hg F
    (fun x : regularSet n Ω s => e x ^ 2 * physicalEnergy g θ x)
    ((n + 1).factorial : ℝ) (by positivity) heq hF.1.integrableOn
  refine ⟨ht.1, ?_⟩
  rw [ht.2, one_div_mul_eq_div]
  calc
    _ ≤ ∫ x in (regularSet n Ω s : Set (Model (n + 2))), F x :=
      div_le_self (integral_nonneg hF0)
        (by exact_mod_cast Nat.factorial_pos (n + 1))
    _ ≤ ∫ x, F x := setIntegral_le_integral hF.1 (Eventually.of_forall hF0)
    _ ≤ C / ((k : ℝ) + 1) * A ^ (n + 1) := by
      simpa only [F, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hF.2.2
    _ = _ := by ring
private theorem physicalEnergy_eq_of_fderiv_eq {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u v : Model (n + 1) → ℝ} (x : U)
    (hu : DifferentiableAt ℝ u (x : Model (n + 1)))
    (hv : DifferentiableAt ℝ v (x : Model (n + 1)))
    (hd : fderiv ℝ u x = fderiv ℝ v x) : physicalEnergy g u x = physicalEnergy g v x := by
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (n.factorial : ℝ) ≠ 0)
    (density_pos g x.property).ne')
  rw [← weightedEnergy_eq_physicalEnergy hg x hu, ← weightedEnergy_eq_physicalEnergy hg x hv]
  simp only [weightedEnergy, hd]

private theorem continuous_physicalEnergy {n : ℕ}
    {U : TopologicalSpace.Opens (Model (n + 1))} {g : LocalMetric n U}
    (hg : Hermitian g) {u : Model (n + 1) → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    Continuous (fun x : U => physicalEnergy g u x) := by
  have hd := local_fderiv_contDiff U.isOpen hu
  have hE : ContinuousOn (weightedEnergy (Kahler.weight g) u) U :=
    (contDiffOn_weightedPair (contDiffOn_weight g) hd hd).continuousOn
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hquot : ContinuousOn
      (fun x => weightedEnergy (Kahler.weight g) u x / ((n.factorial : ℝ) * density g x)) U :=
    hE.div (continuousOn_const.mul (continuousOn_density hg))
      (fun x hx => mul_ne_zero hn (density_pos g hx).ne')
  have hcomp := (continuousOn_iff_continuous_domRestrict.mp hquot)
  apply hcomp.congr
  intro x
  change weightedEnergy (Kahler.weight g) u x / ((n.factorial : ℝ) * density g x) = _
  rw [weightedEnergy_eq_physicalEnergy hg x
    ((hu.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)),
    mul_div_cancel_left₀ _ (mul_ne_zero hn (density_pos g x.property).ne')]


private theorem localCut_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) {r : ℝ} (hr : 0 < r)
    (x : regularSet n Ω s) (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    (localCut n r hr : Model (n + 2) → ℝ) =ᶠ[𝓝 (x : Model (n + 2))] fun _ => 1 := by
  apply (localCut n r hr).eventuallyEq_one_of_mem_ball
  simpa only [Metric.mem_ball, dist_zero_right, localCut,
    UniformCrossingCapacity.innerRegion, Set.mem_ofPred_eq] using hx

private theorem sectionError_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ)
    (a : Model (n + 2) → ℂ) (ψ : Model (n + 2) → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ) (x : regularSet n Ω s)
    (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    SNCSectionCapacity.sectionError n s m a ψ r hr k x = localProfile n s m a ψ k x - 1 := by
  have hc := (localCut_inner s hr x hx).self_of_nhds
  simp only [SNCSectionCapacity.sectionError, SNCSectionCapacity.sectionCut, divisorCut,
    hc, one_mul, localProfile]

private theorem physicalEnergy_profile_inner {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    (s : Finset (Fin (n + 2))) (m : Fin (n + 2) → ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hb : Metric.closedBall (0 : Model (n + 2)) R ⊆ Ω)
    {a : Model (n + 2) → ℂ} {ψ : Model (n + 2) → ℝ}
    (ha : ContDiffOn ℂ ∞ a Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {g : LocalMetric (n + 1) (regularSet n Ω s)} (hg : Hermitian g)
    (k : ℕ) (x : regularSet n Ω s)
    (hx : x ∈ UniformCrossingCapacity.innerRegion n Ω s r) :
    physicalEnergy g (SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k) x =
      physicalEnergy g (localProfile n s m a ψ k) x := by
  have hc := SNCSectionCapacity.sectionCut_contDiff s m ha hψ
    (localCut n r hr).contDiff (localCut_subset hr hR hb) k
  have hxΩ := ((mem_regularSet_iff Ω s x).mp x.property).1
  have hp := ((localProfile_contDiffOn Ω s m ha hψ k).contDiffAt
    (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)
  apply physicalEnergy_eq_of_fderiv_eq hg x (hc.differentiable (by simp) x) hp
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [localCut_inner s hr x hx] with y hy
  simp only [SNCSectionCapacity.sectionCut, divisorCut, hy, one_mul, localProfile]

/-- Localized scalar and gradient errors have a common uniform C0-family rate. -/
theorem localized_error : LocalizedErrorContract := by
  intro n r R hr hR hR1 Ω hb s m hm a ψ θ ha hne hψ hθ hθb
  refine ⟨?_, ?_⟩
  · intro k x
    exact fderiv_localized_profile_error Ω s m ha hψ hθ k
      ((mem_regularSet_iff Ω s x).mp x.property).1
  obtain ⟨C₀, hC₀, hC₀b⟩ := SNCSectionCapacity.physical_recovery n r R hr hR hR1 Ω hb
    s m hm a ψ ha hne hψ
  obtain ⟨C₁, hC₁, hC₁b⟩ := localization_physical_extra n r R hr hR hR1 Ω hb
    s m hm a ψ θ ha hne hψ hθ
  let C := 2 * (C₀ + C₁)
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  have hC₁C : C₁ ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro τ v A hA hv hp hvb g hg hw t k
  let U := regularSet n Ω s
  let J := UniformCrossingCapacity.innerRegion n Ω s r
  let p := localProfile n s m a ψ k
  let e := fun y => θ y * (p y - 1)
  let μ := physicalMeasure (g t)
  have hrec := hC₀b (v t) A hA (hv t) (hp t) (hvb t) (g t) (hg t) (hw t) k
  have hext := hC₁b (v t) A hA (hv t) (hp t) (hvb t) (g t) (hg t) (hw t) k
  have hJ : MeasurableSet J :=
    (isOpen_lt continuous_subtype_val.norm continuous_const).measurableSet
  have hΩD : (U : Set (Model (n + 2))) ⊆ Ω :=
    fun x hx => ((mem_regularSet_iff Ω s x).mp hx).1
  have hθJ (x : U) (hx : x ∈ J) : 0 ≤ θ x ∧ θ x ≤ 1 := by
    have hxnorm : ‖(x : Model (n + 2))‖ < r / 2 := hx
    apply hθb
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have heq : (fun x : U => SNCSectionCapacity.sectionError n s m a ψ r hr k x) =ᵐ[μ.restrict J]
      (fun x : U => p x - 1) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    exact sectionError_inner s m a ψ hr k x hx
  have hpEq : (fun x : U => physicalEnergy (g t)
      (SNCSectionCapacity.sectionCut n s m a ψ (localCut n r hr) k) x) =ᵐ[μ.restrict J]
      (fun x : U => physicalEnergy (g t) p x) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    exact physicalEnergy_profile_inner s m hr hR hb ha hψ (hg t) k x hx
  have hi₀ : IntegrableOn (fun x : U => (p x - 1)^2) J μ :=
    hrec.1.integrableOn.congr (heq.fun_comp (fun z : ℝ => z^2))
  have hi₁ : IntegrableOn (fun x : U => (p x - 1)^2 * physicalEnergy (g t) θ x) J μ := by
    apply hext.1.integrableOn.congr
    filter_upwards [heq] with x hx
    rw [hx]
  have hip : IntegrableOn (fun x : U => physicalEnergy (g t) p x) J μ :=
    hrec.2.2.1.congr hpEq
  have hb₀ : (∫ x : U in J, (p x - 1)^2 ∂μ) ≤ C₀ * A^(n + 2) / ((k : ℝ) + 1) := by
    calc
      _ = ∫ x : U in J, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 ∂μ :=
        integral_congr_ae (heq.fun_comp (fun z : ℝ => z^2)).symm
      _ ≤ ∫ x : U, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 ∂μ :=
        setIntegral_le_integral hrec.1 (Eventually.of_forall (fun _ => sq_nonneg _))
      _ ≤ _ := hrec.2.2.2.1
  have hb₁ : (∫ x : U in J, (p x - 1)^2 * physicalEnergy (g t) θ x ∂μ) ≤
      C₁ * A^(n + 1) / ((k : ℝ) + 1) := by
    calc
      _ = ∫ x : U in J, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
          physicalEnergy (g t) θ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [heq] with x hx
        rw [hx]
      _ ≤ ∫ x : U, SNCSectionCapacity.sectionError n s m a ψ r hr k x ^ 2 *
          physicalEnergy (g t) θ x ∂μ := setIntegral_le_integral hext.1
            (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (physicalEnergy_nonneg _ _ x)))
      _ ≤ _ := hext.2
  have hbp : (∫ x : U in J, physicalEnergy (g t) p x ∂μ) ≤
      C₀ * A^(n + 1) / ((k : ℝ) + 1) := by
    rw [← integral_congr_ae hpEq]
    exact hrec.2.2.2.2.2
  have heD : ContDiffOn ℝ ∞ e U :=
    (hθ.mul ((localProfile_contDiffOn Ω s m ha hψ k).sub contDiffOn_const)).mono hΩD
  have hesq : AEStronglyMeasurable (fun x : U => e x ^ 2) (μ.restrict J) :=
    ((continuousOn_iff_continuous_domRestrict.mp heD.continuousOn).pow 2).aestronglyMeasurable
  have heE : AEStronglyMeasurable (fun x : U => physicalEnergy (g t) e x) (μ.restrict J) :=
    (continuous_physicalEnergy (hg t) heD).aestronglyMeasurable
  have hdom₀ : (fun x : U => e x ^ 2) ≤ᵐ[μ.restrict J] (fun x : U => (p x - 1)^2) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    have ht := hθJ x hx
    change (θ x * (p x - 1)) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hprod (x : U) : physicalEnergy (g t) e x ≤
      2 * (θ x ^ 2 * physicalEnergy (g t) p x +
        (p x - 1)^2 * physicalEnergy (g t) θ x) :=
    physicalEnergy_localized_error_le Ω s m ha hψ hθ (hg t) k x
  have hdomE : (fun x : U => physicalEnergy (g t) e x) ≤ᵐ[μ.restrict J]
      (fun x : U => 2 * (physicalEnergy (g t) p x +
        (p x - 1)^2 * physicalEnergy (g t) θ x)) := by
    filter_upwards [ae_restrict_mem hJ] with x hx
    have ht := hθJ x hx
    have hle : θ x ^ 2 * physicalEnergy (g t) p x ≤ physicalEnergy (g t) p x :=
      mul_le_of_le_one_left (physicalEnergy_nonneg _ _ x) (by nlinarith)
    exact (hprod x).trans (by linarith)
  have hie₀ : IntegrableOn (fun x : U => e x ^ 2) J μ := hi₀.mono' hesq (by
    filter_upwards [hdom₀] with x hx
    change e x ^ 2 ≤ (p x - 1)^2 at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e x))]
    exact hx)
  have hieE : IntegrableOn (fun x : U => physicalEnergy (g t) e x) J μ :=
    ((hip.add hi₁).const_mul 2).mono' heE (by
      filter_upwards [hdomE] with x hx
      change physicalEnergy (g t) e x ≤
        2 * (physicalEnergy (g t) p x + (p x - 1)^2 * physicalEnergy (g t) θ x) at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (physicalEnergy_nonneg (g t) e x)]
      exact hx)
  refine ⟨hi₁, hie₀, hieE, hprod, ?_, ?_, ?_⟩
  · exact hb₁.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁C (pow_nonneg hA _)) (by positivity))
  · exact (integral_mono_ae hie₀ hi₀ hdom₀).trans (hb₀.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C (pow_nonneg hA _))
        (by positivity)))
  · calc
      _ ≤ ∫ x : U in J, 2 * (physicalEnergy (g t) p x +
          (p x - 1)^2 * physicalEnergy (g t) θ x) ∂μ :=
        integral_mono_ae hieE ((hip.add hi₁).const_mul 2) hdomE
      _ = 2 * ((∫ x : U in J, physicalEnergy (g t) p x ∂μ) +
          ∫ x : U in J, (p x - 1)^2 * physicalEnergy (g t) θ x ∂μ) := by
        rw [integral_const_mul, integral_add hip hi₁]
      _ ≤ 2 * (C₀ * A^(n + 1) / ((k : ℝ) + 1) + C₁ * A^(n + 1) / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbp hb₁) (by norm_num)
      _ = _ := by dsimp [C]; ring

/-- A smooth metric on a model open set gives smooth ordinary bilinear coefficients. -/
private theorem contMDiff_open_metric_inner {d : ℕ} (U : TopologicalSpace.Opens (Model d))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model d) U) :
    ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d →L[ℝ] Model d →L[ℝ] ℝ) ∞
      (fun x : U => (show Model d →L[ℝ] Model d →L[ℝ] ℝ from g.inner x)) := by
  intro x
  have hd := g.contMDiff.contMDiffAt (x := x)
  rw [contMDiffAt_section] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  ext v w
  rw [BilinearForm.trivializationAt_apply]
  · simp only [symmL_opens_model]
    rfl
  · rw [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
    trivial

/-- The same native metric, represented by an ambient field only on its original open domain. -/
def localMetricOfOpen {n : ℕ} {U : TopologicalSpace.Opens (Model (n + 1))}
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) U) : LocalMetric n U := by
  let B : Model (n + 1) → Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ :=
    (Subtype.val : U → Model (n + 1)).extend (fun x => g.inner x) 0
  have he (x : U) : B x = g.inner x := Subtype.val_injective.extend_apply _ _ x
  have hB : ContDiffOn ℝ ∞ B U := by
    intro x hx
    let y : U := ⟨x, hx⟩
    have hc := contMDiff_open_metric_inner U g y
    have hh : (fun z : U => B z) = (fun z : U => g.inner z) := funext he
    rw [← hh] at hc
    exact (contMDiffAt_subtype_iff.mp hc).contDiffAt.contDiffWithinAt
  exact metricOfField B hB
    (fun x hx v w => by rw [he ⟨x,hx⟩]; exact g.symm ⟨x,hx⟩ v w)
    (fun x hx v hv => by rw [he ⟨x,hx⟩]; exact g.pos ⟨x,hx⟩ v hv)

/-- The ambient realization preserves the native bilinear form on the domain. -/
theorem localMetricOfOpen_inner {n : ℕ} {U : TopologicalSpace.Opens (Model (n + 1))}
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) U) (x : U) :
    (localMetricOfOpen g).inner x.val = g.inner x := by
  change (Subtype.val : U → Model (n + 1)).extend (fun y => g.inner y) 0 x = g.inner x
  exact Subtype.val_injective.extend_apply _ _ x

/-- Restriction recovers exactly the original metric, not just its norm. -/
theorem metricOnOpen_localMetricOfOpen {n : ℕ} {U : TopologicalSpace.Opens (Model (n + 1))}
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 1)) U) :
    metricOnOpen (localMetricOfOpen g) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact congrArg (fun B => B v w) (localMetricOfOpen_inner g x)

section NativeGeometry
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]


/-- The original holomorphic partial chart, on its original sets, is a real smooth chart. -/
def SNCData.realChart {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w}
    (d : SNCData σ α) (i : α) :
    PartialDiffeomorph 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (Model (n + 2)) M ∞ where
  toPartialEquiv := (d.q i).toPartialEquiv
  open_source := (d.q i).open_source
  open_target := (d.q i).open_target
  contMDiffOn_toFun := contMDiffOn_restrict_scalars (d.q i).contMDiffOn_toFun
  contMDiffOn_invFun := contMDiffOn_restrict_scalars (d.q i).contMDiffOn_invFun

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, Module ℝ (V x)] [∀ x : M, IsScalarTower ℝ ℂ (V x)]
  [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- The native coefficient and frame identify precisely the common coordinate complement. -/
theorem SNCData.chart_regular_iff {σ : HolSection (E := Model (n + 2)) (V := V)}
    {α : Type w} (d : SNCData σ α) (i : α) {x : Model (n + 2)} (hx : x ∈ d.Ω i) :
    σ (d.q i x) ≠ 0 ↔ x ∈ coordinateDomain d i := by
  have hxW := d.mapsTo_frame i hx
  have he := frame_ne_zero (d.frame i) hxW
  have hc := frame_coeff_smul (d.frame i) σ hxW
  rw [d.coeff_eq i x hx] at hc
  rw [hc, smul_ne_zero_iff]
  have hf := SNCSectionCapacity.sectionFunction_ne_zero_iff (d.Ω i) (d.s i) (d.m i)
    (d.multiplicity_pos i) hx (d.unit_ne_zero i x hx)
  exact ⟨fun h => hf.mp h.1, fun h => ⟨hf.mpr h, he⟩⟩

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, Module ℝ (V x)] [∀ x : M, IsScalarTower ℝ ℂ (V x)]
  [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
private theorem chart_domain_source {σ : HolSection (E := Model (n + 2)) (V := V)}
    {α : Type w} (d : SNCData σ α) (i : α) :
    (coordinateDomain d i : Set (Model (n + 2))) ⊆ (d.realChart i).source :=
  fun _ hx => d.source_subset i ((mem_regularSet_iff (d.Ω i) (d.s i) _).mp hx).1

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem chart_domain_image (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α) :
    (d.realChart i) '' (coordinateDomain d i : Set (Model (n + 2))) ⊆ sectionDomain h σ := by
  rintro _ ⟨x, hx, rfl⟩
  exact (d.chart_regular_iff i ((mem_regularSet_iff (d.Ω i) (d.s i) x).mp hx).1).mpr hx

/-- The actual regular chart, with values in the actual nonzero-section locus. -/
def regularMap (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α) :
    coordinateDomain d i → sectionDomain h σ :=
  DifferentialGeometry.PartialDiffeomorph.opensMap (d.realChart i) (chart_domain_image h d i)

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The regular chart is open, real smooth and has an invertible actual differential. -/
theorem regularMap_geometry (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α) :
    Topology.IsOpenEmbedding (regularMap h d i) ∧
    ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞ (regularMap h d i) ∧
    (∀ x : coordinateDomain d i,
      Function.Bijective (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x)) ∧
    Set.range (regularMap h d i) =
      {x : sectionDomain h σ | x.val ∈ d.q i '' (d.Ω i : Set (Model (n + 2)))} := by
  refine ⟨DifferentialGeometry.PartialDiffeomorph.opensMap_isOpenEmb (d.realChart i)
    (chart_domain_source d i) (chart_domain_image h d i),
    DifferentialGeometry.PartialDiffeomorph.opensMap_contMDiff (d.realChart i)
      (chart_domain_source d i) (chart_domain_image h d i), ?_, ?_⟩
  · intro x
    have he : mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x =
        mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (d.realChart i) x.val := by
      ext v
      exact DifferentialGeometry.PartialDiffeomorph.opensMap_mfderiv (d.realChart i)
        (chart_domain_source d i) (chart_domain_image h d i) x v
    rw [he]
    have hh : IsLocalDiffeomorphAt 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞
        (d.realChart i) x.val :=
      ⟨d.realChart i, chart_domain_source d i x.property, Set.eqOn_refl _ _⟩
    exact (hh.mfderivToContinuousLinearEquiv (by simp)).bijective
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, ((mem_regularSet_iff (d.Ω i) (d.s i) x).mp x.property).1, rfl⟩
    · rintro ⟨x, hx, heq⟩
      have hreg : x ∈ coordinateDomain d i := (d.chart_regular_iff i hx).mp (by
        rw [heq]
        exact y.property)
      refine ⟨⟨x, hreg⟩, ?_⟩
      exact Subtype.ext heq

/-- The canonical pullback metric in the original ambient coordinate representation. -/
def regularMetric (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α) :
    LocalMetric (n + 1) (coordinateDomain d i) :=
  localMetricOfOpen (g.pullback (regularMap h d i) (regularMap_geometry h d i).2.1
    (fun x => ((regularMap_geometry h d i).2.2.1 x).1))

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The produced metric has the literal pullback bilinear form. -/
theorem regularMetric_inner (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α)
    (x : coordinateDomain d i) (v w : Model (n + 2)) :
    (regularMetric h d g i).inner x.val v w = g.inner (regularMap h d i x)
      (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x v)
      (mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x w) := by
  change (localMetricOfOpen _).inner x.val v w = _
  rw [localMetricOfOpen_inner]
  rfl

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Actual native gradient transport through the produced regular coordinate map. -/
theorem regularMetric_gradient (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α)
    (f : sectionDomain h σ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ f) (x : coordinateDomain d i) :
    normGradSqFun (metricOnOpen (regularMetric h d g i)) (f ∘ regularMap h d i) x =
      normGradSqFun g f (regularMap h d i x) :=
  normGradSqFun_eq_of_pullback_inner (metricOnOpen (regularMetric h d g i)) g (regularMap h d i) x
    ((regularMap_geometry h d i).2.1.mdifferentiable (by simp) x)
    (regularMetric_inner h d g i x) ((regularMap_geometry h d i).2.2.1 x).2 f
    (hf.mdifferentiable (by simp) _)

/-- The actual open image of the regular chart, inside the regular manifold. -/
def regularRange (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α) :
    TopologicalSpace.Opens (sectionDomain h σ) :=
  ⟨Set.range (regularMap h d i), (regularMap_geometry h d i).1.isOpen_range⟩

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem regular_inverse_mem (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α)
    (y : regularRange h d i) : (d.realChart i).symm y.val.val ∈ coordinateDomain d i := by
  obtain ⟨x, hx⟩ := y.property
  have heq : d.realChart i x.val = y.val.val := congrArg Subtype.val hx
  rw [← heq]
  change (d.realChart i).invFun ((d.realChart i) x.val) ∈ coordinateDomain d i
  rw [(d.realChart i).left_inv' (chart_domain_source d i x.property)]
  exact x.property

/-- The regular map is a genuine native diffeomorphism onto its open image. -/
def regularDiffeomorph (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) (i : α) :
    Diffeomorph 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2))
      (coordinateDomain d i) (regularRange h d i) ∞ where
  toFun x := ⟨regularMap h d i x, ⟨x, rfl⟩⟩
  invFun y := ⟨(d.realChart i).symm y.val.val, regular_inverse_mem h d i y⟩
  left_inv x := Subtype.ext ((d.realChart i).left_inv' (chart_domain_source d i x.property))
  right_inv y := by
    obtain ⟨x, hx⟩ := y.property
    apply Subtype.ext
    apply Subtype.ext
    have heq : d.realChart i x.val = y.val.val := congrArg Subtype.val hx
    exact (d.realChart i).right_inv'
      (heq ▸ (d.realChart i).map_source' (chart_domain_source d i x.property))
  contMDiff_toFun := by
    intro x
    exact codRestr_contMDiffAt (V := regularRange h d i) (f := regularMap h d i)
      (fun y => ⟨y, rfl⟩) ((regularMap_geometry h d i).2.1 x)
  contMDiff_invFun := by
    intro y
    apply codRestr_contMDiffAt (regular_inverse_mem h d i)
    have hc : ContMDiffAt 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) ∞
        (fun z : regularRange h d i => (d.realChart i).symm z.val.val) y := by
      obtain ⟨x, hx⟩ := y.property
      have heq : d.realChart i x.val = y.val.val := congrArg Subtype.val hx
      have hbase := (d.realChart i).contMDiffOn_invFun.contMDiffAt
        ((d.realChart i).open_target.mem_nhds
          (heq ▸ (d.realChart i).map_source' (chart_domain_source d i x.property)))
      exact hbase.comp y (((contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 2)))
        (U := sectionDomain h σ)).comp (contMDiff_subtype_val
          (I := 𝓘(ℝ, Model (n + 2))) (U := regularRange h d i))).contMDiffAt)
    exact hc


omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Compact localization of the native profile has compact support in the regular manifold. -/
theorem localizedProfile_geometry (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (k : ℕ) :
    ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (localizedProfile h σ χ k) ∧
    HasCompactSupport (localizedProfile h σ χ k) ∧
    tsupport (localizedProfile h σ χ k) ⊆
      {x : sectionDomain h σ | x.val ∈ tsupport χ} ∧
    (∀ x, 0 ≤ localizedProfile h σ χ k x ∧ localizedProfile h σ χ k x ≤ χ x.val) := by
  have hmul := globalProfile_mul h σ χ hχ hc k
  let F : M → ℝ := fun x => χ x * globalProfile h σ k x
  have hsub : tsupport (localizedProfile h σ χ k) ⊆
      (Subtype.val : sectionDomain h σ → M) ⁻¹' tsupport F :=
    tsupport_comp_subset_preimage F continuous_subtype_val
  have hK : IsCompact ((Subtype.val : sectionDomain h σ → M) ⁻¹' tsupport F) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hmul.2.1 (by
      intro x hx
      exact ⟨⟨x, (hmul.2.2 hx).2⟩, rfl⟩)
  refine ⟨hmul.1.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 2)))),
    hK.of_isClosed_subset (isClosed_tsupport _) hsub, ?_, ?_⟩
  · intro x hx
    exact (hmul.2.2 (hsub hx)).1
  · intro x
    have hp := globalProfile_mem_Icc h σ k x.val
    exact ⟨mul_nonneg (hb x.val).1 hp.1,
      mul_le_of_le_one_right (hb x.val).1 hp.2⟩

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The same localized profiles equal the localization eventually on every regular compact set. -/
theorem localizedProfile_eventually_eq (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ)
    (K : Set (sectionDomain h σ)) (hK : IsCompact K) :
    ∀ᶠ k in atTop, ∀ x ∈ K, localizedProfile h σ χ k x = χ x.val := by
  have ht := globalProfile_eventually_eq_on_compact h σ (hK.image continuous_subtype_val)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  filter_upwards [ht] with k hk x hx
  dsimp only [localizedProfile]
  rw [hk x.val ⟨x, hx, rfl⟩, mul_one]

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The zero native section has an empty regular domain and zero actual physical integrals. -/
theorem zero_section (h : LineMetric (E := Model (n + 2)) (V := V)) : ZeroSectionContract h := by
  let σ : HolSection (E := Model (n + 2)) (V := V) := 0
  let U := sectionDomain h σ
  have hU : IsEmpty U := ⟨fun x => x.property rfl⟩
  let := hU
  refine ⟨hU, ?_⟩
  intro χ g k
  have he : localizedProfile h σ χ k = 0 := funext (fun x => isEmptyElim x)
  have he' : localizedError h σ χ k = 0 := funext (fun x => isEmptyElim x)
  have hμ : volumeOn U g = 0 := Subsingleton.elim _ _
  exact ⟨he, he', hμ, by rw [hμ]; simp, by rw [hμ]; simp⟩


private theorem cast_map_restrict_iff {X Y : Type*}
    {mX bX : MeasurableSpace X} {mY bY : MeasurableSpace Y}
    (hx : mX = bX) (hy : mY = bY) (μ : @Measure X bX) (ν : @Measure Y bY)
    (f : X → Y) (S : Set Y) :
    (@Measure.map X Y mX mY f (Eq.mp (congrArg (fun m => @Measure X m) hx.symm) μ) =
      (Eq.mp (congrArg (fun m => @Measure Y m) hy.symm) ν).restrict S) ↔
      @Measure.map X Y bX bY f μ = ν.restrict S := by
  subst bX
  subst bY
  rfl

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The actual chart pullback metric is the native diffeomorphism pullback on its open image. -/
theorem regularMetric_eq_diffeomorph_pullback
    (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α) :
    metricOnOpen (regularMetric h d g i) =
      Diffeomorph.pullbackMetricCross (g.restrictOpen (regularRange h d i))
        (regularDiffeomorph h d i) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner]
  change (regularMetric h d g i).inner x.val v w = _
  rw [regularMetric_inner h d g i x v w]
  have he := DifferentialGeometry.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, Model (n + 2))) (J := 𝓘(ℝ, Model (n + 2))) (regularDiffeomorph h d i) x
  change mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularMap h d i) x =
    mfderiv 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2)) (regularDiffeomorph h d i) x at he
  rw [he]
  rfl

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Native physical volume is transported to the original regular-manifold volume on the chart
image. -/
theorem regularMetric_volume (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α) :
    Measure.map (regularMap h d i) (physicalMeasure (regularMetric h d g i)) =
      (volumeOn (sectionDomain h σ) g).restrict (Set.range (regularMap h d i)) := by
  let U := sectionDomain h σ
  let D := coordinateDomain d i
  let W := regularRange h d i
  let F := regularDiffeomorph h d i
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  let : SigmaCompactSpace D := inferInstance
  let : SigmaCompactSpace W := inferInstance
  have hD : (inferInstance : MeasurableSpace D) = borel D := BorelSpace.measurable_eq
  have hU : (inferInstance : MeasurableSpace U) = borel U := BorelSpace.measurable_eq
  unfold physicalMeasure volumeOn
  rw [cast_map_restrict_iff hD hU]
  let : MeasurableSpace D := borel D
  let : MeasurableSpace U := borel U
  let : MeasurableSpace W := borel W
  let : BorelSpace D := ⟨rfl⟩
  let : BorelSpace U := ⟨rfl⟩
  let : BorelSpace W := ⟨rfl⟩
  rw [regularMetric_eq_diffeomorph_pullback,
    riemannianVolumeMeasure_pullback_cross]
  rw [Measure.map_map ((regularMap_geometry h d i).2.1.continuous.measurable)
    F.symm.continuous.measurable]
  have he : regularMap h d i ∘ F.symm = (Subtype.val : W → U) := by
    funext y
    exact congrArg Subtype.val (F.apply_symm_apply y)
  rw [he]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen g W

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- All geometric, volume and gradient laws hold for the actual constructed maps. -/
theorem regular_pullback_laws (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α) :
    PullbackLaws h σ d (regularMap h d) (regularMetric h d) := by
  refine ⟨fun _ _ => rfl, regularMap_geometry h d, ?_⟩
  intro g i
  exact ⟨regularMetric_inner h d g i, regularMetric_volume h d g i,
    fun f hf x => regularMetric_gradient h d g i f hf x⟩


private theorem finite_cover_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i))
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ x, f x ≠ 0 → ∃ i, x ∈ S i) (hi : ∀ i, IntegrableOn f (S i) μ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∑ i, ∫ x in S i, f x ∂μ := by
  classical
  let F : X → ℝ := fun x => ∑ i, (S i).indicator f x
  have hF : Integrable F μ := integrable_finsetSum _ (fun i _ =>
    (hi i).integrable_indicator (hS i))
  have hnon (i : ι) (x : X) : 0 ≤ (S i).indicator f x :=
    Set.indicator_nonneg (fun y _ => hn y) x
  have hle (x : X) : f x ≤ F x := by
    by_cases hx : f x = 0
    · rw [hx]
      exact Finset.sum_nonneg (fun i _ => hnon i x)
    · obtain ⟨i, hi⟩ := hc x hx
      calc
        f x = (S i).indicator f x := (Set.indicator_of_mem hi f).symm
        _ ≤ F x := Finset.single_le_sum (fun j _ => hnon j x) (Finset.mem_univ i)
  have hfi : Integrable f μ := hF.mono' hf (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hle x))
  refine ⟨hfi, (integral_mono hfi hF hle).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).integrable_indicator (hS i))]
  exact Finset.sum_congr rfl (fun i _ => integral_indicator (hS i))

/-- The actual fixed Hermitian gauge in an original SNC chart. -/
def chartGauge (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w}
    (d : SNCData σ α) (i : α) : Model (n + 2) → ℝ :=
  fun x => frameWeight h (d.e i) (d.q i x)

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The fixed chart gauge is real smooth on its original coordinate domain. -/
theorem chartGauge_smooth (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w}
    (d : SNCData σ α) (i : α) : ContDiffOn ℝ ∞ (chartGauge h d i) (d.Ω i) :=
  ((contMDiffOn_frameWeight h (d.frame i)).comp
    (contMDiffOn_restrict_scalars ((d.q i).contMDiffOn_toFun.mono (d.source_subset i)))
      (d.mapsTo_frame i)).contDiffOn

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsTopologicalAddGroup (V x)] [∀ x : M, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- The actual global profile is the single local defining-section profile on every SNC chart. -/
theorem profile_chart (h : LineMetric (E := Model (n + 2)) (V := V)) (hh : IsHermitian h)
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w}
    (d : SNCData σ α) (i : α) (k : ℕ) {x : Model (n + 2)} (hx : x ∈ d.Ω i) :
    globalProfile h σ k (d.q i x) = localProfile n (d.s i) (d.m i) (d.a i)
      (chartGauge h d i) k x := by
  have hn : normSquare h σ (d.q i x) =
      weightedNorm (SNCSectionCapacity.sectionFunction n (d.s i) (d.m i) (d.a i))
        (chartGauge h d i) x := by
    rw [normSquare_frame h hh (d.frame i) σ (d.mapsTo_frame i hx), d.coeff_eq i x hx]
    rfl
  simp only [globalProfile, localProfile, divisorProfile, logLimit, hn, weightedNorm_eq_zero]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x : M, IsTopologicalAddGroup (V x)] [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Exact pullback of the localized error, including the fixed localization factor. -/
theorem localizedError_chart (h : LineMetric (E := Model (n + 2)) (V := V))
    (hh : IsHermitian h) {σ : HolSection (E := Model (n + 2)) (V := V)}
    {α : Type w} (d : SNCData σ α) (χ : M → ℝ) (i : α) (k : ℕ) :
    localizedError h σ χ k ∘ regularMap h d i =
      (fun x : coordinateDomain d i => χ (d.q i x.val) *
        (localProfile n (d.s i) (d.m i) (d.a i) (chartGauge h d i) k x.val - 1)) := by
  funext x
  change χ (d.q i x.val) * globalProfile h σ k (d.q i x.val) - χ (d.q i x.val) = _
  rw [profile_chart h hh d i k ((mem_regularSet_iff (d.Ω i) (d.s i) x).mp x.property).1]
  ring

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Transport of integrability on an actual chart image, in the original physical measures. -/
theorem regular_integrableOn_image (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α)
    (f : sectionDomain h σ → ℝ) (J : Set (coordinateDomain d i)) :
    IntegrableOn f (regularMap h d i '' J) (volumeOn (sectionDomain h σ) g) ↔
      IntegrableOn (f ∘ regularMap h d i) J (physicalMeasure (regularMetric h d g i)) := by
  have hm := (regularMap_geometry h d i).1.measurableEmbedding
  have hs : regularMap h d i '' J ⊆ Set.range (regularMap h d i) := image_subset_range _ _
  have he := hm.integrableOn_map_iff (μ := physicalMeasure (regularMetric h d g i))
    (f := f) (s := regularMap h d i '' J)
  rw [regularMetric_volume, (regularMap_geometry h d i).1.injective.preimage_image] at he
  simpa only [IntegrableOn, Measure.restrict_restrict_of_subset hs] using he

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- Literal change of variables for each chart-image integral. -/
theorem regular_integral_image (h : LineMetric (E := Model (n + 2)) (V := V))
    {σ : HolSection (E := Model (n + 2)) (V := V)} {α : Type w} (d : SNCData σ α)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (i : α)
    (f : sectionDomain h σ → ℝ) (J : Set (coordinateDomain d i)) :
    (∫ y in regularMap h d i '' J, f y ∂volumeOn (sectionDomain h σ) g) =
      ∫ x in J, f (regularMap h d i x) ∂physicalMeasure (regularMetric h d g i) := by
  have hm := (regularMap_geometry h d i).1.measurableEmbedding
  have hs : regularMap h d i '' J ⊆ Set.range (regularMap h d i) := image_subset_range _ _
  have he := hm.setIntegral_map (μ := physicalMeasure (regularMetric h d g i)) f
    (regularMap h d i '' J)
  rw [regularMetric_volume, Measure.restrict_restrict_of_subset hs,
    (regularMap_geometry h d i).1.injective.preimage_image] at he
  exact he


omit [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The localizations are smooth on the actual regular manifold, before choosing any metric. -/
theorem localizedError_smooth (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ) (k : ℕ) :
    ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ (localizedError h σ χ k) :=
  ((hχ.mul (contMDiff_globalProfile h σ k)).sub hχ).comp
    (contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 2))))

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem localizedError_zero_off_support
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) (χ : M → ℝ) (k : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ))
    (x : sectionDomain h σ) (hx : x.val ∉ tsupport χ) :
    localizedError h σ χ k x = 0 ∧ normGradSqFun g (localizedError h σ χ k) x = 0 := by
  have he : localizedError h σ χ k =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have ht := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
      (continuous_subtype_val.continuousAt (x := x))
    filter_upwards [ht] with y hy
    change χ y.val = 0 at hy
    simp only [localizedError, localizedProfile, hy, zero_mul, sub_self]
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g he]
  simp

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsTopologicalAddGroup (V x)] [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- A fixed finite SNC cover gives uniform physical error bounds from the original local C0 data. -/
theorem global_localized_bounds
    (h : LineMetric (E := Model (n + 2)) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w} [Finite α]
    (d : SNCData σ α) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ χ)
    (hbχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcover : ∀ x ∈ tsupport χ, ∃ i : α, x ∈ d.q i '' Metric.ball 0 (d.r i / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Type) (v : τ → α → Model (n + 2) → ℝ) (A : ℝ), 0 ≤ A →
      (∀ t i, ContDiffOn ℝ ∞ (v t i) (d.Ω i)) →
      (∀ t i, IsPSHOn (v t i) (d.Ω i)) →
      (∀ t i x, x ∈ Metric.closedBall 0 (d.R i) → |v t i x| ≤ A) →
    ∀ g : τ → SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ),
      (∀ t i, Hermitian (regularMetric h d (g t) i)) →
      (∀ t i x, x ∈ (coordinateDomain d i : Set (Model (n + 2))) →
        fundamentalForm (regularMetric h d (g t) i) x = ddC (v t i) x) →
      ∀ t, LocalizedBounds h σ χ (g t) C A := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let θ : α → Model (n + 2) → ℝ := fun i x => χ (d.q i x)
  have hθ (i : α) : ContDiffOn ℝ ∞ (θ i) (d.Ω i) :=
    (hχ.comp_contMDiffOn ((d.realChart i).contMDiffOn_toFun.mono (d.source_subset i))).contDiffOn
  have hloc (i : α) := (localized_error n (d.r i) (d.R i) (d.r_pos i) (d.r_lt_R i)
    (d.R_le i) (d.Ω i) (d.closedBall_subset i) (d.s i) (d.m i) (d.multiplicity_pos i)
    (d.a i) (chartGauge h d i) (θ i) (d.unit_smooth i) (d.unit_ne_zero i)
    (chartGauge_smooth h d i) (hθ i) (fun x _ => hbχ (d.q i x))).2
  choose C hC hlocal using hloc
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => (hC i).le)), ?_⟩
  intro τ v A hA hv hp hb g hg he t k
  let μ := volumeOn (sectionDomain h σ) (g t)
  let J : ∀ i : α, Set (coordinateDomain d i) :=
    fun i => UniformCrossingCapacity.innerRegion n (d.Ω i) (d.s i) (d.r i)
  let S : α → Set (sectionDomain h σ) := fun i => regularMap h d i '' J i
  let e : ℕ → sectionDomain h σ → ℝ := localizedError h σ χ
  let ε : ∀ i : α, ℕ → Model (n + 2) → ℝ := fun i k x =>
    θ i x * (localProfile n (d.s i) (d.m i) (d.a i) (chartGauge h d i) k x - 1)
  have hS (i : α) : MeasurableSet (S i) :=
    ((regularMap_geometry h d i).1.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)).measurableSet
  have heq (i : α) : e k ∘ regularMap h d i = fun x : coordinateDomain d i => ε i k x :=
    localizedError_chart h hh d χ i k
  have henergy (i : α) (x : coordinateDomain d i) :
      normGradSqFun (g t) (e k) (regularMap h d i x) =
        physicalEnergy (regularMetric h d (g t) i) (ε i k) x := by
    rw [← regularMetric_gradient h d (g t) i (e k) (localizedError_smooth h σ χ hχ k) x, heq]
    rfl
  have hlocal' (i : α) := hlocal i τ (fun t => v t i) A hA (fun t => hv t i)
    (fun t => hp t i) (fun t => hb t i) (fun t => regularMetric h d (g t) i)
    (fun t => hg t i) (fun t => he t i) t k
  have hmass (i : α) : IntegrableOn (fun x => e k x ^ 2) (S i) μ ∧
      (∫ x in S i, e k x ^ 2 ∂μ) ≤ C i * A^(n+2) / ((k : ℝ)+1) := by
    rcases hlocal' i with ⟨_, hi, _, _, _, hb, _⟩
    have hfun : (fun x => e k x ^ 2) ∘ regularMap h d i =
        fun x : coordinateDomain d i => ε i k x ^ 2 := by
      funext x
      exact congrArg (fun z : ℝ => z^2) (congrFun (heq i) x)
    refine ⟨(regular_integrableOn_image h d (g t) i _ (J i)).mpr ?_, ?_⟩
    · rw [hfun]
      exact hi
    · rw [regular_integral_image h d (g t) i _ (J i)]
      exact (integral_congr_ae (Filter.Eventually.of_forall
        (fun x => congrFun hfun x))).trans_le hb
  have hener (i : α) : IntegrableOn (normGradSqFun (g t) (e k)) (S i) μ ∧
      (∫ x in S i, normGradSqFun (g t) (e k) x ∂μ) ≤ C i * A^(n+1) / ((k : ℝ)+1) := by
    rcases hlocal' i with ⟨_, _, hi, _, _, _, hb⟩
    have hfun : normGradSqFun (g t) (e k) ∘ regularMap h d i =
        physicalEnergy (regularMetric h d (g t) i) (ε i k) := funext (henergy i)
    refine ⟨(regular_integrableOn_image h d (g t) i _ (J i)).mpr ?_, ?_⟩
    · rw [hfun]
      exact hi
    · rw [regular_integral_image h d (g t) i _ (J i)]
      exact (integral_congr_ae (Filter.Eventually.of_forall (henergy i))).trans_le hb
  have hcovered (x : sectionDomain h σ) (hx : x.val ∈ tsupport χ) : ∃ i, x ∈ S i := by
    obtain ⟨i, y, hy, heq⟩ := hcover x.val hx
    have hyR : y ∈ Metric.closedBall (0 : Model (n+2)) (d.R i) :=
      (Metric.ball_subset_closedBall).trans
        (Metric.closedBall_subset_closedBall (by linarith [d.r_pos i, d.r_lt_R i])) hy
    have hyΩ := d.closedBall_subset i hyR
    have hyD : y ∈ coordinateDomain d i := (d.chart_regular_iff i hyΩ).mp (heq ▸ x.property)
    refine ⟨i, ⟨y, hyD⟩, ?_, Subtype.ext heq⟩
    change ‖y‖ < d.r i / 2
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hm := finite_cover_integral μ S hS (fun x => e k x ^ 2)
    ((localizedError_smooth h σ χ hχ k).continuous.pow 2).aestronglyMeasurable
    (fun x => sq_nonneg _) (fun x hx => hcovered x (by
      by_contra hnot
      have hz := (localizedError_zero_off_support h σ χ k (g t) x hnot).1
      exact hx (by change localizedError h σ χ k x ^ 2 = 0; rw [hz]; simp))) (fun i => (hmass i).1)
  have he' := finite_cover_integral μ S hS (normGradSqFun (g t) (e k))
    (normGradSqFun_continuous (g t) (localizedError_smooth h σ χ hχ k)).aestronglyMeasurable
    (normGradSqFun_nonneg _ _) (fun x hx => hcovered x (by
      by_contra hnot
      exact hx (localizedError_zero_off_support h σ χ k (g t) x hnot).2))
    (fun i => (hener i).1)
  have hsum (p : ℕ) : (∑ i, C i * A^p / ((k : ℝ)+1)) ≤
      (1 + ∑ i, C i) * A^p / ((k : ℝ)+1) := by
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA _))
      (by positivity)
  exact ⟨hm.1, he'.1,
    (hm.2.trans (Finset.sum_le_sum (fun i _ => (hmass i).2))).trans (hsum (n+2)),
    (he'.2.trans (Finset.sum_le_sum (fun i _ => (hener i).2))).trans (hsum (n+1))⟩


private theorem rates_eventually_small (C A ε : ℝ) (hε : 0 < ε) (p q : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * A^p / ((k : ℝ)+1) < ε ∧
      C * A^q / ((k : ℝ)+1) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (C*A^p) (C*A^q) / ε)
  refine ⟨K, ?_⟩
  intro k hk
  have hh : max (C*A^p) (C*A^q) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have hcast : (K : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
    have := le_max_left (C*A^p) (C*A^q)
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
    have := le_max_right (C*A^p) (C*A^q)
    nlinarith

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsScalarTower ℝ ℂ (V x)] [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] in
private theorem profile_const_error_energy
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) (sectionDomain h σ)) (k : ℕ) :
    normGradSqFun g (localizedError h σ (fun _ => 1) k) =
      normGradSqFun g (fun x : sectionDomain h σ => globalProfile h σ k x.val) := by
  let f : sectionDomain h σ → ℝ := fun x => globalProfile h σ k x.val
  have hf : ContMDiff 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiff_globalProfile h σ k).comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Model (n + 2))))
  have he : localizedError h σ (fun _ => 1) k = f - fun _ => 1 := by
    funext x
    simp only [localizedError, localizedProfile, one_mul, Pi.sub_apply, f]
  funext x
  have hd := mfderiv_sub (hf.mdifferentiable (by simp) x)
    (mdifferentiableAt_const (I := 𝓘(ℝ, Model (n+2))) (c := (1 : ℝ)))
  erw [mfderiv_const, sub_zero] at hd
  have hg : gradFun g (localizedError h σ (fun _ => 1) k) x = gradFun g f x := by
    unfold gradFun
    rw [he, hd]
  change g.inner x (gradFun g (localizedError h σ (fun _ => 1) k) x)
    (gradFun g (localizedError h σ (fun _ => 1) k) x) = g.inner x (gradFun g f x) (gradFun g f x)
  rw [hg]

omit [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, IsTopologicalAddGroup (V x)] [∀ x : M, ContinuousConstSMul ℝ (V x)] in
/-- The complete finite-chart global capacity family and its compact constant-localization
specialization. -/
theorem global_capacity (h : LineMetric (E := Model (n + 2)) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := Model (n + 2)) (V := V)) {α : Type w} [Finite α]
    (d : SNCData σ α) : GlobalCapacityContract h σ d := by
  refine ⟨regularMap h d, regularMetric h d, regular_pullback_laws h d, ?_, ?_⟩
  · intro χ hχ hc hb hcover
    refine ⟨localizedProfile_geometry h σ χ hχ hc hb, localizedProfile_eventually_eq h σ χ, ?_⟩
    obtain ⟨C, hC, hbound⟩ := global_localized_bounds h hh σ d χ hχ hb hcover
    refine ⟨C, hC, ?_⟩
    intro τ v A hA hv hp hb g hg he
    have H := hbound τ v A hA hv hp hb g hg he
    refine ⟨H, ?_⟩
    intro ε hε
    obtain ⟨K, hK⟩ := rates_eventually_small C A ε hε (n+2) (n+1)
    exact ⟨K, fun k hk t => ⟨((H t k).2.2.1).trans_lt (hK k hk).1,
      ((H t k).2.2.2).trans_lt (hK k hk).2⟩⟩
  · intro hM hcover
    let χ : M → ℝ := fun _ => 1
    have hχ : ContMDiff 𝓘(ℝ, Model (n+2)) 𝓘(ℝ,ℝ) ∞ χ := contMDiff_const
    have hc : HasCompactSupport χ := hM.of_isClosed_subset (isClosed_tsupport χ) (subset_univ _)
    have hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    have heq (k : ℕ) : localizedProfile h σ χ k =
        fun x : sectionDomain h σ => globalProfile h σ k x.val := by
      funext x
      exact one_mul _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have H := localizedProfile_geometry h σ χ hχ hc hb k
      rw [heq k] at H
      exact ⟨H.1, H.2.1, H.2.2.2⟩
    · intro K hK
      simpa only [heq] using localizedProfile_eventually_eq h σ χ K hK
    · obtain ⟨C, hC, hbound⟩ := global_localized_bounds h hh σ d χ hχ hb (fun x _ => hcover x)
      refine ⟨C, hC, ?_⟩
      intro τ v A hA hv hp hb g hg he
      have H := hbound τ v A hA hv hp hb g hg he
      have Herr (k : ℕ) : localizedError h σ χ k =
          fun x : sectionDomain h σ => globalProfile h σ k x.val - 1 := by
        funext x
        simp only [localizedError, localizedProfile, χ, one_mul]
      have Henergy (t : τ) (k : ℕ) := profile_const_error_energy h σ (g t) k
      refine ⟨?_, ?_⟩
      · intro t k
        have H' := H t k
        change Integrable _ _ ∧ Integrable _ _ ∧ _ ∧ _ at H'
        rw [Henergy t k, Herr k] at H'
        exact H'
      · intro ε hε
        obtain ⟨K, hK⟩ := rates_eventually_small C A ε hε (n+2) (n+1)
        refine ⟨K, ?_⟩
        intro k hk t
        have hm := (H t k).2.2.1
        have he := (H t k).2.2.2
        rw [Herr k] at hm
        rw [Henergy t k] at he
        exact ⟨hm.trans_lt (hK k hk).1, he.trans_lt (hK k hk).2⟩

end NativeGeometry

universe u v w

/-- The entire native family, retaining every approved original geometric antecedent. -/
theorem native_contract : NativeContract.{u, v, w} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ h hh
  refine ⟨zero_section h, ?_⟩
  intro σ α _ d
  exact global_capacity h hh σ d

/-- The full local and global original-capacity theorem family. -/
theorem full_contract : FullContract.{u, v, w} := ⟨localized_error, native_contract⟩

end DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
