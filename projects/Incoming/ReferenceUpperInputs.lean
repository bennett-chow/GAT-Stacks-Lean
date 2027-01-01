/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import LabelUpperInputs
import HorizontalTestInputs
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Using the metric induced by the target projective embedding -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

/-- The same positive reference is used throughout the small time interval.
It need only be a metric on the common open. -/
def HorizontalReference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {D : Type} [TopologicalSpace D] [ChartedSpace E D]
    [IsManifold 𝓘(ℂ, E) ∞ D] (r : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D) : Prop :=
  ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, E) D) (δ : ℝ), 0 < δ ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      δ * h.inner x v v ≤ (r t).inner x v v

/-- A single grid comparison gives both the metric used in the determinant
argument on D and the ambient distance estimate on the entire model V.
Injectivity of the differential is required only over the smooth labels. -/
def GridReference (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V S D : Type) [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [ConnectedSpace V]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]
    [TopologicalSpace D] [ChartedSpace E D] [IsManifold 𝓘(ℂ, E) ∞ D] [T2Space D] : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [IsManifold J ∞ B]
    (k : S → V), nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    DenseRange k → ∀ (d : D ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (r : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D),
    nativeDiscPointTransport (k ∘ d) g r →
    ∀ (h : SmoothRiemannianMetric J B) (f : V → B), ContMDiff 𝓘(ℝ, E) J ∞ f →
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) J f (k x))) →
    ∀ (n : ℕ) (a C : ℝ), 0 < n → 0 < a → 0 ≤ C → HorizontalTests n a C g h k f →
    HorizontalReference r ∧
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
        (riemannianEDistOf h (f x) (f y)).toReal ≤ L * (riemannianEDistOf (g t) x y).toReal

/-- Use the reference from the grid on D without postulating a global
comparison of the Fubini–Study form with an arbitrary chosen cover. -/
def ReferenceUpper
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N S : Type)
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W] [T2Space W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S] [ConnectedSpace S] : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  ∀ {Y α ι : Type*} [TopologicalSpace Y] [Fintype α] [DecidableEq α]
    {w : Y → α → ℂ} {P : KahlerCover w ι}
    {p₀ : W → Y} {q : V → Y} (_ : Continuous p₀) (_ : Continuous q)
    {B : Form E W 2} {A χ : Form E V 2}, ModelsCover P p₀ B → ModelsCover P q A →
  ∀ (i : N → W) (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i) {β : Form E N 2},
    pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B = β →
  ∀ (h kT : SmoothRiemannianMetric 𝓘(ℝ, E) N) (m : N → ℝ) (U : Y → ℝ)
    {σ : Form E N 2} {a c C : ℝ}, TerminalData h kT m (U ∘ p₀ ∘ i) β σ a c C →
  ∀ (l : S → Y) (k : S → V), nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    (∀ x, q (k x) = l x) →
  ∀ (D : TopologicalSpace.Opens N) [SigmaCompactSpace D] (d : D ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S),
    (∀ x : D, p₀ (i x.val) = l (d x)) →
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
  ∀ {T : ℝ} (_ : 0 < T) {μ : Measure V} {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}, PositiveSolution T A χ μ φ g →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U (l x)| ≤ ε t) →
  ∀ (r : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D), nativeDiscPointTransport (k ∘ d) g r →
    (∃ R : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      riemannianVolumeMeasure 𝓘(ℝ, E) D (r t) ≤ ENNReal.ofReal (Real.exp R /
        ((Module.finrank ℂ E).factorial : ℝ)) •
        adaptedVolume (h.restrictOpen D) (fun x : D => m x)) →
    HorizontalReference r →
  ∀ {O : Type} [TopologicalSpace O] [ChartedSpace E O]
    [IsManifold 𝓘(ℂ, E) ∞ O] [T2Space O]
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) O) (j : N → O),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j → nativeDiscPointIsometry kT g₀ j →
  ∀ (D₁ : TopologicalSpace.Opens O) (b : D₁ ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S),
    (∀ x : D, j x.val = (b.symm (d x)).val) →
    let a₀ : S ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
      ⟨b.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b.symm.contMDiff,
        SchwarzPotential.contMDiff_real_of_complex b.contMDiff⟩
    letI : T2Space S := d.toHomeomorph.t2Space
    let gS := Diffeomorph.pullbackMetricCross (g₀.restrictOpen D₁) a₀
    PairUpper (fun t x y => (riemannianEDistOf (g t) (k x) (k y)).toReal)
      (fun x y => (riemannianEDistOf gS x y).toReal)

end MMPCheck.Projective
end
