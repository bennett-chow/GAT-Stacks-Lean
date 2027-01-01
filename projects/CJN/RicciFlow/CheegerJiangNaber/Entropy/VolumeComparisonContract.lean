/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.FromHeatEstimates
import RicciFlow.CheegerJiangNaber.Entropy.RegularityContract
import RicciFlow.CheegerJiangNaber.VolumeRatioSmooth

/-! A shared-witness contract for both parts of source Theorem 4.22.
This defines an open proposition; it does not assert the geometric theorem. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- The full actual dissipation, monotonicity and integrated energy drop on a
buffer. Differentiability is explicit, so a totalized derivative cannot serve
as evidence for the differential inequality. -/
def LocalEntropySetup.DissipatesOnBuffer (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror R T : ℝ) : Prop :=
  ∀ x ∈ riemannianBallOf g p R,
    (∀ t ∈ Ioc (0 : ℝ) T,
      HasDerivAt (fun s => A.entropy n Cerror s x)
        (deriv (fun s => A.entropy n Cerror s x) t) t ∧
      deriv (fun s => A.entropy n Cerror s x) t ≤
        -2 * t * localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x ∧
      -2 * t * localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x ≤ 0) ∧
    AntitoneOn (fun s => A.entropy n Cerror s x) (Ioc (0 : ℝ) T) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ T →
      (∫ t in a..b, 2 * t *
        localizedCorrectedDissipation g n A.kernel.density A.cutoff.value δ t x) ≤
          A.entropy n Cerror a x - A.entropy n Cerror b x)

end FixedSetup

section Volume
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- Part (2) for the same actual setup, an explicit chosen pinching curvature `K`,
and the printed comparison curvature `-δ²`.
The printed non-strict pinching tolerance, two square-root time scales and
upper time ten are retained. Positive finite model ratios are proved separately. -/
def LocalEntropySetup.ComparesVolumeOnBuffer (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror ε K R T : ℝ) : Prop :=
  ∀ x ∈ riemannianBallOf g p R, ∀ t ∈ Ioc (0 : ℝ) T, t ≤ 10 →
    |(smoothVolumeRatio g K x (Real.sqrt t * δ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt t * δ)).toReal| ≤ δ →
    |A.entropy n Cerror t x -
      Real.log (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt t)).toReal| ≤ ε

end Volume

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Proposed full Theorem 4.22 with one kernel/cutoff choice for every center,
time and comparison tolerance. The correction constant and threshold function
are uniform in the manifold. Integrability and joint measurability are outputs.
The pinching curvature may be any nonpositive `K >= -δ²` supported by the
same actual Ricci tensor; the logarithmic conclusion uses `-δ²`. This explicit
chosen-curvature interpretation is recorded in the source review. No entropy,
heat, volume-convergence or almost-cone estimate is assumed. -/
def LocalEntropyVolumeComparisonTheorem (n : ℕ) (v : ℝ) : Prop :=
  0 < n → 0 < v → ∃ Cerror : ℝ, 0 < Cerror ∧ ∃ δ₀ : ℝ → ℝ,
    (∀ ε : ℝ, 0 < ε → 0 < δ₀ ε ∧ δ₀ ε ≤ 1 / 4) ∧
    ∀ δ : ℝ, 0 < δ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M), RiemannianMetricComplete g →
    RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
    (∀ r : ℝ, 0 < r → r ≤ δ⁻¹ →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v * r ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p r)) →
    ∃ A : LocalEntropySetup g p δ (entropyCutoffConstant n),
      A.RegularOnBuffer n Cerror (δ⁻¹ / 2) ((δ⁻¹) ^ 2) ∧
      A.DissipatesOnBuffer n Cerror (δ⁻¹ / 2) ((δ⁻¹) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → δ ≤ δ₀ ε → ∀ K : ℝ, -(δ ^ 2) ≤ K → K ≤ 0 →
        RicciBoundedBelow g (((n - 1 : ℕ) : ℝ) * K) →
        A.ComparesVolumeOnBuffer n Cerror ε K (δ⁻¹ / 2) ((δ⁻¹) ^ 2)

/-- The common-witness theorem retains the original dissipation contract.
This conditional projection proves no existence of a kernel or entropy setup. -/
theorem LocalEntropyVolumeComparisonTheorem.dissipation {n : ℕ} {v : ℝ}
    (h : LocalEntropyVolumeComparisonTheorem.{u} n v) (hn : 0 < n) (hv : 0 < v) :
    LocalEntropyDissipationTheorem.{u} n v := by
  obtain ⟨Cerror, hCerror, δ₀, hδ₀, hfull⟩ := h hn hv
  refine ⟨Cerror, hCerror, ?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g p hg hRic hvol
  obtain ⟨A, hreg, hdiss, hcompare⟩ := hfull δ hδ M g p hg hRic hvol
  refine ⟨A, ?_⟩
  intro x hx
  obtain ⟨hd, hm, he⟩ := hdiss x hx
  exact ⟨fun t ht => (hd t ht).2, hm, he⟩

end CheegerJiangNaber
