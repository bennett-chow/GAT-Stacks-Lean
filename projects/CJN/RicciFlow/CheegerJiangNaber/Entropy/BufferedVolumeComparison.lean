/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.VolumeComparisonContract

/-! Separate the actual entropy cutoff scale from the volume-pinching tolerance.
This analytic extension is an open proof obligation for the neck application. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- The actual entropy retains cutoff parameter `δ`; only the pinching tests
use `σ`. This is not obtained by changing the setup to one at cutoff `σ`. -/
def LocalEntropySetup.ComparesVolumeAtTolerance (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror ε K σ R T : ℝ) : Prop :=
  ∀ x ∈ riemannianBallOf g p R, ∀ t ∈ Ioc (0 : ℝ) T, t ≤ 10 →
    |(smoothVolumeRatio g K x (Real.sqrt t * σ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt t * σ)).toReal| ≤ σ →
    |A.entropy n Cerror t x -
      Real.log (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt t)).toReal| ≤ ε

/-- Equal tolerances recover exactly the existing fixed-setup contract. -/
theorem LocalEntropySetup.comparesVolumeAtTolerance_self
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (Cerror ε K R T : ℝ) :
    A.ComparesVolumeAtTolerance n Cerror ε K δ R T ↔
      A.ComparesVolumeOnBuffer n Cerror ε K R T := Iff.rfl

end FixedSetup

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Proposed buffered strengthening needed by the neck entropy argument.
The threshold and correction constant precede the manifold, and one actual
setup works for every pinching tolerance `σ>=δ`. It remains an open proposition;
the source theorem at `σ=δ` alone does not prove this extension. -/
def BufferedLocalEntropyVolumeComparisonTheorem (n : ℕ) (v : ℝ) : Prop :=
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
      ∀ ε : ℝ, 0 < ε → ∀ σ : ℝ, δ ≤ σ → σ ≤ δ₀ ε →
        ∀ K : ℝ, -(δ ^ 2) ≤ K → K ≤ 0 →
        RicciBoundedBelow g (((n - 1 : ℕ) : ℝ) * K) →
        A.ComparesVolumeAtTolerance n Cerror ε K σ (δ⁻¹ / 2) ((δ⁻¹) ^ 2)

/-- The buffered extension implies the existing proposed source-level theorem,
using the very same actual setup. This proves no buffered extension. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.source_contract {n : ℕ} {v : ℝ}
    (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n v) :
    LocalEntropyVolumeComparisonTheorem.{u} n v := by
  intro hn hv
  obtain ⟨Cerror, hCerror, δ₀, hδ₀, hfull⟩ := h hn hv
  refine ⟨Cerror, hCerror, δ₀, hδ₀, ?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g p hg hRic hvol
  obtain ⟨A, hreg, hdiss, hcompare⟩ := hfull δ hδ M g p hg hRic hvol
  refine ⟨A, hreg, hdiss, ?_⟩
  intro ε hε hδsmall K hKlo hK hRicK
  exact hcompare ε hε δ le_rfl hδsmall K hKlo hK hRicK

end CheegerJiangNaber
