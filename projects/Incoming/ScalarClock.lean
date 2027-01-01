/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarIdentify
import OriginalDiscClockConcavitySources

/-! # The actual positive-time clock supplies the comparison inputs

The pullback potential is prescribed only for positive t < T. The
auxiliary smooth metric h is unrelated to the reference metric h₀
in the volume density used by the clock.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold Filter
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Use the same b for the comparison pole and the two-time bound. -/
theorem scalar_identify_from_clock (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure II M h))
    {φ : ℝ → M → ℝ} {u : M → ℝ} {b T L : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {h₀ : SmoothRiemannianMetric II M} {f : ℝ → Sc} {g : ℝ → SmoothRiemannianMetric II M}
    {ρ : M → ℝ} {A χ : DifferentialForm II M 2}
    (hpath : nativeDiscAffineClockPath h₀ f g ρ A χ T)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t x)
    (hu : ∀ x, L ≤ u x) (hcharts : scalarInitialCharts E φ u T)
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ∀ w : TangentSpace II x, let v := ![w, J x w]
      A x v + b * χ x v ≤ C * h.inner x w w) :
    (∀ x, ConcaveOn ℝ (Ioo 0 T)
      (fun t => φ t x - (Module.finrank ℝ E : ℝ) * t * Real.log t)) ∧
    (∃ D : ℝ, ∀ x, |φ b x| ≤ D ∧ |φ (2 * b) x| ≤ D) ∧
    ∃ c : ℝ, ∀ᵐ x ∂riemannianVolumeMeasure II M h,
      Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x + c)) := by
  have hc (x : M) : ConcaveOn ℝ (Ioo 0 T)
      (fun t => φ t x - (Module.finrank ℝ E : ℝ) * t * Real.log t) := by
    apply (native_disc_affine_concavity h₀ f g ρ A χ T hpath x).1.congr
    intro t ht
    simp only [he t ht x]
  obtain ⟨_, _, _, _, hslab, hpole⟩ := hpath
  have hbb : b ≤ 2 * b := by linarith
  have hbT : b ∈ Ioo 0 T := ⟨hb, hbb.trans_lt hT⟩
  obtain ⟨D, hD⟩ := hslab b (2 * b) hb hbb hT
  have hs (x : M) : |φ b x| ≤ D ∧ |φ (2 * b) x| ≤ D := by
    rw [← he b hbT x, ← he (2 * b) ⟨hb.trans_le hbb, hT⟩ x]
    exact ⟨hD b ⟨le_rfl, hbb⟩ x, hD (2 * b) ⟨hbb, le_rfl⟩ x⟩
  obtain ⟨P, hk, _, hp⟩ := hpole b hbT
  exact ⟨hc, ⟨D, hs⟩, scalar_identify_on_resolution h hh hvol hb hT hc hs hu hcharts
    P hk A χ hC hp hA⟩

end MMPCheck
