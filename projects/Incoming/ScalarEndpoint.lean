/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarClock
import ScalarVolume
import ScalarKltInitial

/-! # I6 for the actual flow, given the geometric and weak-current inputs

M is the isomorphism open of the resolution and V is the entire smooth
locus. The clock acts on M and the final initial predicate is on V.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- No convergence of potentials at time zero occurs among the inputs.
The weak initial-current tests are those in scalarInitialCharts. -/
theorem scalar_initial_from_clock (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure II M h))
    (q : SmoothRiemannianMetric II V) (V₀ : TopologicalSpace.Opens V)
    (p : M ≃ₘ⟮II, II⟯ V₀) (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ V₀)
    {φ : ℝ → V → ℝ} {u a b' : V → ℝ} {b T Du Da : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {h₀ : SmoothRiemannianMetric II M} {f : ℝ → Sc} {g : ℝ → SmoothRiemannianMetric II M}
    {ρ : M → ℝ} {A χ : DifferentialForm II M 2}
    (hpath : nativeDiscAffineClockPath h₀ f g ρ A χ T)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t (p x))
    (hcharts : scalarInitialCharts E (fun t x => φ t (p x)) (fun x => u (p x)) T)
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ∀ w : TangentSpace II x, let v := ![w, J x w]
      A x v + b * χ x v ≤ C * h.inner x w w)
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du)
    (ha : Continuous a) (ha' : ∀ x, |a x| ≤ Da) (hb' : Continuous b') :
    ∃ c : ℝ, nativeDiscPointKltInitial E (fun t x => φ t x + a x + t * b' x)
      (fun x => u x + c + a x) := by
  obtain ⟨hp, hμ⟩ := scalar_volume_transfer h q V₀ p hfull
  have hl (x : M) : -Du ≤ u (p x) := (abs_le.mp (hu' _)).1
  obtain ⟨hc, ⟨D, hs⟩, c, ht⟩ := scalar_identify_from_clock h hh hvol hb hT hpath
    he hl hcharts hC hA
  exact ⟨c, scalar_klt_initial q hb hT hp hμ hc hs ht hφ hu hu' ha ha' hb'⟩

end MMPCheck
