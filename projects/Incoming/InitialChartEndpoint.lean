/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import InitialChart
import ScalarCompact
import ScalarEndpoint

/-! # The initial predicate in the prescribed affine gauge

Use the scalar clock and the weak initial current on the isomorphism
open M. The result concerns the entire regular locus V.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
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

/-- The initial potential is recovered up to one constant. Only the weak
pairing of the evolving metric with smooth chart tests enters at time zero. -/
theorem initial_from_weak_current (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure II M h))
    (q : SmoothRiemannianMetric II V) (V₀ : TopologicalSpace.Opens V)
    (p : M ≃ₘ⟮II, II⟯ V₀) (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ V₀)
    {φ : ℝ → V → ℝ} {u : V → ℝ} {b T Du : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {h₀ : SmoothRiemannianMetric II M} {f : ℝ → Sc} {g : ℝ → SmoothRiemannianMetric II M}
    {ρ : M → ℝ} {A χ : DifferentialForm II M 2}
    (hpath : nativeDiscAffineClockPath h₀ f g ρ A χ T)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t (p x))
    (hw : InitialWeakCurrent (E := E) g A (fun x => u (p x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ∀ w : TangentSpace II x, let v := ![w, J x w]
      A x v + b * χ x v ≤ C * h.inner x w w)
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du) :
    ∃ c : ℝ, nativeDiscPointKltInitial E φ (fun x => u x + c) := by
  have hp : Continuous (fun x : M => (p x : V)) := continuous_subtype_val.comp p.continuous
  have hcharts := initial_charts_of_current Module.finrank_pos (by linarith only [hb, hT])
    hpath (φ := fun t x => φ t (p x)) he (hu.comp hp) (fun x => hu' (p x)) hw
  have hlim := scalar_initial_from_clock h hh hvol q V₀ p hfull hb hT hpath he hcharts hC hA
    hφ hu hu' (a := fun _ => 0) (b' := fun _ => 0) continuous_const
    (Da := 0) (fun _ => by simp) continuous_const
  simpa only [mul_zero, add_zero] using hlim

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- On the compact resolution it suffices to extend the background at a
single proper time. The Kähler metric on X is used only for integration
and comparison. The scalar clock may use a different reference metric. -/
theorem initial_on_resolution (h : SmoothRiemannianMetric II X)
    (hh : CanonicalKahlerPotential.IsKahler h) (Ω : TopologicalSpace.Opens X)
    [ConnectedSpace Ω] (q : SmoothRiemannianMetric II V) (V₀ : TopologicalSpace.Opens V)
    (p : Ω ≃ₘ⟮II, II⟯ V₀) (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ V₀)
    {φ : ℝ → V → ℝ} {u : V → ℝ} {b T Du : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {h₀ : SmoothRiemannianMetric II Ω} {f : ℝ → C^∞⟮II, Ω; ℝ⟯}
    {g : ℝ → SmoothRiemannianMetric II Ω} {ρ : Ω → ℝ} {A χ : DifferentialForm II Ω 2}
    (hpath :
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
      nativeDiscAffineClockPath h₀ f g ρ A χ T)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t (p x))
    (hw : InitialWeakCurrent (E := E) g A (fun x => u (p x)))
    (B : DifferentialForm II X 2)
    (hB : A + b • χ = DifferentialForm.pullback (fun y : Ω => (y : X))
      contMDiff_subtype_val B)
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du) :
    ∃ c : ℝ, nativeDiscPointKltInitial E φ (fun x => u x + c) := by
  let : SigmaCompactSpace Ω :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  obtain ⟨hres, C, hC, hA⟩ := scalar_compact_background h hh Ω A χ b B hB
  exact initial_from_weak_current (h.restrictOpen Ω) hres (scalar_volume_finite h Ω)
    q V₀ p hfull hb hT hpath he hw hC hA hφ hu hu'

end MMPCheck
