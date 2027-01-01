/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the weak initial condition on the regular locus.
-/
import ResolutionInputs

/-! # The initial input using only the retained geometry of the compact resolution -/

noncomputable section

open Bundle Manifold Set MeasureTheory ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "Iₙ" => Fin (Module.finrank ℂ E)

/-- Specialize the initial-current criterion to the actual resolution data.
The comparison time is T/4. The full-measure conclusion holds in particular
for the smooth metric of the supplied flow at that time. -/
theorem trace_from_weak_forms (Ω : TopologicalSpace.Opens X) (j : Ω → V)
    (hj : nativeDiscPointForward E j) (A K : DifferentialForm II V 2)
    (geo : InitialResolution Ω j A K) {T : ℝ} (hT : 0 < T)
    {u : V → ℝ} {Du : ℝ}
    {h : ℝ → SmoothRiemannianMetric II V}
    (B : Module.Basis Iₙ ℂ E) (D : V → E → ℝ) (hD : ∀ v, 0 < D v (chartAt E v v))
    (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    (hφ : ContinuousOn (fun q : ℝ × V => φ q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ N : ℝ, ∀ t ∈ Icc a b, ∀ v, |φ t v| ≤ N)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (h t) ∧
      canonicalFundamentalForm (h t) = A + t • (T⁻¹ • (K - A)) +
        manifoldDdc J (φ t) (φ t).contMDiff)
    (speed : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun u => φ u v)
      (2 * Real.log ((((Module.finrank ℂ E).factorial : ℝ) *
        MixedTrace.chartGramDensity (h t) (chartAt E v) (complexRealBasis (E := E) B)
          (chartAt E v v)) / D v (chartAt E v v))) t)
    (hw : WeakInitialForms (fun t => canonicalFundamentalForm (h t)) A u)
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du) :
    ∃ c : ℝ, nativeDiscPointKltInitial E (fun t x => φ t x) (fun x => u x + c) := by
  obtain ⟨⟨k, hk⟩, hcon, hd, hp, hgeo⟩ := geo
  let b := T / 4
  have hb : 0 < b := by unfold b; positivity
  have ht : 2 * b < T := by unfold b; linarith only [hT]
  obtain ⟨⟨H₀, H₁, h₀, h₁⟩, poles⟩ := hgeo (SchwarzPotential.contMDiff_real_of_complex hj.1)
  have hfull := resolution_range_full Ω j hj hd hp (h b)
  refine prescribed_affine_initial k hk Ω (h b) j hj hfull hb ht B D hD A
    (T⁻¹ • (K - A)) φ hφ hslab hg speed hw hu hu' ?_ (H₀ + b • (T⁻¹ • (H₁ - H₀))) ?_
  · rw [pullback_affine_slope]
    exact poles T hT
  rw [pullback_affine_slope, h₀, h₁, DifferentialForm.pullback_add,
    DifferentialForm.pullback_smul, pullback_affine_slope]

end MMPCheck
end
