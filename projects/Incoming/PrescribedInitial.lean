/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the weak initial condition on the regular locus.
-/
import InitialForms
import InitialChartEndpoint

/-! # From the initial two-form current to Peng Lu's initial predicate

The chart choice and the distributional data are on V. Use only the forward
map returned before the initial input, the actual pullback family and the
positive-time affine equation on the resolution open.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold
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

/-- A single additive constant works on the entire regular locus. The
weak current uses the given forms, while the affine equation uses their
metrics transported to the open subset of the compact resolution. -/
theorem prescribed_initial (k : SmoothRiemannianMetric II X)
    (hk : CanonicalKahlerPotential.IsKahler k) (Ω : TopologicalSpace.Opens X)
    [ConnectedSpace Ω] (q : SmoothRiemannianMetric II V)
    (j : Ω → V) (hj : nativeDiscPointForward E j)
    (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ range j)
    {φ : ℝ → V → ℝ} {u : V → ℝ} {b T Du : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {ωₜ : ℝ → DifferentialForm II V 2} {A : DifferentialForm II V 2}
    (hw : WeakInitialForms ωₜ A u) {h : ℝ → SmoothRiemannianMetric II V}
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (h t) ∧ ωₜ t = canonicalFundamentalForm (h t))
    {g : ℝ → SmoothRiemannianMetric II Ω} (ht : nativeDiscPointTransport j h g)
    {h₀ : SmoothRiemannianMetric II Ω} {f : ℝ → C^∞⟮II, Ω; ℝ⟯}
    {ρ : Ω → ℝ} {χ : DifferentialForm II Ω 2}
    (hpath :
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
      nativeDiscAffineClockPath h₀ f g ρ
        (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A) χ T)
    (he : ∀ t ∈ Ioo 0 T, ∀ x, f t x = φ t (j x))
    (B : DifferentialForm II X 2)
    (hB : DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A +
      b • χ = DifferentialForm.pullback (fun y : Ω => (y : X)) contMDiff_subtype_val B)
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du) :
    ∃ c : ℝ, nativeDiscPointKltInitial E φ (fun x => u x + c) := by
  obtain ⟨D, e, hD, heq⟩ := hj.2
  let p : Ω ≃ₘ⟮II, II⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  have hp : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ D := by
    change ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ (D : Set V)
    rwa [hD]
  have eq (x : Ω) : (p x).val = j x := heq x
  have hweak := initial_regular_pullback j hj ht
    (initial_current_forms hw (by linarith only [hb, hT] : 0 < T) hg)
  refine initial_on_resolution k hk Ω q D p hp hb hT hpath ?_ ?_ B hB hφ hu hu'
  · intro t ht' x
    rw [eq, he t ht']
  rw [show (fun x : Ω => u (p x)) = u ∘ j from funext fun x => congrArg u (eq x)]
  exact hweak

end MMPCheck
