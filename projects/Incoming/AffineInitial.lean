/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the weak initial condition on the regular locus.
-/
import TransportClock
import PrescribedInitial

/-! # Recover the initial potential from the given positive-time chart equation

Use the coordinate density of the given measure and the weak initial
current on the regular locus. The resolution hypotheses refer only to
the fixed geometry and the affine backgrounds.
-/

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

/-- The reference metric on the resolution open is the pullback at b.
The proof derives the affine path and diagonal metric tests. No convergence
of the potentials is required as an additional premise. -/
theorem prescribed_affine_initial (k : SmoothRiemannianMetric II X)
    (hk : CanonicalKahlerPotential.IsKahler k) (Ω : TopologicalSpace.Opens X)
    [ConnectedSpace Ω] (q : SmoothRiemannianMetric II V)
    (j : Ω → V) (hj : nativeDiscPointForward E j)
    (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V q, x ∈ range j)
    {u : V → ℝ} {b T Du : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    {h : ℝ → SmoothRiemannianMetric II V}
    (B : Module.Basis Iₙ ℂ E) (D : V → E → ℝ) (hD : ∀ v, 0 < D v (chartAt E v v))
    (A χ : DifferentialForm II V 2) (φ : ℝ → C^∞⟮II, V; ℝ⟯)
    (hφ : ContinuousOn (fun q : ℝ × V => φ q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ N : ℝ, ∀ t ∈ Icc a b, ∀ v, |φ t v| ≤ N)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (h t) ∧
      canonicalFundamentalForm (h t) = A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff)
    (speed : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun u => φ u v)
      (2 * Real.log ((((Module.finrank ℂ E).factorial : ℝ) *
        MixedTrace.chartGramDensity (h t) (chartAt E v) (complexRealBasis (E := E) B)
          (chartAt E v v)) / D v (chartAt E v v))) t)
    (hw : WeakInitialForms (fun t => canonicalFundamentalForm (h t)) A u)
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du) :
    let hR := SchwarzPotential.contMDiff_real_of_complex hj.1
    let P := DifferentialForm.pullback j hR A
    let Q := DifferentialForm.pullback j hR χ
    (∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
        0 ≤ P x e + r * Q x e + manifoldDdc J L L.contMDiff x e) →
    ∀ H : DifferentialForm II X 2,
    P + b • Q = DifferentialForm.pullback (fun y : Ω => (y : X)) contMDiff_subtype_val H →
      ∃ c : ℝ, nativeDiscPointKltInitial E (fun t x => φ t x) (fun x => u x + c) := by
  intro hR P Q poles H hH
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  obtain ⟨g, ht, _⟩ := native_disc_marking_pointtransport E j hj h
  have clock := transport_clock j hj ht b B D hD A χ φ T hφ hslab hg speed poles
  exact prescribed_initial k hk Ω q j hj hfull hb hT hw (h := h)
    (fun t ht' => ⟨(hg t ht').1, rfl⟩) ht clock (fun _ _ _ => rfl)
    H hH (fun t _ => (φ t).contMDiff.continuous) hu hu'

end MMPCheck
end
