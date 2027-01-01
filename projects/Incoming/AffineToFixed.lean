/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the weak tests in the two scalar normalizations.
-/
import AmbientSolution
import AffineAdjustment
import ClosedShift

/-! # Passing an affine solution to the prescribed segment

Use the original current to obtain full regular tests. After the affine adjustment,
restrict these tests to the locally ambient ones. The new norm and the new volume
are chosen before the flow. Neither adjustment changes the physical metric.
-/

noncomputable section
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
  [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V]
  {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace V := borel V

/-- Rewrite only the segment expression and restrict the class of tests.
The original time variable and the same weak-current basis are retained. -/
theorem ambient_of_regularMeasure (w : Y → β → ℂ) (p : V → Y)
    {T : ℝ} {A B : DifferentialForm II V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    {u : V → ℝ} (h : RegularMeasureSolution T A B μ φ g u) :
    AmbientSolution w p T A (T⁻¹ • (B - A)) μ φ g u := by
  let : SecondCountableTopology V :=
    ChartedSpace.secondCountable_of_sigmaCompact E V
  obtain ⟨hs, hb, hg, hv, hu, hL, m, e, hm, hw⟩ := h
  refine ⟨hs, hb, ?_, hv, hu, hL, m, e, hm, fun σ _ => hw σ⟩
  intro s ht
  have he : (1 - s / T) • A + (s / T) • B = A + s • (T⁻¹ • (B - A)) := by
    rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
    abel
  rw [← he]
  exact hg s ht

end MMPCheck
end

noncomputable section
open Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [Algebra ℂ X.functionField]
    {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z] {κ : Type*} {n : ℕ}

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)
private local instance : MeasurableSpace Z := borel Z

/-- Choose the new norm once, with the same Cartier equations, chart basis
and positive normalization. The implication starts with ambient tests for
the original background and gives ambient tests for the fixed segment. -/
theorem affine_to_fixed {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    [CompactSpace (OverPoint s)] [T2Space (OverPoint s)]
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)) (hf : Topology.IsClosedEmbedding f)
    (lab : Z → OverPoint s)
    (hg : AnalyticGerms F (fun y => (f y).rep) lab)
    (hr : Continuous (fun y => (lab y).val (IsLocalRing.closedPoint ℂ)))
    {v : X → ℤ} (h : ∀ q : OverPoint s, CartierNorm v q.val)
    (U : κ → X.Opens) (d : κ → X.functionField)
    (hp : ∀ j (q : OverPoint s), q.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < metricWeights s v d h j q.val)
    (hs : ∀ j (q : OverPoint s), q.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm (fun a => (f a).rep) q (fun a => cartierNormValue (h a) (d j)))
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} (hℓ : 0 < ℓ) {C : ℝ} {ν : Measure Z}
    (hν : HermitianVolume (Subtype.val ∘ lab) Q E ℓ U d (metricWeights s v d h) C ν)
    (A B A' χ' : Form F Z 2) {T : ℝ} (hT : 0 < T) :
    IsClosedReal11 A →
    let D := ambientDdc (F := F) (Subtype.val : OverPoint s → _) f hf (Subtype.val ∘ lab)
    D.mkQ A = D.mkQ A' → D.mkQ B = D.mkQ A' + T • D.mkQ χ' → DensitySlope ν E χ' →
    ∃ (a b : C^∞⟮II, Z; ℝ⟯) (h' : ∀ q : OverPoint s, CartierNorm v q.val),
    (∃ a₀ b₀ : (Sℂ ⟶ X) → ℝ,
      (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ Subtype.val)) ∧
      (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (b₀ ∘ Subtype.val)) ∧
      ⇑a = a₀ ∘ (Subtype.val ∘ lab) ∧ ⇑b = b₀ ∘ (Subtype.val ∘ lab) ∧
      (∀ q, h' q = gaugeNorm ℓ (b₀ q.val) (h q)) ∧
      let J := canonicalRealTangentJ (E := F) (M := Z)
      A = A' + manifoldDdc J a a.contMDiff ∧
      B = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff) ∧
    (∀ j (q : OverPoint s), q.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm (fun t => (f t).rep) q (fun t => cartierNormValue (h' t) (d j))) ∧
    HermitianVolume (Subtype.val ∘ lab) Q E ℓ U d (metricWeights s v d h') C (gaugeVolume ν b) ∧
    DensitySlope (gaugeVolume ν b) E (T⁻¹ • (B - A)) ∧
    ∀ (φ : ℝ → C^∞⟮II, Z; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II Z) (u : Z → ℝ),
      AmbientSolution (fun y => (f y).rep) lab T A' χ' ν φ g u →
      AmbientSolution (fun y => (f y).rep) lab T A (T⁻¹ • (B - A))
        (gaugeVolume ν b) (gaugePotential a b φ) g
        (fun x => u x - a x) := by
  intro ha D eA eB hsl
  obtain ⟨a, b, h', he, hs', hν', hsl', applyAdj⟩ :=
    affine_adjustment f hf lab hr h U d hp hs hℓ hν A B A' χ' hT eA eB hsl
  refine ⟨a, b, h', he, hs', hν', hsl', ?_⟩
  obtain ⟨_, _, _, _, _, _, _, ea, _⟩ := he
  have ha' := isClosedReal11_of_ddc_shift ha ea
  intro φ g u sol
  have hsol := (ambient_solution_iff (ratio_patches_of_embedding f hf)
    (fun y => (f y).rep_nonzero) hg hT ha').mp sol
  exact ambient_of_regularMeasure _ _ (applyAdj φ g u hsol)

end MMPCheck
end
