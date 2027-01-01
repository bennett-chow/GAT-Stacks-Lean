/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the endpoint class comparison.
-/
import AffineSolution
import ClassEndpoints
import FiberGauge
import HermitianGauge
import MeasureSlope
import MetricWeights

/-! # Change representatives for the given metric on the Cartier fibers

Choose the corrections before seeing a flow. They work for every solution with
these reference data. Compactness bounds both primitives even near the singular set.
-/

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

/-- The two endpoint classes give a smooth corrected fiber metric, its
adapted measure and the affine correction of the scalar equation. -/
theorem affine_adjustment {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)] [CompactSpace (OverPoint s)]
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)) (hf : Topology.IsClosedEmbedding f)
    (lab : Z → OverPoint s)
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
      AffineSolution T A' χ' ν φ g u →
      RegularMeasureSolution T A B (gaugeVolume ν b) (gaugePotential a b φ) g
        (fun x => u x - a x) := by
  intro D hA hB hχ
  obtain ⟨a₀, b₀, a, b, ha₀, hb₀, ea, eb, ea', eb'⟩ :=
    class_endpoints (Subtype.val : OverPoint s → _) f hf (Subtype.val ∘ lab) A B A' χ'
      hT hA hB
  let h' := fun q : OverPoint s => gaugeNorm ℓ (b₀ q.val) (h q)
  refine ⟨a, b, h', ⟨a₀, b₀, ha₀, hb₀, ea, eb, fun _ => rfl, ea', eb'⟩,
    fun j q hq => gauge_norm_smooth ℓ b₀ h (d j) q (hb₀ q) (hs j q hq),
    ?_, measure_slope b (gauge_endpoints a b hT ea' eb') hχ, ?_⟩
  · refine hermitian_gauge hℓ hr (fun j y => hp j (lab y)) b b.contMDiff.continuous ?_ hν
    intro j y hy
    rw [← metric_weights_eq s v U d h' j (lab y) hy, ← metric_weights_eq s v U d h j (lab y) hy,
      congrFun eb y]
    exact gauge_norm_value ℓ (b₀ (lab y).val) (h (lab y)) (d j)
  obtain ⟨K, hK⟩ := ambient_bound (ratio_patches_of_embedding f hf) _ ha₀
  obtain ⟨L, hL⟩ := ambient_bound (ratio_patches_of_embedding f hf) _ hb₀
  have ha : ∀ y, |a y| ≤ K := fun y => by rw [congrFun ea y]; exact hK (lab y)
  have hb : ∀ y, |b y| ≤ L := fun y => by rw [congrFun eb y]; exact hL (lab y)
  exact fun _ _ _ => affine_solution hT a b ⟨K, ha⟩ ⟨L, hb⟩ ea' eb'

end MMPCheck
end
