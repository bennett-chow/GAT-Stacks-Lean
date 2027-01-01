/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed adapted measures.
-/
import AtlasRatio
import AtlasVolumes
import HermitianVolume

/-! # Adapted measure on the two regular loci

The local law in the given atlas is equivalent to the local law in
the constructed atlas. Use one common rational form, the same metric
on each incident frame and the same volume convention on both sides.
-/

noncomputable section

open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

universe u
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type u} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [SigmaCompactSpace U] [SigmaCompactSpace V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "IC" => 𝓘(ℂ, F)
local notation "II" => 𝓘(ℝ, F)
private local instance : MeasurableSpace V := borel V
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : BorelSpace U := ⟨rfl⟩

/-- Transport the given Borel measure law, with a ratio witness only
on the constructed side. The two tests may choose unrelated regular
tuples and different Cartier patches at corresponding points. -/
theorem atlas_hermitian_volume (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {r : U → (Sℂ ⟶ X)}
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {κ : Type*} {W : κ → X.Opens} {d : κ → X.functionField}
    {H S : κ → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric II U} {R : V → ℝ}
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (ht : nativeDiscPointSections F (fun y => r (b y) (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r (b y))))
    (hc : ∀ x, Nonempty (KltChart r E x)) (hℓ : 0 < ℓ)
    (hw : WeightTransitions r W d H)
    (hp : ∀ j x, r x (IsLocalRing.closedPoint ℂ) ∈ W j → 0 < H j (r x))
    (he : ∀ j x, r x (IsLocalRing.closedPoint ℂ) ∈ W j → S j (r x) = H j (r x))
    (k : X → κ) (hk : ∀ x, x ∈ W (k x))
    (hr : IsKltRatio (r ∘ b) Q E ℓ (W ∘ k) (d ∘ k) (S ∘ k) C
      (Diffeomorph.pullbackMetricCross h b) R)
    (hR : Continuous R) (μ : Measure V) :
    HermitianVolume (r ∘ b) Q E ℓ W d H C μ ↔
      HermitianVolume r Q E ℓ W d H C (μ.map b) := by
  have hp' (j : X) (x : U) (hx : r x (IsLocalRing.closedPoint ℂ) ∈ (W ∘ k) j) :
      0 < (S ∘ k) j (r x) := (hp _ _ hx).trans_eq (he _ _ hx).symm
  have hu := atlas_ratio b hb hs hc hℓ hp' hr
  have hw' : WeightTransitions (r ∘ b) W d H := fun j l y => hw j l (b y)
  rw [hermitian_volume_eq r Q E ℓ C hs.1.1 hw k hk he,
    hermitian_volume_eq (r ∘ b) Q E ℓ C ht.1.1 hw' k hk
      (S := S) (fun j y hy => he j (b y) hy)]
  rw [canonical_measure_iff (r := r ∘ b) ht hr hR hℓ hk (fun j y => hp' j (b y)),
    canonical_measure_iff hs hu (hR.comp b.symm.continuous) hℓ hk hp',
    ← atlas_adapted_map b h R hR]
  have hm : MeasurableEmbedding (b : V → U) := b.toHomeomorph.measurableEmbedding
  exact hm.map_injective.eq_iff.symm

end MMPCheck
end
