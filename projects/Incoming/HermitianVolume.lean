/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the original Cartier charts.
-/
import VolumeFrameChange
import VolumeGermChange
import RationalVolume

/-! # Testing the prescribed measure on any cover of Cartier frames

The frame used to write the density near a point need not be one of
the frames selected to compute the global measure.
-/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] {κ ι : Type*}

local notation "Iₙ" => Fin (Module.finrank ℂ F)
private local instance : MeasurableSpace V := borel V

/-- One open patch, tuple and coefficient germ per point suffice. The
weights H are the squared norms of the given local generators. -/
def HermitianVolume (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : κ → X.Opens) (d : κ → X.functionField)
    (H : κ → (Sℂ ⟶ X) → ℝ) (C : ℝ) (μ : Measure V) : Prop :=
  ∀ v : V, ∃ (c : KltChart r E v) (j : κ) (f : V → ℂ),
    r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    RepresentsNear r v (rationalCoefficient c Q ℓ (d j)) f ∧
    HasVolumeGerm μ E v (canonicalDensity c ℓ (H j) C f)

variable {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {H : κ → (Sℂ ⟶ X) → ℝ} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {ℓ : ℕ} {C : ℝ} {μ : Measure V}

/-- Any new family of frames covering the same points and related by
transition units with their squared norms gives the same local law. -/
theorem HermitianVolume.transfer {W : ι → X.Opens} {a : ι → X.functionField}
    {S : ι → (Sℂ ⟶ X) → ℝ} (h : HermitianVolume r Q E ℓ U d H C μ)
    (hr : Continuous (fun w => r w (IsLocalRing.closedPoint ℂ)))
    (hc : ∀ v, ∃ k, r v (IsLocalRing.closedPoint ℂ) ∈ W k)
    (ht : ∀ j k w, let x := r w (IsLocalRing.closedPoint ℂ)
      x ∈ U j → x ∈ W k → ∃ b : X.presheaf.stalk x,
        IsUnit b ∧ d j = algebraMap _ X.functionField b * a k ∧
        S k (r w) = ‖nativeDiscPointEvaluation (r w) b‖ ^ 2 * H j (r w)) :
    HermitianVolume r Q E ℓ W a S C μ := by
  intro v
  obtain ⟨c, j, f, hj, hf, hg⟩ := h v
  obtain ⟨k, hk⟩ := hc v
  have ht' : ∀ᶠ w in 𝓝 v, ∃ b : X.presheaf.stalk (r w (IsLocalRing.closedPoint ℂ)),
      IsUnit b ∧ d j = algebraMap _ X.functionField b * a k ∧
      S k (r w) = ‖nativeDiscPointEvaluation (r w) b‖ ^ 2 * H j (r w) := by
    filter_upwards [hr.continuousAt.eventually ((U j).isOpen.eventually_mem hj),
      hr.continuousAt.eventually ((W k).isOpen.eventually_mem hk)] with w hw hu
    exact ht j k w hw hu
  obtain ⟨g, hf', he⟩ := volume_frame_change hf ht' C
  exact ⟨c, k, g, hk, hf', volume_germ_change hg he⟩

/-- Compare any original frame test with the centered test, using only
the restrictions of the weights to the patches where the frames exist. -/
theorem hermitian_volume_eq (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (C : ℝ)
    (hr : Continuous (fun w => r w (IsLocalRing.closedPoint ℂ)))
    (ht : WeightTransitions r U d H) (k : X → κ) (hk : ∀ x, x ∈ U (k x))
    {S : κ → (Sℂ ⟶ X) → ℝ}
    (he : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → S j (r v) = H j (r v)) :
    HermitianVolume r Q E ℓ U d H C =
      IsCanonicalVolume r Q E ℓ (U ∘ k) (d ∘ k) (S ∘ k) C := by
  funext ν
  apply propext
  change HermitianVolume r Q E ℓ U d H C ν ↔
    HermitianVolume r Q E ℓ (U ∘ k) (d ∘ k) (S ∘ k) C ν
  constructor
  · intro h
    apply h.transfer (W := U ∘ k) hr (fun v => ⟨r v (IsLocalRing.closedPoint ℂ), hk _⟩)
    intro j x w y hj hx
    obtain ⟨b, hb, hb', he'⟩ := ht j (k x) w hj hx
    exact ⟨b, hb, hb', (he _ w hx).trans he'⟩
  intro h
  apply h.transfer hr (fun v => ⟨_, hk (r v (IsLocalRing.closedPoint ℂ))⟩)
  intro x j w y hx hj
  obtain ⟨b, hb, hb', he'⟩ := ht (k x) j w hx hj
  refine ⟨b, hb, hb', ?_⟩
  rw [Function.comp_apply, he _ w hx]
  exact he'

/-- Changing the common rational top form while keeping the actual local
generators fixed does not change the test on the original cover. -/
theorem hermitian_volume_rational (r : V → (Sℂ ⟶ X))
    (Q R : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : κ → X.Opens)
    (d : κ → X.functionField) (H : κ → (Sℂ ⟶ X) → ℝ) (C : ℝ) :
    HermitianVolume r Q E ℓ U d H C =
      HermitianVolume r R E ℓ U (fun j => Q.det R ^ ℓ * d j) H C := by
  funext ν
  unfold HermitianVolume
  simp only [coefficient_of_rational_change Q R]

end MMPCheck
end
