/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RestrictMeasure

/-! # Change the reference metric after the comparison map is fixed -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
universe u
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type u} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential

variable [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace U := borel U
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : BorelSpace V := ⟨rfl⟩

private theorem rebase_coefficient (E : Module.Basis Iₙ ℂ F)
    (h g : SmoothRiemannianMetric II V) (x : V) :
    riemannianVolumeDensity h g x * kltCoefficient E h x = kltCoefficient E g x := by
  have hp := (MixedTrace.metricGram_posDef h x (complexRealBasis (E := F) E)).det_pos
  have gp := (MixedTrace.metricGram_posDef g x (complexRealBasis (E := F) E)).det_pos
  have e := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x (complexRealBasis (E := F) E)
  rw [Real.sqrt_div gp.le] at e
  rw [e]
  unfold kltCoefficient
  have hn := (Real.sqrt_pos.mpr hp).ne'
  field_simp

/-- The ratio on V in an arbitrary reference metric, with the
measure obtained by comap from U. No Kähler assumption is used. -/
theorem ratio_on_reference (j : V → U) (hj : nativeDiscPointForward F j)
    {r : U → (Sℂ ⟶ X)}
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {W : X → X.Opens} {d : X → X.functionField}
    {H : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric II U} {R : U → ℝ}
    (hs : nativeDiscPointSections F (fun y => r y pt) (fun y => nativeDiscPointEvaluation (r y)))
    (hℓ : 0 < ℓ) (hm : ∀ i, i ∈ W i)
    (hp : ∀ i x, r x pt ∈ W i → 0 < H i (r x))
    (hr : IsKltRatio r Q E ℓ W d H C h R) (hc : Continuous R)
    (k : SmoothRiemannianMetric II V) :
    ∃ S : V → ℝ, Continuous S ∧ (adaptedVolume h R).comap j = adaptedVolume k S ∧
      IsKltRatio (r ∘ j) Q E ℓ W d H C k S := by
  obtain ⟨g, _, hg, hv⟩ := ratio_restriction (X := X) (F := F) (U := U) (V := V)
    j hj hs hℓ hp hr hc
  let S := fun x => riemannianVolumeDensity k g x * R (j x)
  have cs : Continuous S :=
    (riemannianVolumeDensity_contMDiff k g).continuous.mul (hc.comp hj.1.continuous)
  have hs' : IsKltRatio (r ∘ j) Q E ℓ W d H C k S := by
    intro x
    refine ⟨mul_pos (riemannianVolumeDensity_pos k g x) (hg x).1, (hg x).2.1, ?_⟩
    intro c i hi
    obtain ⟨hu, he⟩ := (hg x).2.2 c i hi
    refine ⟨hu, fun a ha => ?_⟩
    rw [he a ha]
    dsimp only [S, Function.comp_apply]
    rw [mul_comm (riemannianVolumeDensity k g x), mul_assoc, rebase_coefficient]
  exact ⟨S, cs, hv.symm.trans (reference_measure hm hg hs' cs), hs'⟩

end MMPCheck
end
