/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the regular volume in the incoming scalar equation.
-/
import PositiveRatio
import ClassWeight
import CanonicalMeasure
import HermitianVolume

/-! # The prescribed volume in the regular charts

The squared norms of the Cartier frames determine a single Borel measure.
Compare it with a fixed smooth metric before selecting a scalar solution.
The transition identities for the weights are needed only on the regular locus.
-/

noncomputable section

open Set Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

open Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- For every smooth reference metric h, the same positive continuous ratio R
gives the adapted chart densities and the unique volume prescribed by the
original Hermitian weights. The normalization C is fixed throughout. -/
theorem canonical_ratio (s : X ⟶ Sℂ) [IsProper s] [TopologicalSpace (OverPoint s)]
    (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (f y).rep g = 0))
    (hf : Topology.IsClosedEmbedding f)
    {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d₀ j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k)
    (S : κ → (Sℂ ⟶ X) → ℝ)
    (hS : ∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < S j y.val ∧ AmbientSmoothGerm (fun t => (f t).rep) y (S j ∘ Subtype.val))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (KX : AlgebraicCycle X ℤ)
    (hord : ∀ j, ∀ x ∈ U j, Scheme.ord (d₀ j) x = (ℓ : ℤ) * KX x)
    (rV : V → (Sℂ ⟶ X)) (hrV : ∀ v, rV v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (rV v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F rV) (hjet : nativeDiscPointStalkJets s F rV)
    (B : Module.Basis Iₙ ℂ F) {C : ℝ} (hC : 0 < C) (h : SmoothRiemannianMetric II V) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    WeightTransitions rV U d₀ S →
    ∃ R : V → ℝ, (∀ v, 0 < R v) ∧ Continuous R ∧
      HasAdaptedChartDensity rV Q B ℓ U d₀ S C (adaptedDensity B h R) ∧
      ∀ μ : Measure V, HermitianVolume rV Q B ℓ U d₀ S C μ ↔ μ = adaptedVolume h R := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hKX twt
  let k := fun x => (cover x).choose
  let m := fun v => rV v (IsLocalRing.closedPoint ℂ)
  have hk (x) : x ∈ (U ∘ k) x := (cover x).choose_spec
  have hp (j v) (hv : m v ∈ U j) : 0 < S j (rV v) := (hS j ⟨rV v, hrV v⟩ hv).1
  obtain ⟨R, hR⟩ := klt_ratio i s hnX rV hrV hreg hdim hc hjet B ℓ (U ∘ k) (d₀ ∘ k)
    (S ∘ k) hC h (fun x => ⟨hk x, hd _⟩) (fun j x hj => ht (k j) (k x) x hj (hk x))
    (fun v => hp _ v (hk _)) Q (fun j v hj => twt (k j) (k (m v)) v hj (hk _)) (by
      intro x hx A δx
      obtain ⟨g, hg, gen, val⟩ := hKX.2 x hx
      refine ⟨g, hg, ?_, ?_⟩
      · exact (top_differential_image s (RingEquiv.refl X.functionField)
          (fun _ => rfl) Q x).symm.trans gen
      rw [← val, Function.comp_apply, hord (k x) x (hk x)]
      simp)
  have hD : HasAdaptedChartDensity rV Q B ℓ U d₀ S C (adaptedDensity B h R) :=
    density_from_ratio k (U ∘ k) (fun x => ⟨hk x, le_rfl⟩) hc.1 hℓ hp hR
  have hDk : HasAdaptedChartDensity rV Q B ℓ (U ∘ k) (d₀ ∘ k) (S ∘ k) C
      (adaptedDensity B h R) :=
    density_from_ratio (fun x : X => x) (U ∘ k) (fun x => ⟨hk x, le_rfl⟩) hc.1 hℓ
      (fun j v => hp (k j) v) hR
  have hcont : Continuous R := by
    refine continuous_ratio hDk ?_
    intro j v hj
    exact ⟨hp (k j) v hj, (class_weight s i hi f hl (ratio_patches_of_embedding f hf)
      rV hrV hc (S (k j)) v (hS (k j) ⟨rV v, hrV v⟩ hj).2).continuousAt⟩
  refine ⟨R, fun v => (hR v).1, hcont, hD, ?_⟩
  intro μ
  rw [hermitian_volume_eq rV Q B ℓ C hc.1.1.1 twt k hk (S := S) (fun _ _ _ => rfl)]
  exact canonical_measure_iff hc.1 hR hcont hℓ hk (fun j v => hp (k j) v) μ

end MMPCheck
end
