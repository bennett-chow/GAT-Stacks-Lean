/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two presentations of the regular locus.
-/
import AnalyticVolume
import ClassCurvature

/-! # The curvature of the given volume on any compatible regular atlas

Use one auxiliary metric to compare local densities. Its ratio represents
the same Borel volume on the entire atlas. The curvature formula is
independent of both the metric and the local Cartier frame.
-/

noncomputable section

open Set Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

open Projective ComplexManifold.PotentialCurrent
universe u
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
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

/-- The logarithm of the prescribed density gives the same slope
as the squared norm of a local frame in every compatible chart. -/
theorem analytic_volume_slope (s : X ⟶ Sℂ)
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ baseℂ n = s)
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : Order.krullDim X = ↑(Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) :
    letI := ordinaryTopology s
    ∀ (l : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)),
    Topology.IsClosedEmbedding l →
    (∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (l y).rep g = 0)) →
    ∀ {κ : Type*} (W : κ → X.Opens) (d : κ → X.functionField),
    (∀ x : X, ∃ k, x ∈ W k) → (∀ k, d k ≠ 0) →
    (∀ k p, ∀ x ∈ W k, x ∈ W p →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d k = algebraMap (X.presheaf.stalk x) X.functionField u * d p) →
    ∀ H : κ → (Sℂ ⟶ X) → ℝ,
    WeightTransitions (Subtype.val : OverPoint s → _) W d H →
    (∀ k (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ W k → 0 < H k y.val) →
    (∀ k (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ W k →
      AmbientSmoothGerm (fun t => (l t).rep) y (H k ∘ Subtype.val)) →
    ∀ ℓ : ℕ, 0 < ℓ → ∀ KX : AlgebraicCycle X ℤ,
    (∀ k, ∀ x ∈ W k, Scheme.ord (d k) x = (ℓ : ℤ) * KX x) →
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    ∀ (E : Module.Basis Iₙ ℂ F) (C : ℝ), 0 < C →
    ∀ μ : Measure V, HermitianVolume r Q E ℓ W d H C μ →
    ∀ χ : Form F V 2, FrameSlope r W H ℓ χ ↔ DensitySlope μ E χ := by
  let := ordinaryTopology s
  intro l hl hl' κ W d cover hd ht H htH hpH hsH ℓ hℓ KX hord
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hKX E C hC μ hμ χ
  have hjet := native_disc_marking_pointstalkjets s F r hr hc.1
  have : IsProper (baseℂ n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hi]; infer_instance
  obtain ⟨L, hL, heq⟩ :=
    hermitian_weights (Subtype.val : OverPoint s → _) W d cover hd H hpH htH
  let S := cartierFrameWeight W d cover L
  have hs := hermitian_germs s W (fun y => (l y).rep) S H heq hsH
  have hex : Nonempty (SmoothRiemannianMetric II V) := by
    let := InnerProductSpace.rclikeToReal ℂ F
    exact Geometry.nonempty_smoothRiemannianMetric (I := II) (M := V)
  obtain ⟨h⟩ := hex
  have hx := (rational_frame s (Module.finrank ℂ F) hdim).1
  obtain ⟨R, hR, hcont, hD, _⟩ :=
    positive_ratio s Xn i hi l hl' (ratio_patches_of_embedding l hl) W d cover hd ht
      L hL hs ℓ hℓ KX hord r hr hreg hx hc hjet E hC h Q hKX
  let k := fun x => (cover x).choose
  have hk (x) : x ∈ (W ∘ k) x := (cover x).choose_spec
  have htV : WeightTransitions r W d H := fun j p v => htH j p ⟨r v, hr v⟩
  have hw (j : κ) (v : V) (hv : r v (IsLocalRing.closedPoint ℂ) ∈ W j) :
      S j (r v) = H j (r v) := heq j ⟨r v, hr v⟩ hv
  have hp (j : X) (v : V) (hv : r v (IsLocalRing.closedPoint ℂ) ∈ (W ∘ k) j) :
      0 < (S ∘ k) j (r v) := by
    rw [Function.comp_apply, hw _ v hv]
    exact hpH _ ⟨r v, hr v⟩ hv
  rw [hermitian_volume_eq r Q E ℓ C hc.1.1.1 htV k hk hw] at hμ
  have hm (μ : Measure V) :
      IsCanonicalVolume r Q E ℓ (W ∘ k) (d ∘ k) (S ∘ k) C μ ↔ μ = adaptedVolume h R :=
    canonical_measure_iff hc.1 hR hcont hℓ hk hp μ
  rw [(hm μ).mp hμ]
  refine (frame_slope_congr hc.1.1.1 hw ℓ χ).symm.trans ?_
  refine class_slope_iff hc.1 (cartier_weight_transitions r W d cover hd ht L)
    hd hD hC ?_ ?_ hcont (fun y => (hR y).1) χ
  · intro j v hv
    exact cartier_weight_pos W d cover hd ht L j (r v) hv (hL ⟨r v, hr v⟩)
  intro j v hv
  exact class_weight s i hi l hl' (ratio_patches_of_embedding l hl) r hr hc (S j) v
    (hs j ⟨r v, hr v⟩ hv)

end MMPCheck
end
