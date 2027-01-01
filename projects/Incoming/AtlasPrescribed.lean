/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two presentations of the regular locus.
-/
import AtlasHermitian
import HermitianGerms
import HermitianWeights
import PositiveRatio
import DifferentialFrame

/-! # The adapted volume in the prescribed regular atlas

The same homeomorphism of labelled points works for every choice of the
line metric and normalization. The source of the immersion in the
prescribed atlas may use a different projective embedding. No analytic
Jacobian, volume ratio or reference metric is supplied to the theorem.
-/

noncomputable section

open Set Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

open Projective
universe u
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {n m : ℕ}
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

/-- Fix the point identification before the weights. For any prescribed
measure the volume criterion may be checked entirely on the given atlas. -/
theorem atlas_prescribed (s : X ⟶ Sℂ)
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ baseℂ n = s)
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : Order.krullDim X = ↑(Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) (hjet : nativeDiscPointStalkJets s F r)
    (a : U ≃ₜ V) (j : X ⟶ Proj (grading m)) [IsClosedImmersion j]
    (hj : nativeDiscPointImmersion (grading m) j MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun x => r (a x) (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r (a x)))) :
    letI := ordinaryTopology s
    ∃ b : V ≃ₘ⟮II, II⟯ U, ContMDiff IC IC ∞ b ∧ ContMDiff IC IC ∞ b.symm ∧
      (∀ v, a (b v) = v) ∧ (∀ x, b.symm x = a x) ∧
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
    (∀ μ : Measure V, HermitianVolume r Q E ℓ W d H C μ ↔
      HermitianVolume (r ∘ a) Q E ℓ W d H C (μ.map b)) ∧
    (∀ ν : Measure U, HermitianVolume (r ∘ a) Q E ℓ W d H C ν ↔
      HermitianVolume r Q E ℓ W d H C (ν.map b.symm)) := by
  let := ordinaryTopology s
  obtain ⟨f, hf, _⟩ := hc.2.2 a m j hj
  let b : V ≃ₘ⟮II, II⟯ U :=
    ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
  have hb : ContMDiff IC IC ∞ b := f.symm.contMDiff
  have hab (v : V) : a (b v) = v := by rw [← hf]; exact f.apply_symm_apply v
  refine ⟨b, hb, f.contMDiff, hab, hf, ?_⟩
  intro l hl hl' κ W d cover hd ht H htH hpH hsH ℓ hℓ KX hord
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hKX E C hC
  have : IsProper (baseℂ n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hi]; infer_instance
  obtain ⟨L, hL, heq⟩ :=
    hermitian_weights (Subtype.val : OverPoint s → _) W d cover hd H hpH htH
  let S := cartierFrameWeight W d cover L
  have hs := hermitian_germs s W (fun y => (l y).rep) S H heq hsH
  have hex : Nonempty (SmoothRiemannianMetric II U) := by
    let := InnerProductSpace.rclikeToReal ℂ F
    exact Geometry.nonempty_smoothRiemannianMetric (I := II) (M := U)
  obtain ⟨h⟩ := hex
  have hx := (rational_frame s (Module.finrank ℂ F) hdim).1
  obtain ⟨R, hR, hcont, _⟩ :=
    positive_ratio s Xn i hi l hl' (ratio_patches_of_embedding l hl) W d cover hd ht
      L hL hs ℓ hℓ KX hord r hr hreg hx hc hjet E hC (Diffeomorph.pullbackMetricCross h b) Q hKX
  let p := r ∘ a
  have hp : p ∘ b = r := funext fun v => congrArg r (hab v)
  have hu := native_disc_marking_pointcompatible m j F p hj
  have ht' : WeightTransitions p W d H := fun j k x => htH j k ⟨p x, hr (a x)⟩
  have htV : nativeDiscPointSections F (fun y => p (b y) (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (p (b y))) := by
    change nativeDiscPointSections F (fun y => (p ∘ b) y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation ((p ∘ b) y))
    rw [hp]
    exact hc.1
  have H₀ := atlas_hermitian_volume (h := h) (R := R) (Q := Q) (C := C) (S := S)
    b hb hu.1 htV (klt_chart j p hu E) hℓ ht'
    (fun k x => hpH k ⟨p x, hr (a x)⟩) (fun k x => heq k ⟨p x, hr (a x)⟩)
    (fun x => (cover x).choose) (fun x => (cover x).choose_spec)
    (by rw [hp]; exact hR) hcont
  rw [hp] at H₀
  refine ⟨H₀, fun ν => ?_⟩
  rw [H₀, Measure.map_map b.continuous.measurable b.symm.continuous.measurable,
    show (b : V → U) ∘ b.symm = id from funext fun x => b.apply_symm_apply x, Measure.map_id]

end MMPCheck
end
