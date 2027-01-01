/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical divisor and the adapted volume charts.
-/
import FixedFrame
import FixedSubcover
import AdaptedChart
import WeightChartSmooth
import ChartGramCenter
import IntrinsicVolume
import CartierMetric
import AmbientAtlasBase

/-! # Construct the adapted volume before the flow

Choose one Cartier frame at each scheme point. All other squared norms
are recovered by evaluation in that fiber. The canonical divisor on the
source determines the coefficient, without any discrepancy data.
-/

noncomputable section

open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

open Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] {n : ℕ}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)


open private normalize_cont normalized_embedding from ProjectiveGluing

/-- The displayed projective map already determines the topology in
each normalized coordinate patch. -/
theorem ratio_patches_of_embedding {T : Type*} [TopologicalSpace T]
    (l : T → Projectivization ℂ (Fin (n + 1) → ℂ)) (h : Topology.IsClosedEmbedding l) :
    RatioPatches (fun y => (l y).rep) := by
  intro b
  refine ⟨(normalize_cont b).1.preimage h.continuous, ?_⟩
  exact normalized_embedding
    (fun t : {y // (l y).rep b ≠ 0} => l t.val) (h.isEmbedding.comp .subtypeVal)
    b (fun t => t.property)

/-- Construct the positive adapted volume ratio, the fixed-chart density
and its curvature from the canonical cycles on the source and a metric
on the actual Cartier frames. -/
theorem positive_ratio (s : X ⟶ Sℂ) [IsProper s] [TopologicalSpace (OverPoint s)]
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (l : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (l y).rep g = 0))
    (hw : RatioPatches (fun y => (l y).rep))
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (L : (Sℂ ⟶ X) → ℝ) (hL : ∀ y : OverPoint s, 0 < L y.val)
    (hsmooth : ∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm (fun t => (l t).rep) y (cartierFrameWeight U d cover L j ∘ Subtype.val))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (KX : AlgebraicCycle X ℤ)
    (hord : ∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * KX x)
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) (hjet : nativeDiscPointStalkJets s F r)
    (E : Module.Basis Iₙ ℂ F) {C : ℝ} (hC : 0 < C) (h : SmoothRiemannianMetric II V) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    let k := fun x => (cover x).choose
    let S := cartierFrameWeight U d cover L
    ∃ R, IsKltRatio r Q E ℓ (U ∘ k) (d ∘ k) (S ∘ k) C h R ∧ Continuous R ∧
      HasAdaptedChartDensity r Q E ℓ U d S C (adaptedDensity E h R) ∧
      ∀ v : V, ∀ u w : TangentSpace II v,
        2 * modelDdc (Real.log ∘ adaptedDensity E h R v) (chartAt F v v) u w =
          (-2 / (ℓ : ℝ)) *
            localDdc (fun y => Real.log (S (k (r v (IsLocalRing.closedPoint ℂ))) (r y))) v u w := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hX k S
  let m := fun v => r v (IsLocalRing.closedPoint ℂ)
  have hk (x) : x ∈ (U ∘ k) x := (cover x).choose_spec
  have twt : WeightTransitions r U d S := cartier_weight_transitions r U d cover hd ht L
  have hpos (j) (y : OverPoint s) (hy : y.val (IsLocalRing.closedPoint ℂ) ∈ U j) :
      0 < S j y.val := cartier_weight_pos U d cover hd ht L j y.val hy (hL y)
  have hp (j v) (hv : m v ∈ U j) : 0 < S j (r v) := hpos j ⟨r v, hr v⟩ hv
  obtain ⟨R, hR⟩ := klt_ratio i s Xn r hr hreg hdim hc hjet E ℓ (U ∘ k) (d ∘ k)
    (S ∘ k) hC h (fun x => ⟨hk x, hd _⟩) (fun j x hj => ht (k j) (k x) x hj (hk x))
    (fun v => hp _ v (hk _)) Q (fun j v hj => twt (k j) (k (m v)) v hj (hk _)) (by
      intro x hx A δx
      obtain ⟨g, hg, gen, val⟩ := hX.2 x hx
      refine ⟨g, hg, ?_, ?_⟩
      · exact (top_differential_image s (RingEquiv.refl X.functionField)
          (fun _ => rfl) Q x).symm.trans gen
      rw [← val, Function.comp_apply, hord (k x) x (hk x)]
      simp)
  have hD : HasAdaptedChartDensity r Q E ℓ U d S C (adaptedDensity E h R) :=
    density_from_ratio k (U ∘ k) (fun x => ⟨hk x, le_rfl⟩) hc.1 hℓ hp hR
  obtain ⟨W, a, hW, weights⟩ := klt_weights_of_smooth_germs s i hi l hl hw (U ∘ k) hk
  have ww := weights (S ∘ k) (fun x y hy => ⟨hpos (k x) y hy, hsmooth (k x) y hy⟩)
  have hRW : IsKltRatio r Q E ℓ W (d ∘ k) (S ∘ k) C h R :=
    fun v => ⟨(hR v).1, (hR v).2.1, fun c j hj => (hR v).2.2 c j ((hW j).2 hj)⟩
  have hDW : HasAdaptedChartDensity r Q E ℓ W (d ∘ k) (S ∘ k) C (adaptedDensity E h R) :=
    density_from_ratio (fun x : X => x) W (fun x => ⟨(hW x).1, le_rfl⟩) hc.1 hℓ
      (fun j v hj => hp (k j) v ((hW j).2 hj)) hRW
  refine ⟨R, hR, continuous_ratio hDW ?_, hD, ?_⟩
  · intro j v hj
    exact ⟨hp (k j) v ((hW j).2 hj),
      (weight_chart_smooth i s W a (S ∘ k) r hr hc ww j v hj).continuousAt⟩
  intro v u w
  have hsm := weight_chart_smooth i s W a (S ∘ k) r hr hc ww (m v) v (hW (m v)).1
  exact adapted_chart_curvature hc.1 twt hd hD hC v (k (m v)) (hk _) hsm (hp _ v (hk _)) u w

end MMPCheck
end
