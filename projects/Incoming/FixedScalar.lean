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
import ResolutionTrace

/-! # Both scalar inputs from the same data on the same charts -/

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

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M] [CompactSpace M] {n : ℕ}
    {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Nontrivial F]
    [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)

/-- Supply the frame and the initial representative together. The central
positivity used in the weak-current argument follows from the adapted
density germ already needed in the frame argument. Use the generators
of the two canonical lattices in the specified frame throughout. -/
theorem scalar_inputs_fixed_frame
    (s : X ⟶ Sℂ) [IsProper s] [TopologicalSpace (OverPoint s)]
    (p : M ⟶ X)
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (l : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (l y).rep g = 0))
    (hw : RatioPatches (fun y => (l y).rep))
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField) (S : κ → (Sℂ ⟶ X) → ℝ)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (hS : ∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < S j y.val ∧ AmbientSmoothGerm (fun t => (l t).rep) y (S j ∘ Subtype.val))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ)
    (hord : ∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * KX x)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (hdisc : let P := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z j} (fun _ => α j) y)
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) (hjet : nativeDiscPointStalkJets s F r)
    (E : Module.Basis Iₙ ℂ F) (twt : WeightTransitions r U d S)
    {C : ℝ} (hC : 0 < C) (D : V → F → ℝ)
    {A B : Form F V 2} {H K : V → V → ℝ} (ha : nativeDiscPointModel H A)
    (hb : nativeDiscPointModel K B) (T : ℝ)
    (hχ : ∀ v, ∀ u w : TangentSpace II v,
      (T⁻¹ • (B - A)) v ![u, w] =
        2 * modelDdc (Real.log ∘ D v) (chartAt F v v) u w)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × V => φ q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ N : ℝ, ∀ t ∈ Icc a b, ∀ v, |φ t v| ≤ N)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        A + t • (T⁻¹ • (B - A)) + manifoldDdc J (φ t) (φ t).contMDiff)
    (speed : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun u => φ u v)
      (2 * Real.log ((((Module.finrank ℂ F).factorial : ℝ) *
        MixedTrace.chartGramDensity (g t) (chartAt F v) (complexRealBasis (E := F) E)
          (chartAt F v v)) / D v (chartAt F v v))) t)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (Ω : TopologicalSpace.Opens Y) (j : Ω → V) (hj : nativeDiscPointForward F j)
    (geo : InitialResolution Ω j A B) {u : V → ℝ} {Du : ℝ} (hu : UpperSemicontinuous u)
    (hu' : ∀ v, |u v| ≤ Du) (hT : 0 < T)
    (weak : WeakInitialForms (fun t => canonicalFundamentalForm (g t)) A u) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM →
    HasAdaptedChartDensity r Q E ℓ U d S C D →
    nativeDiscPointKltFrame n i p e F z α s r (T⁻¹ • (B - A)) T H K
      (fun t v => φ t v) (fun _ => 0) (fun _ => 0) ∧
    ∃ c : ℝ, nativeDiscPointKltInitial F (fun t x => φ t x) (fun x => u x + c) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hX hM hD
  constructor
  · obtain ⟨c, W, a, hW, weights, nonzero, transitions, ordX, ordM⟩ :=
      fixed_subcover s p e he i hi l hl hw U d S cover hd ht hS
        ℓ hℓ KX KM hord z α hdisc (Module.finrank ℂ F) Q hX hM
    let m := fun v => r v (IsLocalRing.closedPoint ℂ)
    have hvalue (j : X) (v : V) (hj : m v ∈ W j) (b : X.presheaf.stalk (m v)) (_ : IsUnit b)
        (heq : (d ∘ c) j = algebraMap (X.presheaf.stalk (m v)) X.functionField b * (d ∘ c) (m v)) :
        (S ∘ c) (m v) (r v) = ‖nativeDiscPointEvaluation (r v) b‖ ^ 2 * (S ∘ c) j (r v) :=
      weight_transition_value twt hd (c j) (c (m v)) v ((hW j).2 hj)
        ((hW (m v)).2 (hW (m v)).1) b heq
    have hcurv (v : V) (u w : TangentSpace II v) :
        (T⁻¹ • (B - A)) v ![u, w] = (-2 / (ℓ : ℝ)) *
          localDdc (fun y => Real.log ((S ∘ c) (m v) (r y))) v u w := by
      have hm := (hW (m v)).1
      have hs := weight_chart_smooth i s W a (S ∘ c) r hr hc weights (m v) v hm
      exact (hχ v u w).trans (adapted_chart_curvature hc.1 twt hd hD hC v (c (m v))
        ((hW (m v)).2 hm) hs (((weights (m v)).2 (r v) (hr v) hm).1) u w)
    obtain ⟨R, hR, frame⟩ := fixed_klt_frame i s p Xn e z α r hr hreg hdim hc hjet E ℓ hℓ
      W (d ∘ c) (fun j => ⟨(hW j).1, nonzero j⟩) transitions a (S ∘ c) weights hvalue
      hC (g 0) ha hb T hcurv Q ordX ordM
    have hcoef := adapted_coefficient_on_subcover twt (adapted_chart_center hD) c W hW
    apply frame φ g hφ hslab hg
    intro t htime v
    exact adapted_speed hcoef hR (g t) v (chart_center_speed E (g t) D v (speed t htime v))
  have hp (v : V) : 0 < D v (chartAt F v v) := by
    obtain ⟨b, k, hk, a, ha', _, hv⟩ := adapted_chart_center hD v
    have hnum := mul_ne_zero (ha'.map (nativeDiscPointEvaluation (r v))).ne_zero
      (pow_ne_zero ℓ b.nonsingular)
    have hden : 0 < S k (r v) := (hS k ⟨r v, hr v⟩ hk).1
    dsimp only at hv
    rw [hv]
    exact mul_pos hC (Real.rpow_pos_of_pos (div_pos
      (pow_pos (norm_pos_iff.mpr hnum) _) hden) _)
  exact trace_from_weak_forms Ω j hj A B geo hT E D hp φ hφ.continuousOn hslab hg speed weak hu hu'

end MMPCheck
end
