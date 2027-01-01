/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the metric, distance and volume on the labelled open.
-/
import LabelTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

/-! # Pulling the outgoing family back to the actual terminal labels -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints
open Set Manifold MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

namespace MMPCheck
open Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

local notation "II" => 𝓘(ℝ, F)

/-- Use the incoming compatible atlas and the outgoing analytic germs.
The open lift and range are the conclusions of the matched model theorem. -/
theorem projective_label_transport :
    ∀ {X Y : Scheme.{0}} (r : X ⟶ Y) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ) (hr : r ≫ s = sX)
      {m n : ℕ} (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
      [IsClosedImmersion i], i ≫ projectiveBase m = sX →
    ∀ (G : Y.Opens) [IsIso (r ∣_ G)],
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ G}
    ∀ [ChartedSpace F S] [IsManifold 𝓘(ℂ, F) ∞ S] [T2Space S] [ConnectedSpace S],
    nativeDiscPointCompatible n j F (fun x : S => x.val.val) →
    ∀ (q : V → OverPoint sX) (f : OverPoint sX → Projectivization ℂ (Fin (m + 1) → ℂ)),
    Topology.IsClosedEmbedding f →
    (∀ (y : OverPoint sX) (H : MvPolynomial (Fin (m + 1)) ℂ), H.IsHomogeneous 1 →
      (H ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep H = 0)) →
    AnalyticGerms F (fun y => (f y).rep) q →
    ∀ k : S → V, Topology.IsOpenEmbedding k → (∀ x, rC (q (k x)) = x.val) →
    range k = {z : V | (q z).val (IsLocalRing.closedPoint ℂ) ∈ r ⁻¹ᵁ G} →
    ∃ _ : SigmaCompactSpace S, nativeDiscPointForward F k ∧ nativeDiscPrincipalRange F (range k) ∧
    ∀ h : ℝ → SmoothRiemannianMetric II V,
    ∃! g : ℝ → SmoothRiemannianMetric II S, nativeDiscPointTransport k h g ∧
      ∀ t : ℝ,
        let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace S := (g t).toPseudoMetricSpace
        let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
        letI : MeasurableSpace S := borel S
        letI : BorelSpace S := ⟨rfl⟩
        letI : MeasurableSpace V := borel V
        letI : BorelSpace V := ⟨rfl⟩
        Isometry k ∧ DenseRange k ∧ MeasurableEmbedding k ∧
          MeasurePreserving k (riemannianVolumeMeasure II S (g t))
            (riemannianVolumeMeasure II V (h t)) ∧
          ∃! e : Completion S ≃ᵢ Completion V, ∀ x : S, e x = (k x : Completion V) := by
  intro X Y r s sX hr m n i j _ hi G _
  let := ordinaryTopology sX
  let := ordinaryTopology s
  intro rC S _ _ _ _ hs q f hf hl hg k hk he hkr
  let a := fun z : V => (q z).val
  let b := fun x : S => x.val.val
  have himm := analytic_immersion sX i hi f hf hl q hg
  have ha := native_disc_marking_pointcompatible m i F a himm
  have hap (x : S) : a (k x) ≫ r = b x := congrArg Subtype.val (he x)
  have hU : ∀ x : S, b x (IsLocalRing.closedPoint ℂ) ∈ G := fun x => x.property
  obtain ⟨e, he', _⟩ := lift_biholomorphic r G i j a b ha hs k hk hap hU
  have hfor : nativeDiscPointForward F k :=
    ⟨lift_holomorphic r G i j a b ha hs k hk.continuous hap hU,
      ⟨_, hk.isOpen_range⟩, e, rfl, he'⟩
  let : ∀ z, IsLocalHom (nativeDiscPointEvaluation (a z)) :=
    fun z => Scheme.isLocalHom_stalkClosedPointTo' (a z)
  have hpr : nativeDiscPrincipalRange F (range k) := by
    rw [hkr]
    exact retain_principal (fun z => a z (IsLocalRing.closedPoint ℂ))
      (fun z => nativeDiscPointEvaluation (a z)) ha.1 (r ⁻¹ᵁ G)
  have : SigmaCompactSpace (range k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen II hk.isOpen_range)
  have cs : SigmaCompactSpace S := hk.isEmbedding.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  exact ⟨cs, hfor, hpr, label_transport k hfor hk.injective hpr⟩

end MMPCheck
end
