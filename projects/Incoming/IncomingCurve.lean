/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the incoming theorem on the ordinary projective curve.
-/
import CurveEquation
import CurveCovers
import CurveHeat

/-! # The curve comparison on the original points

The projective embeddings precede the ambient Kähler covers. The endpoint
forms are characterized on every patch. A fixed volume with the prescribed
curvature and an affine solution give the heat formula on the given metric.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow ComplexManifold.PotentialCurrent
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace MMPCheck.Projective

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 800000 in
-- Keep all witnesses on the same two complex point spaces.
/-- The incoming limit and both heat extrema for the given proper solution
in the constructed atlas. The open in the retained limit can be any
nonempty algebraic open of the target. -/
theorem incoming_on_curve {n t : ℕ} {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ X')
    (j : X ⟶ Proj (grading n)) [IsClosedImmersion j]
    (i' : X' ⟶ Proj (grading t)) [IsClosedImmersion i'] (s' : X' ⟶ Sℂ)
    (ht : i' ≫ projectiveBase t = s') (hj : j ≫ projectiveBase n = π ≫ s')
    (hd : Order.krullDim X = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hb : ∃ O : X'.Opens, Nonempty O ∧ IsIso (π ∣_ O))
    (hn' : ∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) :
    IsIso π ∧
    let Y := OverPoint (π ≫ s')
    let N := OverPoint s'
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let q := complexPointMap (π ≫ s') s' π rfl
    let m := fun y : Y => π (underlyingPoint (π ≫ s') y)
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, ∃ _ : ConnectedSpace Y,
    ∃ _ : CompactSpace N, ∃ _ : T2Space N, ∃ _ : ConnectedSpace N,
    ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
    ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (n + 1) → ℂ),
      Topology.IsClosedEmbedding f ∧
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
    ∃ f' : OverPoint s' → Projectivization ℂ (Fin (t + 1) → ℂ),
      Topology.IsClosedEmbedding f' ∧
      (∀ (y : OverPoint s') (P : MvPolynomial (Fin (t + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i' (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f' y).rep P = 0)) ∧
    ∀ (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ F = 1 →
    ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
      nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B : KahlerCover (fun y => (f' y).rep) η),
      ∃ B₀ B₁ : Form F Y 2, ModelsCover A id B₀ ∧ ModelsCover B q B₁ ∧
        (∀ C, ModelsCover A id C → C = B₀) ∧ (∀ C, ModelsCover B q C → C = B₁) ∧
        letI : MeasurableSpace Y := borel Y
        letI : BorelSpace Y := ⟨rfl⟩
        ∀ T : ℝ, 0 < T → ∀ (ν : Measure Y)
          (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
          (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y),
          DensitySlope ν E (T⁻¹ • (B₁ - B₀)) →
          CurveSolution T B₀ B₁ ν φ g → CurveHeat g q T m := by
  obtain ⟨hi, H⟩ := curve_heat_application.{uChart} n t π j i' s' ht hj hd hn
    ((native_disc_marking_pointbirational π).1 hb) hn'
  refine ⟨hi, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro q m
  obtain ⟨cy, ty, tn, cn, e, he, H⟩ := H
  have chy : ConnectedSpace Y := original_connected (π ≫ s') ⟨n, j, inferInstance, hj⟩
  have chn : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  obtain ⟨f, hf, hl, f', hf', hl', hA⟩ := curve_covers.{uChart, _, _} π j i' s' ht hj
  refine ⟨cy, ty, chy, cn, tn, chn, e, he, f, hf, hl, f', hf', hl', ?_⟩
  intro F _ _ _ hF
  obtain ⟨cY, hm, hc, H⟩ := H F hF
  refine ⟨cY, hm, hc, ?_⟩
  intro ι η A B
  obtain ⟨aX, PX, aY, PY, hpx, hpy, ha⟩ := hA A B
  obtain ⟨B₀, B₁, h₀, h₁, _, _, hflow⟩ := H aX PX aY PY hpx hpy
  obtain ⟨ha₀, ha₁⟩ := ha F hc B₀ B₁ h₀ h₁
  have hq : Continuous q := e.continuous.congr he
  refine ⟨B₀, B₁, ha₀, ha₁, fun _ h => cover_form_unique continuous_id h ha₀,
    fun _ h => cover_form_unique hq h ha₁, ?_⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  intro T hT ν E φ g hχ hs
  have hmid : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  obtain ⟨_, _, _, hp⟩ := curve_scalar_inputs hF hmid h₀.1 h₁.1 E hχ hs
  exact hflow T (T / 2) hmid g φ hp

end MMPCheck.Projective
end
