/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.Rigidity
import DifferentialGeometry.Geometry.Metric.UniversalCover.DimensionOne
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! The metric line covers a complete connected one-manifold by a submetry.
Every identification of distinct points gives a genuine translation period. -/
noncomputable section
open Bundle Manifold MeasureTheory Metric Set Function
open scoped ENNReal Topology ContDiff Manifold

namespace DifferentialGeometry

private theorem fixedPointFree_real_isometry_is_translation (e : ℝ ≃ᵢ ℝ)
    (hf : ∀ x, e x ≠ x) (x : ℝ) : e x = x + e 0 := by
  let A := e.toRealLinearIsometryEquiv
  have hA (x : ℝ) : A x = x * A 1 := by simpa using A.map_smul x (1 : ℝ)
  have ha : |A 1| = 1 := by rw [← Real.norm_eq_abs, A.norm_map, norm_one]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h | h
  · have hh := hA x
    rw [h, mul_one] at hh
    change e x - e 0 = x at hh
    linarith
  · exfalso
    apply hf (e 0 / 2)
    have hh := hA (e 0 / 2)
    rw [h, mul_neg_one] at hh
    change e (e 0 / 2) - e 0 = -(e 0 / 2) at hh
    linarith

open Geometry.Riemannian Geometry.Riemannian.Topology Geometry.Riemannian.Topology.UniversalCover
  Geometry.Riemannian.BonnetMyers Geometry.Curvature Geometry.Connection Integral.Measure
  PDE.RicciFlow.Perelman.KappaSolutions

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold (𝓡 1) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The universal Riemannian cover of a complete connected one-manifold is the line.
It maps each open ball exactly onto the original ball. Identified real parameters
differ by a translation period of the covering. -/
theorem exists_metric_line_cover_of_complete (g : SmoothRiemannianMetric (𝓡 1) M)
    (hg : RiemannianMetricComplete g) (p : M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 1) M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    ∃ F : ℝ → M, Surjective F ∧ (∀ x r, 0 < r → F '' ball x r = ball (F x) r) ∧
      ∀ u v : ℝ, F u = F v → u ≠ v → Periodic F (v-u) := by
  let : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
  let : Inhabited M := ⟨p⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 1) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E₁ M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 1)
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E₁ M
  let X := UniversalCover M
  let ĝ := liftedMetric (I := 𝓡 1) g
  let : RegularSpace X := uc_regularSpace (M := M) (𝓡 1)
  let : PseudoMetricSpace X := ĝ.toPseudoMetricSpace
  let x₀ : X := ⟨p, Path.Homotopic.Quotient.refl p⟩
  have hflat (z : X) (a b c : TangentSpace (𝓡 1) z) :
      riemannOp (LeviCivita ĝ) z a b c = 0 :=
    riemannOp_eq_zero_of_finrank_le_one _ (by simp) _ _ _ _
  obtain ⟨J, hJ⟩ := exists_euclidean_diffeomorph_of_simplyConnected_flat ĝ
    (liftedMetric_complete g hg) hflat x₀
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)) ≃ᵢ X := ⟨J.toEquiv, fun z w => by
    rw [ĝ.toPseudoMetricSpace_edist]
    exact edistOf_euclidean_diffeomorph ĝ J hJ z w⟩
  obtain ⟨j⟩ := exists_real_linearIsometryEquiv_of_finrank_eq_one
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁))) (by simp)
  let b := j.symm.toIsometryEquiv.trans e
  let F := fun x : ℝ => proj (b x)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y
    let : PathConnectedSpace M := (pathConnectedSpace_iff_connectedSpace).mpr inferInstance
    let q : X := ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p y)⟩
    exact ⟨b.symm q, by dsimp only [F]; rw [b.apply_symm_apply]; rfl⟩
  · intro x r hr
    have hx : riemannianBallOf ĝ (b x) r = ball (b x) r := by
      ext y; change edist (b x) y < ENNReal.ofReal r ↔ dist y (b x) < r
      rw [edist_comm, edist_lt_ofReal]
    have hp : riemannianBallOf g (F x) r = ball (F x) r := by
      ext y; change edist (F x) y < ENNReal.ofReal r ↔ dist y (F x) < r
      rw [edist_comm, edist_lt_ofReal]
    change (proj ∘ b) '' _ = _
    rw [image_comp, b.image_ball, ← hx, universalCover_image_ball_liftedMetric g (b x) r hr]
    exact hp
  · intro u v huv hne
    obtain ⟨a, ha⟩ := (proj_eq_iff_smul (b u) (b v)).mp huv
    let D : X ≃ᵢ X := ⟨(deckDiffeo (I := 𝓡 1) a).toEquiv, fun z w => by
      rw [ĝ.toPseudoMetricSpace_edist, ĝ.toPseudoMetricSpace_edist]
      exact universalCover_deck_isometry_of_liftedMetric g a z w⟩
    let T := b.trans (D.trans b.symm)
    have hT (x : ℝ) : b (T x) = a • (b x : UniversalCover M) := b.apply_symm_apply _
    have hfree (x : ℝ) : T x ≠ x := by
      intro h
      have ha₁ := (deckAct_eq_self_iff (b x)).mp ((hT x).symm.trans (congrArg b h))
      subst a
      exact hne (b.injective ((one_smul _ _).symm.trans ha))
    have htrans := fixedPointFree_real_isometry_is_translation T hfree
    have ht : T u = v := b.injective ((hT u).trans ha)
    have hτ : v-u = T 0 := by linarith [htrans u]
    intro x
    rw [hτ, ← htrans x]
    change proj (b (T x)) = proj (b x)
    rw [hT, proj_deckAct]

end DifferentialGeometry
