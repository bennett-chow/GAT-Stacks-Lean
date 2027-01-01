/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ChartGerms
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledJetBounds

/-! # Ricci and scalar derivative bounds for genuine metric representatives -/

noncomputable section
open Manifold Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {Φ : PartialDiffeomorph I₄ I₄ Cart M ∞} {K : Set Cart}
  {A : Tensor0SField (I := I₄) (M := M) ∞ 2}

private theorem ricci_field_eval {N : Type*} [TopologicalSpace N] [ChartedSpace Cart N]
    [IsManifold I₄ ∞ N] [T2Space N] (G : SmoothRiemannianMetric I₄ N) (x : N)
    (v : Fin 2 → TangentSpace I₄ x) :
    metricRicci G x v = ricciTensor G x (v 0) (v 1) := by
  have he : vec2 (I := I₄) (v 0) (v 1) = v := by funext j; fin_cases j <;> rfl
  exact (congrArg (metricRicciAt G x) he.symm).trans (metricRicciAt_apply_eq_ricciTensor G x _ _)

theorem PullbackGerm.ricci_apply (P : PullbackGerm Φ g A K) {x : Cart} (hx : x ∈ P.region)
    (v w : Cart) :
    ricciTensor P.metric x v w = ricciTensor g (Φ x) (mfderiv I₄ I₄ Φ x v) (mfderiv I₄ I₄ Φ x w) :=
  BryantOrbifold.ricci_of_local_isometry P.metric g Φ P.region
    (fun _ hy => ⟨Φ, P.inside hy, fun _ _ => rfl⟩) P.metric_eq x hx v w

set_option backward.isDefEq.respectTransparency false in
/-- All intrinsic Ricci derivatives are unchanged by this metric isometry on its open region. -/
theorem PullbackGerm.ricciJet (P : PullbackGerm Φ g A K) (k : ℕ) {x : Cart} (hx : x ∈ P.region) :
    covariantJetSize P.metric (metricRicci P.metric) k x =
      covariantJetSize g (metricRicci g) k (Φ x) := by
  apply congrArg Real.sqrt
  let S := P.region
  let T : Opens M := ⟨Φ '' (S : Set Cart), image_opens_isOpen Φ P.inside⟩
  let ψ : S ≃ₘ⟮I₄,I₄⟯ T := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ P.inside
  have hd (y : S) (v : Cart) : mfderiv I₄ I₄ ψ y v = mfderiv I₄ I₄ Φ (y : Cart) v :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ P.inside y v
  apply normSq0S_iterCov_of_metric_isometry_on_opens P.metric g S T ψ _ (metricRicci P.metric)
    (metricRicci g) _ k (⟨x,hx⟩ : S)
  · intro y v w
    rw [hd,hd]
    exact P.metric_eq y y.property v w
  · intro y v
    simp_rw [hd]
    let v' (j : Fin 2) := mfderiv I₄ I₄ Φ (y : Cart) (v j)
    exact (ricci_field_eval P.metric (y : Cart) v).trans ((P.ricci_apply y.property _ _).trans
      (ricci_field_eval g (Φ (y : Cart)) v').symm)

/-- A uniform curvature bound on the original rescaled soliton controls both the Ricci
derivative and the rank-zero scalar derivative of every choice of local representative. -/
theorem PullbackGerm.curvatureJetBounds (P : PullbackGerm Φ g A K) (k : ℕ) {x : Cart}
    (hx : x ∈ P.region) {B : ℝ} (hB : covariantJetSize g (metricRm04 g) k (Φ x) ≤ B) :
    let H := √((Module.finrank ℝ Cart : ℝ)^((2 + k) + 2)) * B
    covariantJetSize P.metric (metricRicci P.metric) k x ≤ H ∧
      covariantJetSize P.metric (NormalEndChart.scalarCurvatureTensor P.metric) k x ≤
        √((Module.finrank ℝ Cart : ℝ)^((0 + k) + 2)) * H := by
  have h := (P.ricciJet k hx).le.trans ((ricciJet_le_curvature g k (Φ x)).trans
    (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)))
  exact ⟨h,(scalarJet_le_ricci P.metric k x).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))⟩

end BryantLaw
