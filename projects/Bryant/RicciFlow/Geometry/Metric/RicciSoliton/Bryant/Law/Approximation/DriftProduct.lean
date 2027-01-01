/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual

/-! # Weighted rough Laplacian of a product of covariant tensors

We combine the first and second covariant Leibniz formulas from the foundation
with the drift trace. This includes products of one-forms and rank-zero tensors.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

/-- Covariant Leibniz rule in the same ordered slots used by the rough product rule. -/
theorem metricNabla0S_product_apply (g : SmoothRiemannianMetric I M) {a b : ℕ}
    (A : Field a) (B : Field b) (x : M) (d : TangentSpace I x)
    (v : Fin a → TangentSpace I x) (w : Fin b → TangentSpace I x) :
    metricNabla0S g (tensor0SFieldProduct ∞ A B) x (Fin.cons d (Fin.append v w)) =
      metricNabla0S g A x (Fin.cons d v) * B x w + A x v * metricNabla0S g B x (Fin.cons d w) := by
  have hreal {s : ℕ} (U : Field s) :
      TotalNabla0SRealizes s (metricCov g) U (metricNabla0S g U) :=
    totalNabla0S_realizes s (metricCov g) U (totalNabla0S_regularity s _ (metricCov_smooth g) U)
  have hD := totalNabla0SRealizes_unique (hreal (tensor0SFieldProduct ∞ A B))
    (tensor0SProductNabla_realizes _ A _ B _ (hreal A) (hreal B))
  rw [hD, tensor0SProductNabla_apply]

/-- Drifted Leibniz formula in an orthonormal basis of the actual metric. -/
theorem weightedRoughLaplacian0S_product (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    {a b : ℕ} (A : Field a) (B : Field b) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : Fin a → TangentSpace I x) (w : Fin b → TangentSpace I x) :
    weightedRoughLaplacian0S g p (tensor0SFieldProduct ∞ A B) x (Fin.append v w) =
      weightedRoughLaplacian0S g p A x v * B x w +
      A x v * weightedRoughLaplacian0S g p B x w +
      2 * ∑ i, metricNabla0S g A x (Fin.cons (e i) v) *
        metricNabla0S g B x (Fin.cons (e i) w) := by
  let DA := metricNabla0S g A
  let DB := metricNabla0S g B
  let D₂A := metricNabla0S g DA
  let D₂B := metricNabla0S g DB
  have hreal {s : ℕ} (U : Field s) :
      TotalNabla0SRealizes s (metricCov g) U (metricNabla0S g U) :=
    totalNabla0S_realizes s (metricCov g) U (totalNabla0S_regularity s _ (metricCov_smooth g) U)
  have hD : metricNabla0S g (tensor0SFieldProduct ∞ A B) = tensor0SProductNabla A DA B DB :=
    totalNabla0SRealizes_unique (hreal _)
      (tensor0SProductNabla_realizes _ A DA B DB (hreal A) (hreal B))
  have hD₂ : metricNabla0S g (tensor0SProductNabla A DA B DB) =
      tensor0SProductNabla2 A DA D₂A B DB D₂B :=
    totalNabla0SRealizes_unique (hreal _)
      (tensor0SProductNabla2_realizes _ A DA D₂A B DB D₂B
        (hreal A) (hreal DA) (hreal B) (hreal DB))
  rw [weightedRoughLaplacian0S_frame g p _ x e he, weightedRoughLaplacian0S_frame g p A x e he,
    weightedRoughLaplacian0S_frame g p B x e he, hD, hD₂]
  have H (i : Fin n) := tensor0SProductNabla2_apply A DA D₂A B DB D₂B x (e i) (e i) v w
  change ∀ i : Fin n, tensor0SProductNabla2 A DA D₂A B DB D₂B x
    (metricTraceInput (I := I) (e i) (e i) (Fin.append v w)) =
      D₂A x (metricTraceInput (I := I) (e i) (e i) v) * B x w +
      DA x (Fin.cons (e i) v) * DB x (Fin.cons (e i) w) +
      DA x (Fin.cons (e i) v) * DB x (Fin.cons (e i) w) +
      A x v * D₂B x (metricTraceInput (I := I) (e i) (e i) w) at H
  simp only [H, tensor0SProductNabla_apply,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  dsimp only [DA, DB, D₂A, D₂B]
  ring

end BryantBlueprint
