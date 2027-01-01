/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationJets
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi

/-! # Horizontal scalar curvature derivative from the divergence of the deviation -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem contracted_bianchi_frame (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : BryantComparison.IsMetricOrthonormal g x e) (w : TangentSpace I₄ x) :
    (∑ i, metricNabla0S g (metricRicci g) x (Fin.cons (e i) (vec2 (I := I₄) (e i) w))) =
      1 / 2 * mvfderiv I₄ (metricScalarAt g) x w := by
  have hb := contracted_bianchi_metric g x w
  change metricTraceFirstTwoField g (metricNabla0S g (metricRicci g)) x (fun _ : Fin 1 => w) =
    1/2 * g.inner x (gradFun g (metricScalarAt g) x) w at hb
  rw [traceField_frame g _ x e he,inner_gradFun] at hb
  apply Eq.trans _ hb
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext t; fin_cases t <;> rfl

/-- For the three tangential slots, the divergence of `T` is exactly
`(1-R) dR/2` on a normalized steady soliton. -/
theorem deviation_divergence_horizontal (hs : PositiveSolitonChart g f) (x : M)
    (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : BryantComparison.IsMetricOrthonormal g x e) (hX : gradFun g f x = q • e 0)
    (j : Fin 4) (hj : j ≠ 0) :
    (∑ i, metricNabla0S g (brendleDeviation g f) x
      (Fin.cons (e i) (vec2 (I := I₄) (e i) (e j)))) =
      (1 - metricScalarAt g x) / 2 * mvfderiv I₄ (metricScalarAt g) x (e j) := by
  let dR i := mvfderiv I₄ (metricScalarAt g) x (e i)
  let R := metricScalarAt g x
  let Rc := ricciTensor g x
  let D i := metricNabla0S g (metricRicci g) x (Fin.cons (e i) (vec2 (I := I₄) (e i) (e j)))
  have hdf (i) : g.inner x (gradFun g f x) (e i) = if i = 0 then q else 0 := by
    rw [hX, (g.inner x).map_smul]
    change q * g.inner x (e 0) (e i) = _
    rw [he]
    by_cases hi : i = 0
    · subst i; simp
    · simp only [ite_eq_right hi,ite_eq_right (Ne.symm hi),mul_zero]
  have hdfj : g.inner x (gradFun g f x) (e j) = 0 := (hdf j).trans (ite_eq_right hj)
  have heval (i) : metricNabla0S g (brendleDeviation g f) x
      (Fin.cons (e i) (vec2 (I := I₄) (e i) (e j))) =
      3*D i - (if i=j then dR i else 0) + (if i=0 then R*(q*Rc (e i) (e j)) else 0) := by
    rw [hs.nabla_brendleDeviation]
    change 3*D i - dR i * (g.inner x (e i) (e j) -
      g.inner x (gradFun g f x) (e i) * g.inner x (gradFun g f x) (e j)) +
      R*(Rc (e i) (e i) * g.inner x (gradFun g f x) (e j) +
        g.inner x (gradFun g f x) (e i) * Rc (e i) (e j)) = _
    rw [hdfj,hdf,he]
    split_ifs <;> ring
  have hb : (∑ i, D i) = 1/2*dR j := contracted_bianchi_frame x e he (e j)
  have hd := BryantComparison.Local.scalar_differential hs x (e j)
  rw [hX,map_smul] at hd
  change dR j = -2 * (q*Rc (e 0) (e j)) at hd
  simp_rw [heval]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hb]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change 3*(1/2*dR j)-dR j+R*(q*Rc (e 0) (e j)) = (1-R)/2*dR j
  linear_combination (R/2)*hd

end BryantBlueprint.NormalEndChart
