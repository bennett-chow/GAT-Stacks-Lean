/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEmbeddedPotential
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # Euclidean derivatives of the actual second-zoom regular potential -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- The Euclidean differential of the distinguished potential satisfies the sharp
first-order estimate determined by the actual Hamilton identity and limiting entropy. -/
theorem ZoomAtlas.embeddedPotential_derivative_le {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {y : Euc 4}
    (hy : y ∈ j '' A.interiorChartDomain s) {b : ℝ} (hb : embeddedPotential j y ≤ b)
    (v : Euc 4) :
    |fderiv ℝ (embeddedPotential j) y v| ≤ Real.sqrt ((b - E.entropy) / (-(s:ℝ))) * ‖v‖ := by
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  let F := embeddedPotential j
  let g := euclideanMetric (E := Euc 4)
  have hdn := (A.embeddedPotential_smoothAt hs j hj y hy).mdifferentiableAt (by simp)
  let D : Euc 4 := gradFun g F y
  let w : TangentSpace (𝓡 4) y := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v
  have hin : inner ℝ D v = fderiv ℝ F y v := by
    have hh := (DifferentialGeometry.euclideanMetric_inner y (gradFun g F y) w).symm.trans
      (inner_gradFun g F y w)
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hng : ‖D‖ = Real.sqrt (normGradSqFun g F y) := by
    have hh := DifferentialGeometry.euclideanMetric_inner y (gradFun g F y) (gradFun g F y)
    change normGradSqFun g F y = inner ℝ D D at hh
    rw [hh, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hst : Real.sqrt (normGradSqFun g F y) ≤ Real.sqrt ((b-E.entropy)/(-(s:ℝ))) := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
    let φ := (A.chart i.val).lim
    let st : φ.times := ⟨s, interior_subset i.2⟩
    let χ := j ∘ φ.slice st
    obtain ⟨hχ, hmetric⟩ := A.chart_pullEuclidean i.val st hs z j hj
    have he : F ∘ χ = A.potential i.val s := funext (A.embeddedPotential_chart i.val hs i.2 j hj)
    have hpull := normGradSqFun_localPull g χ hχ F z hdn
    rw [hmetric, he] at hpull
    change Real.sqrt (normGradSqFun g F (χ z)) ≤ _
    rw [← hpull]
    exact A.flat_potential_gradient_sublevel i.val i.2 hs j hj z
      ((A.embeddedPotential_chart i.val hs i.2 j hj z) ▸ hb)
  change |fderiv ℝ F y v| ≤ _
  rw [← hin]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hng.trans_le hst) (norm_nonneg _))

/-- Along a longitudinal coordinate line the actual scalar derivative has the
same bound times the length of the longitudinal basis vector. -/
theorem ZoomAtlas.hasDerivAt_line_potential_bound {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ)
    (z : Euc 3) (v : ℝ) (hv : T.symm (z, v) ∈ j '' A.interiorChartDomain s)
    {b : ℝ} (hb : embeddedPotential j (T.symm (z, v)) ≤ b) :
    let f := fun w : ℝ => embeddedPotential j (T.symm (z, w))
    HasDerivAt f (deriv f v) v ∧
      |deriv f v| ≤ Real.sqrt ((b-E.entropy)/(-(s:ℝ))) * ‖T.symm (0, 1)‖ := by
  let F := embeddedPotential j
  have hF := (A.embeddedPotential_smoothAt hs j hj _ hv).contDiffAt.differentiableAt (by simp)
  have hcurve := (hasDerivAt_const v z).prodMk (hasDerivAt_id v)
  have hline := T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt v hcurve
  have htotal := hF.hasFDerivAt.comp_hasDerivAt v hline
  have htotal' : HasDerivAt (fun w : ℝ => embeddedPotential j (T.symm (z,w)))
      (fderiv ℝ F (T.symm (z,v)) (T.symm (0,1))) v := htotal
  refine ⟨htotal'.deriv ▸ htotal', ?_⟩
  rw [htotal'.deriv]
  exact A.embeddedPotential_derivative_le hs j hj hv hb _

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
