/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedParallelProjector
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRegularSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRepresentativeCurvature
import DifferentialGeometry.Geometry.Connection.Cylinder
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci

/-! # Synchronous metrics on the original weak round tangent's regular carriers -/
noncomputable section
open Set Filter MeasureTheory Topology Bundle Manifold Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The Ricci tensor in *any* regular chart of a metrically spherical-cylinder
slice is parallel. Its horizontal projection is read from the metric and the
Hessian-free pullback of the axial height. -/
theorem regularChart_parallelRicci_of_round_slice (φ : V.flow.RegularChart) (t : φ.times)
    (ht : (t : ℝ) < 0) (hacc : IsLeftAccumulationTime V.times t)
    (e : V.flow.Slice ⟨t, φ.times_subset t.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) (p : φ.Carrier) :
    totalNabla0SFun 2 (LeviCivita (φ.metric t)) (metricRicci (φ.metric t)) p = 0 := by
  let χ := e ∘ φ.slice t
  let D := fun y => mfderiv (𝓡 φ.dim) Cyl χ y
  let g := φ.metric t
  let G := cylinderSliceMetric ⟨t, ht⟩
  obtain ⟨hdim, hχ, hinner⟩ := regularChart_round_slice_of_leftAccumulation φ t ht
    hacc e he p
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hdim, Euc]⟩
  have hg : localPullMetric G χ hχ = g := by
    ext y v w
    rw [localPullMetric_inner]
    exact hinner y v w
  let Z : C^∞⟮Cyl, RoundCylinder; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  let z : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯ := ⟨Prod.snd ∘ χ, contMDiff_snd.comp hχ.contMDiff⟩
  let W : ContMDiffSection (𝓡 φ.dim) (Euc φ.dim) ∞ (TangentSpace (𝓡 φ.dim) : φ.Carrier → _) :=
    ⟨gradFun g z, gradFun_contMDiff_total g z.contMDiff⟩
  have hW (y) (v : TangentSpace (𝓡 φ.dim) y) : g.inner y (W y) v = (D y v).2 := by
    rw [show g.inner y (W y) v = mvfderiv (𝓡 φ.dim) z y v from gradFun_metricDual_mvfderiv g z y v]
    change mvfderiv (𝓡 φ.dim) (Prod.snd ∘ χ) y v = _
    have hsnd : MDifferentiableAt Cyl 𝓘(ℝ) (Prod.snd : RoundCylinder → ℝ) (χ y) :=
      Z.contMDiff.mdifferentiableAt (by simp)
    apply (mvfderiv_comp_apply y hsnd
      (hχ.contMDiff.mdifferentiableAt (by simp)) v).trans
    rw [mvfderiv_real_eq_mfderiv, mfderiv_snd]
    rfl
  have hess (y) (v w : TangentSpace (𝓡 φ.dim) y) : hessFun g z y v w = 0 := by
    have hh := hessFun_localPull G χ hχ Z y v w
    rw [hg] at hh
    exact hh.trans (hessFun_height_cylinderMetric _ _ _ _)
  apply totalNabla_metric_minus_parallel_square g W (2 / (-4 * (t : ℝ)))
    (metricRicci g) (parallel_gradFun_of_hess_zero g z hess) _ p
  intro y v
  have hvec : vec2 (I := 𝓡 φ.dim) (v 0) (v 1) = v := by funext i; fin_cases i <;> rfl
  have hr : metricRicci g y v = ricciTensor g y (v 0) (v 1) :=
    (congrArg (metricRicciAt g y) hvec.symm).trans (metricRicciAt_apply_eq_ricciTensor g y _ _)
  have hx : ricciTensor g y (v 0) (v 1) =
      2 * BryantLaw.roundLinkMetric.inner (χ y).1 (D y (v 0)).1 (D y (v 1)).1 := by
    rw [← hg, ricciTensor_localPull]
    exact BryantLaw.ricci_shrinking_cylinder (show 0 < -4 * (t : ℝ) by linarith) (χ y) _ _
  rw [hr, hx, hW, hW, ← hinner, cylinderSliceMetric_inner]
  dsimp only [D, χ, BryantLaw.roundLinkMetric]
  field_simp [ne_of_lt ht]
  ring

/-- The measurable representative of a round seed has a common good time
set working for all spatial carrier charts and every spatial point. -/
theorem ae_parallelRicci_on_round_representative (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) :
    ∀ᵐ t : ℝ, t < 0 → ∀ (φ : V.flow.RegularChart) (_ht : t ∈ φ.times) (p : φ.Carrier),
      totalNabla0SFun 2 (LeviCivita (φ.metric t)) (metricRicci (φ.metric t)) p = 0 := by
  have hcommon : ∀ᵐ t : ℝ, t ∈ Q.times → t ∈ e.times := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => by simpa using h) e.null_left
  filter_upwards [hcommon] with t h
  intro hneg φ ht p
  obtain ⟨hQ, k, hk⟩ := hq ⟨t, hneg⟩
  let j : Q.flow.Slice ⟨t, hQ⟩ ≃ᵢ V.flow.Slice ⟨t, φ.times_subset ht⟩ := e.iso.slice ⟨t, h hQ⟩
  let θ := j.symm.toEquiv.trans k
  have hθ (x y : V.flow.Slice ⟨t, φ.times_subset ht⟩) :
      edist x y = cylinderSliceEDist ⟨t, hneg⟩ (θ x) (θ y) :=
    (j.symm.isometry x y).symm.trans (hk _ _)
  have hacc : IsLeftAccumulationTime V.times t := by
    intro ε hε
    have hvol := isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr (sub_lt_self t hε))
    obtain ⟨s, hs, hmem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
      (ae_restrict_of_ae hcommon)
    obtain ⟨hsQ, _, _⟩ := hq ⟨s, hs.2.trans hneg⟩
    exact ⟨s, e.subset_right (hmem hsQ), hs⟩
  exact regularChart_parallelRicci_of_round_slice φ ⟨t, ht⟩ hneg hacc θ hθ p

end BryantBlueprint
