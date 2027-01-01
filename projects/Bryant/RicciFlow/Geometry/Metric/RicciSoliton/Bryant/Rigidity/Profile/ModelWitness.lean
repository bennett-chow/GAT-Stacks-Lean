/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ReferenceMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Reconstruction.Matched

/-! # The concrete reference used in the four-dimensional rigidity theorem

The reference, the conformal flattening and the inverse mass coordinate are built from
the same two functions in the classical radial-model witness.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
namespace BryantBlueprint.BryantModel

variable (m : BryantModel)
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => DifferentialGeometry.euclideanMetric (E := Euc 4)

/-- Hamilton's constant for the actual metric equals its normalized scalar at the fixed tip. -/
theorem hamilton (x : Euc 4) : metricScalarAt m.metric x +
    m.metric.inner x (gradFun m.metric m.potential x) (gradFun m.metric m.potential x) = 1 := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant m.steady
  have hp (p : Euc 4) : metricScalarAt m.metric p +
      m.metric.inner p (gradFun m.metric m.potential p) (gradFun m.metric m.potential p) = C := by
    have hh := hC p
    change metricScalarAt m.metric p + m.metric.inner p
      (gradFun m.metric (fun y => -m.potential y) p) (gradFun m.metric (fun y => -m.potential y) p)
      - 0 * _ = C at hh
    simpa only [Connection.gradFun_neg m.metric (m.potential.contMDiff.mdifferentiable (by simp) p),
      map_neg, neg_apply, neg_neg, zero_mul, sub_zero] using hh
  have hz := hp 0
  have hg : gradFun m.metric m.potential 0 = 0 :=
    gradFun_radialOriginPotential_zero m.metric m.V m.smoothV
  rw [m.tip_scalar, hg, map_zero] at hz
  simpa using (hp x).trans hz.symm

/-- The normalized model is proper and noncollapsed at the tip and its metric is complete. -/
theorem normalized : NormalizedSmoothSoliton m.metric m.potential := by
  refine ⟨inferInstance, inferInstance, radialOriginMetric_complete .., m.steady, ?_, ?_, ?_, ?_⟩
  · apply isProperMap_iff_tendsto_cocompact.mpr
    exact ⟨m.potential.contMDiff.continuous,
      ((m.radial.potential_atTop.comp tendsto_norm_cocompact_atTop).mono_right atTop_le_cocompact)⟩
  · intro x
    change 0 ≤ m.radialPotential ‖x‖
    rcases (norm_nonneg x).eq_or_lt with hx | hx
    · rw [← hx]
      exact m.radial.potential_tip.ge
    · exact (m.radial.potential_pos hx).le
  · exact ⟨0, by simpa [potential, radialOriginPotential_apply] using m.radial.potential_tip⟩
  · intro x
    refine ⟨?_, m.hamilton x⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [m.tip_scalar]
      norm_num
    · have hpos := (m.radial.scalar_range (norm_pos_iff.mpr hx)).1
      have hg := SmoothModelProfiles.radial_gradient_norm m.smoothA m.unitA m.positiveA m.smoothV x
      change m.metric.inner x (gradFun m.metric m.potential x) (gradFun m.metric m.potential x) = _
        at hg
      change 0 < 1 - deriv m.radialPotential ‖x‖ ^ 2 at hpos
      rw [RadialModel.radial_slope_squared m.smoothV (fun _ => rfl)] at hpos
      linarith only [hpos, hg, m.hamilton x]

/-- The smooth scalar and the logarithm of the conformal factor in positive potential. -/
def profiles := m.radial.smoothModelProfiles m.smoothA m.positiveA m.smoothV (fun _ => rfl)

/-- The reference chart has the actual metric and actual potential of the global model. -/
def polar : PolarData m.metric m.potential :=
  m.profiles.polarData m.radial m.smoothA m.unitA m.positiveA m.smoothV (fun _ => rfl)
    (fun _ _ => rfl) m.normalized

/-- The normalized reference profiles solve the scalar equation and supply unique tracking. -/
theorem reference : ReferenceScalar m.polar.scalar :=
  m.radial.referenceScalar (fun r hr => m.profiles.scalar_value r hr.le)

/-- The radial model alone discharges the scalar tracking contract including its phase limit. -/
theorem tracking : ScalarTracking m.polar.scalar := m.reference.scalarTracking

/-- Given the positive-mass isometry for the actual shifted conformal metric, all model-side
hypotheses of the final potential-preserving identification are discharged. -/
theorem identifies_of_euclidean_pullback {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (hs : NormalizedSmoothSoliton g f)
    {c : ℝ} (hm : HasMatchedEnd g f m.polar.scalar m.polar.radius c)
    (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4) (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => m.profiles.logFactor (f p + c))
        ((m.profiles.logFactor_smooth.comp (contDiff_id.add contDiff_const)).contMDiff.comp
          f.contMDiff)) : Identifies g f m.metric m.potential := by
  obtain ⟨hD, hr⟩ := m.profiles.model_pullback (E := Euc 4) m.radial m.smoothA m.unitA m.positiveA
    m.smoothV (fun _ => rfl) (fun _ _ => rfl)
  exact hm.identifies_of_flattening m.polar hs m.normalized m.reference m.profiles.scalar_smooth
    (m.profiles.tip_scalar m.radial) (m.profiles.tip_scalar_deriv m.radial)
    m.profiles.logFactor_smooth (by simp [RadialModel.flatRadius])
    (m.radial.flatRadius_strictMono m.smoothA m.unitA m.positiveA m.profiles)
    (m.radial.flatRadius_continuous m.smoothA m.positiveA)
    ((m.radial.flatRadius_smooth m.smoothA m.positiveA).of_le (by simp))
    (fun _ hz => m.profiles.flatRadius_derivative m.radial m.smoothA m.unitA m.positiveA hz)
    _ hD hr E hE

end BryantBlueprint.BryantModel
