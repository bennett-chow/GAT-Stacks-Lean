/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.OuterSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ProductLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RicciFormLimit

/-! # Rapid decay modulo Ricci on a four-dimensional spherical soliton end

The two-level argument of Zhao--Zhu, Theorem 4.3, and Law, Proposition 3.5,
uses Brendle's estimate on an actual smooth cylinder limit of the normalized sequence.
-/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

private theorem unit_slice_image (θ : RoundLink) (hθ : (θ : Cart) ≠ 0) :
    logPolarCylinderDiffeomorph (θ,0) = (⟨(θ : Cart),hθ⟩ : puncturedBlowdown) := by
  apply Subtype.ext
  change (logPolarCylinderDiffeomorph (θ,0) : Cart) = (θ : Cart)
  rw [logPolarCylinderDiffeomorph_apply, Real.exp_zero, one_smul]

private theorem normalMovingRicci_slice_limit (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hp : ∀ i, 0 < R i)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (θ : RoundLink) :
    Tendsto (fun q : ℕ × RoundLink => normalMovingForm C (R q.1) 1 t (metricRicci g) q.2)
      (atTop ×ˢ 𝓝 θ) (𝓝 (polarCylinderRicciForm t ht.2 (logPolarCylinderDiffeomorph (θ,0)))) := by
  have hy : (θ : Cart) ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere θ).trans_ne one_ne_zero)
  have he := unit_slice_image θ hy
  have h := normalMovingRicci_tendsto C hs hc hrd ha hscalar hR hp (Y := (θ : Cart)) ht hy
  have h' := h.comp (tendsto_unit_slice_map t θ)
  rw [he]
  exact h'

/-- The geometric two-level comparison follows from the original end estimates for
every symmetric stationary tensor. -/
theorem stable_tensor_outer_comparison [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit)
    (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (H : Two) (hH : SteadyStabilityEquation g (-f) H)
    (hsym : ∀ x v w, H x (vec2 (I := I₄) v w) = H x (vec2 (I := I₄) w v)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ a : ℝ in atTop, HasOuterCylinderComparison C H n a := by
  filter_upwards [eventually_level_annular_max C hs hc H hH] with n hn
  filter_upwards [hn,eventually_gt_atTop C.start] with a hmax ha₀
  obtain ⟨τ,hτ,hτ',hgain⟩ := exists_comparison_ratio (roundEstimateConstant * (2 : ℝ)^n)
  let D := roundEstimateConstant * (2 : ℝ)^n * τ ^ (-1/4 : ℝ) + 1
  refine ⟨τ,D,hτ,by linarith,hgain,?_⟩
  let c r := bestCoefficient (onLevel C H r) (onLevel C (metricRicci g) r)
  let d r := modeError (onLevel C H r) (onLevel C (metricRicci g) r)
  let E r := a^n * ‖onLevel C H a - c r • onLevel C (metricRicci g) a‖ < r^n * d r
  change ∀ᶠ r in atTop, E r → d (τ*r) ≤ D * d r
  apply eventually_imp_of_escaping_sequences a E _
  intro R hR hRa hout
  let m i := (R i * d (R i))⁻¹
  let A i := correctedStrain g H (c (R i))
  have hA i : SteadyStabilityEquation g (-f) (A i) := steadyStabilityEquation_correctedStrain
    hs.soliton hH (c (R i))
  have hp (i : ℕ) : 0 < R i := (C.start_pos.trans ha₀).trans_le (hRa i)
  have hstrip : NormalizedStripBounds atTop g f R m A :=
    normalizedStripBounds_of_outer_dominance C H n ha₀ hmax hR (.of_forall hout)
  obtain ⟨φ,U,hφ,hsm,hv,hj⟩ := exists_normalMovingForm_smooth_limit C hs hc hrd ha hscalar
    hR hp hA hstrip
  let S := R ∘ φ
  have hR' : Tendsto S atTop atTop := hR.comp hφ.tendsto_atTop
  have hg : PolarJointJets (fun i => polarGramModel C (S i)) polarCylinderMetricForm :=
    polarGramModel_spatial_jet_limit C hs hc hrd ha hscalar hR' (fun i => hp (φ i))
  have hT : 1 - τ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨hsol,hcon,hax⟩ := normalLimit_solves_product C hs.soliton (m := m ∘ φ) (A := A ∘ φ) hR'
    (fun i => hA (φ i)) (fun i => correctedStrain_symmetric g H _ hsym) hsm hg
    (fun k => (hj k).2) hv (by norm_num : (0 : ℝ) < 1/2) hT.2
  have hric := normalMovingRicci_slice_limit C hs hc hrd ha hscalar (R := S) hR'
    (fun i => hp (φ i)) hT
  have h := level_improvement_on_convergent_subsequence C H hrd hscalar n ha₀ hmax hR'
    (fun i => hRa (φ i)) (fun i => hout (φ i)) hτ hτ' U hsm hv hric hsol hcon hax
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨φ i,hi⟩

/-- A single constant multiple of the Ricci tensor removes the slow mode at every
polynomial order. The input decay of the symmetric stationary tensor is only a half power. -/
theorem stable_tensor_rapid_decay_modulo_ricci [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit)
    (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (H : Two) (hH : SteadyStabilityEquation g (-f) H)
    (hsym : ∀ x v w, H x (vec2 (I := I₄) v w) = H x (vec2 (I := I₄) w v))
    {B : ℝ} (hB : 0 ≤ B) (hdec : ∀ᶠ x in comap (norm : Cart → ℝ) atTop,
      √(normSq0S g (C.chart x) 2 (H (C.chart x))) ≤ B * ‖x‖ ^ (-(1 / 2 : ℝ))) :
    ∃ c : ℝ, ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k *
      normSq0S g (C.chart x) 2 ((correctedStrain g H c) (C.chart x)))
      (comap (norm : Cart → ℝ) atTop) (𝓝 0) :=
  exists_rapid_correction_of_cylinder_comparison C hs hc hscalar H hH hB hdec
    (stable_tensor_outer_comparison C hs hc hrd ha hscalar H hH hsym)

end BryantLaw
