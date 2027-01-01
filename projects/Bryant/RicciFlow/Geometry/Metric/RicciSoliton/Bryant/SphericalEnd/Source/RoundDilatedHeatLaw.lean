/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundParabolicDilation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticForwardLaws

/-! # Dilation of the actual conditional heat laws of any measured round presentation -/
noncomputable section
open Set Filter Function MeasureTheory Manifold Bamler
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
universe u v
private abbrev PC := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev sm (φ : RoundCylinder → ℝ) := ContMDiff PC 𝓘(ℝ,ℝ) ∞ φ
/-- The round time after a parabolic dilation by the positive length factor. -/
abbrev dilatedRoundTime (c : ℝ) (hc : 0 < c) (t : Iio (0 : ℝ)) : Iio (0 : ℝ) :=
  ⟨c^2*t,mul_neg_of_pos_of_neg (sq_pos_of_pos hc) t.2⟩

private theorem solution_dilate {c a b : ℝ} (hc : 0 < c) (hb : b < 0)
    {φ : RoundCylinder → ℝ} {w : ℝ → RoundCylinder → ℝ}
    (hw : HeatSolutionOn sm cylinderHeatOperator (c ^ 2 * a) (c ^ 2 * b) φ w) :
    HeatSolutionOn sm cylinderHeatOperator a b (φ ∘ roundAxisDilation c hc)
      (fun r => w (c^2*r) ∘ roundAxisDilation c hc) := by
  let ψ := roundAxisDilation c hc
  have hmaps : MapsTo (fun r : ℝ => c^2*r) (Icc a b) (Icc (c ^ 2 * a) (c ^ 2 * b)) :=
    fun _ hr => ⟨mul_le_mul_of_nonneg_left hr.1 (sq_nonneg c),
      mul_le_mul_of_nonneg_left hr.2 (sq_nonneg c)⟩
  refine ⟨hw.1.comp ((continuous_const.mul continuous_fst).prodMk
    (ψ.continuous.comp continuous_snd)).continuousOn (fun z hz => ⟨hmaps hz.1,mem_univ _⟩),
    fun y => hw.2.1 (ψ y),?_⟩
  intro r hr
  have hr' : c^2*r ∈ Ioc (c ^ 2 * a) (c ^ 2 * b) :=
    ⟨mul_lt_mul_of_pos_left hr.1 (sq_pos_of_pos hc),mul_le_mul_of_nonneg_left hr.2 (sq_nonneg c)⟩
  obtain ⟨hs,hD⟩ := hw.2.2 _ hr'
  refine ⟨hs.comp ψ.contMDiff, fun x => ?_⟩
  have hd : HasDerivAt (fun t : ℝ => c^2*t) (c^2) r := by
    simpa using (hasDerivAt_id r).const_mul (c^2)
  have hh := (hD (ψ x)).comp r hd.hasDerivWithinAt hmaps
  exact hh.congr_deriv ((mul_comm ..).trans (roundAxisDilation_heatOperator hc
    (hr.2.trans_lt hb) _ hs x).symm)

variable {F : MetricFlow.{u} (Iio (0 : ℝ))} {G : MetricFlow.{v} (Iio (0 : ℝ))}
  {e : SliceCoordinates RoundCylinder F} {e' : SliceCoordinates RoundCylinder G}
  (h : IsGeometricPresentation e cylinderSliceEDist sm cylinderHeatOperator)
  (h' : IsGeometricPresentation e' cylinderSliceEDist sm cylinderHeatOperator)

include h h'

private theorem evolution_dilate_le {c : ℝ} (hc : 0 < c) {s t : Iio (0 : ℝ)} (hst : s < t)
    (φ : RoundCylinder → ℝ) (hφ : sm φ) (hK : HasCompactSupport φ) (hp : ∀ x, 0 ≤ φ x)
    (x : RoundCylinder) :
    kernelEvolutionIn e s (φ ∘ roundAxisDilation c hc) t x ≤
      kernelEvolutionIn e' (dilatedRoundTime c hc s) φ (c^2*t) (roundAxisDilation c hc x) := by
  let ψ := roundAxisDilation c hc
  let s' := dilatedRoundTime c hc s
  let t' := dilatedRoundTime c hc t
  have hst' : s' < t' := mul_lt_mul_of_pos_left (show (s : ℝ) < t from hst) (sq_pos_of_pos hc)
  have hw := h'.solves s' t' hst' (fun z hz => hz.2.trans_lt t'.2) φ hφ hK hp
  exact h.minimal s t hst (fun z hz => hz.2.trans_lt t.2) _ (hφ.comp ψ.contMDiff)
    (hK.comp_homeomorph ψ.toHomeomorph) (fun z => hp _) _ (solution_dilate hc t.2 hw)
    (fun r _ y => kernelEvolutionIn_nonneg e' s' hp _ (ψ y)) t ⟨hst.le,le_rfl⟩ x

/-- The minimal heat evolution commutes with parabolic dilation, even when the two
round geometric presentations come from different metric flow pairs. -/
theorem round_evolution_dilate_eq {c : ℝ} (hc : 0 < c) {s t : Iio (0 : ℝ)} (hst : s < t)
    (φ : RoundCylinder → ℝ) (hφ : sm φ) (hK : HasCompactSupport φ) (hp : ∀ x, 0 ≤ φ x)
    (x : RoundCylinder) :
    kernelEvolutionIn e s (φ ∘ roundAxisDilation c hc) t x =
      kernelEvolutionIn e' (dilatedRoundTime c hc s) φ (c^2*t) (roundAxisDilation c hc x) := by
  apply le_antisymm (evolution_dilate_le h h' hc hst φ hφ hK hp x)
  let ψ := roundAxisDilation c hc
  let ψ' := roundAxisDilation c⁻¹ (inv_pos.mpr hc)
  have hst' : dilatedRoundTime c hc s < dilatedRoundTime c hc t :=
    mul_lt_mul_of_pos_left (show (s : ℝ) < t from hst) (sq_pos_of_pos hc)
  have hr := evolution_dilate_le h' h (inv_pos.mpr hc) hst' (φ ∘ ψ) (hφ.comp ψ.contMDiff)
    (hK.comp_homeomorph ψ.toHomeomorph) (fun z => hp _) (ψ x)
  have hinv (z : RoundCylinder) : ψ (ψ' z) = z := by
    rw [roundAxisDilation_apply,roundAxisDilation_apply]
    simp [mul_inv_cancel_left₀ hc.ne']
  have hfun : (φ ∘ ψ) ∘ ψ' = φ := funext fun z => congrArg φ (hinv z)
  have htime (r : ℝ) : (c⁻¹)^2*(c^2*r) = r := by field_simp
  have hs' : dilatedRoundTime c⁻¹ (inv_pos.mpr hc) (dilatedRoundTime c hc s) = s :=
    Subtype.ext (htime s)
  change kernelEvolutionIn e' _ ((φ ∘ ψ) ∘ ψ') (c^2*t) (ψ x) ≤
    kernelEvolutionIn e _ (φ ∘ ψ) ((c⁻¹)^2*(c^2*t)) (ψ' (ψ x)) at hr
  rwa [hfun,hs',htime,roundAxisDilation_inv_apply hc] at hr

/-- Every conditional probability, including its spatial choice of later pole,
has the cylinder's parabolic covariance. -/
theorem round_transition_dilate {c : ℝ} (hc : 0 < c) {s t : Iio (0 : ℝ)} (hst : s < t)
    (x : RoundCylinder) :
    (transitionProbabilityIn e s t hst.le x).map (roundAxisDilation c hc) =
      transitionProbabilityIn e' (dilatedRoundTime c hc s) (dilatedRoundTime c hc t)
        (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst.le) (sq_nonneg c))
        (roundAxisDilation c hc x) := by
  let ψ := roundAxisDilation c hc
  let μ := (transitionProbabilityIn e s t hst.le x).map ψ
  let ν := transitionProbabilityIn e' (dilatedRoundTime c hc s) (dilatedRoundTime c hc t)
    (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst.le) (sq_nonneg c)) (ψ x)
  have hh : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply tendsto_probabilityMeasure_of_contMDiff_tests PC
    intro φ hφ hK hp
    apply tendsto_const_nhds.congr
    intro _
    change (∫ y, φ y ∂(ν : Measure RoundCylinder)) = ∫ y, φ y ∂(μ : Measure RoundCylinder)
    dsimp only [μ,ν,ProbabilityMeasure.toMeasure_map]
    rw [integral_map ψ.continuous.aemeasurable hφ.continuous.aestronglyMeasurable]
    exact (integral_transitionProbabilityIn _ _ _ _ _ hφ.continuous).trans
      ((round_evolution_dilate_eq h h' hc hst φ hφ hK hp x).symm.trans
        (integral_transitionProbabilityIn _ _ _ _ _ (hφ.continuous.comp ψ.continuous)).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hh

end BryantBlueprint.SphericalEnd
