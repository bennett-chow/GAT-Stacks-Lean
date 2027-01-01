/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GeometricSurvivalMeasurability
import RicciFlow.Analysis.ODE.SurvivalLoss
import RicciFlow.Geometry.Flow.CompactSupportTrajectories

/-!
# Survivors of the actual continuity equation

Current surviving densities use the explicit exponential killing weight.
Their Eulerian domination is derived from geometric characteristic comparison
and the actual weighted Jacobian change-of-variables identity.
All manifold measures in this module use the canonical Borel structure.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open MeasureTheory
/-- The current surviving density is dominated by the prescribed actual geometric density. -/
theorem map_surviving_density_le_geometric_density
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hzero : Φ 0 = _root_.Diffeomorph.refl I M ∞)
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    {t : ℝ} (ht : 0 ≤ t) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    Measure.map (Φ t)
      ((ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))).withDensity
        (fun x => ENNReal.ofReal (ODE.survivalWeight
          (fun s => max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)) t))) ≤
      ν.withDensity (fun x => ENNReal.ofReal (ρ t x)) := by
  dsimp only
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let j : M → ℝ := fun x =>
    riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x * m (Φ t x) / m x
  let w : M → ℝ := fun x => ODE.survivalWeight
    (fun s => max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)) t
  have hρm (s : ℝ) : Measurable (fun x => ENNReal.ofReal (ρ s x)) := by
    have hi : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (s, x)) :=
      contMDiff_const.prodMk contMDiff_id
    have h := hρ.comp hi
    exact ENNReal.measurable_ofReal.comp h.continuous.measurable
  have hW := measurable_survivalWeight_geometric_flow g v Φ hode hΦ hm hmpos hρ
  have hWt := hW.comp (show Measurable (fun x : M => (t, x)) from
    measurable_const.prodMk measurable_id)
  have hw := ENNReal.measurable_ofReal.comp hWt
  have hj := ENNReal.measurable_ofReal.comp
    (weightedRiemannianJacobian_contMDiff g (Φ t) hm hmpos).continuous.measurable
  change Measurable (fun x => ENNReal.ofReal (w x)) at hw
  change Measurable (fun x => ENNReal.ofReal (j x)) at hj
  have hJac : Measure.map (Φ t) (ν.withDensity (fun x => ENNReal.ofReal (j x))) = ν :=
    map_weightedRiemannianJacobian_eq_measure g (Φ t) hm.continuous.measurable hmpos
  change Measure.map (Φ t) ((ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))).withDensity
    (fun x => ENNReal.ofReal (w x))) ≤ ν.withDensity (fun x => ENNReal.ofReal (ρ t x))
  rw [← withDensity_mul ν (hρm 0) hw]
  apply map_withDensity_le_of_jacobian (Φ t).continuous.measurable hj (hρm t) hJac
  apply Filter.Eventually.of_forall
  intro x
  change ENNReal.ofReal (ρ 0 x) * ENNReal.ofReal (w x) ≤
    ENNReal.ofReal (j x) * ENNReal.ofReal (ρ t (Φ t x))
  rw [← ENNReal.ofReal_mul (hρpos 0 x).le,
    ← ENNReal.ofReal_mul (weightedRiemannianJacobian_pos g (Φ t) hmpos x).le]
  apply ENNReal.ofReal_le_ofReal
  have h := killed_density_le_along_geometric_flow g v Φ hode hΦ hzero hm hmpos hρ hρpos ht x
  simpa only [j, w, mul_comm] using h
/-- Actual geometric survivors lose at most the spacetime negative residual mass. -/
theorem lintegral_geometric_survival_loss_le
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hzero : Φ 0 = _root_.Diffeomorph.refl I M ∞)
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    [SFinite (((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ 0 x)))]
    {t : ℝ} (ht : 0 ≤ t) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    (∫⁻ x, ENNReal.ofReal (1 - ODE.survivalWeight
      (fun s => max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)) t)
      ∂ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))) ≤
    ∫⁻ s in Set.Ioc 0 t, ∫⁻ x, ENNReal.ofReal (max (-continuityResidual g m v ρ s x) 0) ∂ν := by
  dsimp only
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let K : ℝ → M → ℝ := fun s x => max (-continuityResidual g m v ρ s x) 0 / ρ s x
  have hr := measurable_continuityResidual_along_flow g v Φ hode hΦ hm hmpos hρ
  have hρc := hρ.comp (contMDiff_fst.prodMk hΦ)
  have hk := (hr.neg.max (measurable_const (a := (0 : ℝ)))).div hρc.continuous.measurable
  have hρm (s : ℝ) : Measurable (ρ s) := by
    have hi : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (s, x)) :=
      contMDiff_const.prodMk contMDiff_id
    have h := hρ.comp hi
    exact h.continuous.measurable
  have hK (s : ℝ) : Measurable (K s) := by
    have hslice := hr.comp (show Measurable (fun x : M => (s, x)) from
      measurable_const.prodMk measurable_id)
    have hi := hslice.comp (Φ s).symm.continuous.measurable
    have hres : Measurable (continuityResidual g m v ρ s) := by
      convert hi using 1
      funext x
      simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]
    exact (hres.neg.max measurable_const).div (hρm s)
  have hkc (x : M) : Continuous (fun s => K s (Φ s x)) := by
    have hc := continuous_continuityResidual_along_flow g v Φ hode hΦ hm hmpos hρ x
    have hd := hρc.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))
    exact (hc.neg.max continuous_const).div hd (fun s => ne_of_gt (hρpos s (Φ s x)))
  have hKn : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ K s x :=
    fun s _ x => div_nonneg (le_max_right _ _) (hρpos s x).le
  have hl := ODE.lintegral_survival_loss_le_of_current_marginals
    (ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x)))
    (fun s => ν.withDensity (fun x => ENNReal.ofReal (ρ s x))) (fun s => Φ s) K
    (fun s => (Φ s).continuous.measurable) hK hk hkc ht hKn
    (fun s hs => map_surviving_density_le_geometric_density
      g v Φ hode hΦ hzero hm hmpos hρ hρpos hs.1)
  refine hl.trans_eq ?_
  apply lintegral_congr
  intro s
  have hρe : Measurable (fun x => ENNReal.ofReal (ρ s x)) :=
    ENNReal.measurable_ofReal.comp (hρm s)
  have hKe : Measurable (fun x => ENNReal.ofReal (K s x)) :=
    ENNReal.measurable_ofReal.comp (hK s)
  rw [lintegral_withDensity_eq_lintegral_mul ν hρe hKe]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (ρ s x) * ENNReal.ofReal (K s x) = _
  rw [← ENNReal.ofReal_mul (hρpos s x).le]
  congr 1
  dsimp only [K]
  exact mul_div_cancel₀ _ (ne_of_gt (hρpos s x))
end DifferentialGeometry.Integral.Measure

