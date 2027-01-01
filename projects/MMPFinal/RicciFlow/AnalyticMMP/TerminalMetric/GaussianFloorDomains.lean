/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianSourceResidual
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianParameterDomains
import RicciFlow.Geometry.Operator.AffineContinuityResidual

/-!
# Actual Gaussian floor transport domains

Finite calibration and divergence L1 domains yield the actual floor
residual and flux domains. Compact translation sets supply a uniform
density bound, without properness or bounded coordinates.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Actual Gaussian floors have residual and flux L1 domains and a compact-time uniform bound. -/
theorem gaussian_floor_transport_domains
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : C^∞⟮I, M; ℝ⟯) (μ : Measure M) [IsProbabilityMeasure μ]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hK : IsCompact K) (hτ : ∀ᵐ s ∂τ, s ∈ K)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (he₁ : Integrable (fun x => mvfderiv I X x (v x) - 1) μ)
    (he₂ : Integrable (fun x => mvfderiv I Y x (v x)) μ)
    (he₃ : Integrable (fun x => weightedDivergence g m v x + X x / 2) μ)
    (hd : Integrable (weightedDivergence g m v) μ)
    {ε : ℝ} (hε : 0 < ε) :
    let q := initiallyNormalizedFloorDensity μ
      (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε
    Integrable (fun p : ℝ × M => continuityResidual g m v q p.1 p.2) (τ.prod μ) ∧
    Integrable (fun p : ℝ × M =>
      weightedDivergence g m (q p.1 • (v : (x : M) → TangentSpace I x)) p.2) (τ.prod μ) ∧
    ∃ W : ℝ, 0 ≤ W ∧ ∀ s ∈ K, ∀ x, |q s x| ≤ W := by
  let w := fun s x => gaussianPlaneProfile a b s (X x, Y x)
  let q := initiallyNormalizedFloorDensity μ w ε
  let c := (∫ x, w 0 x ∂μ) + ε
  have hc : 0 < c := add_pos_of_nonneg_of_pos
    (integral_nonneg fun x => gaussianPlaneProfile_nonneg han hbn 0 (X x, Y x)) hε
  have hw := contMDiff_gaussianPlaneProfile_comp ha hb (X.contMDiff.prodMk_space Y.contMDiff)
  obtain ⟨C, hC, hcoef⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    ha hb hca hcb hK
  have hprofile := gaussianProfile_residual_budget
    g m v X.contMDiff Y.contMDiff ha hb μ τ hτ hcoef he₁ he₂ he₃
  have hR : Integrable
      (fun p : ℝ × M => continuityResidual g m v q p.1 p.2) (τ.prod μ) := by
    change Integrable (fun p : ℝ × M =>
      continuityResidual g m v (fun s x => (w s x + ε) / c) p.1 p.2) (τ.prod μ)
    simp_rw [continuityResidual_add_div_const g m v (w := w) hw]
    exact (hprofile.1.add ((hd.comp_snd τ).const_mul ε)).div_const c
  have hdt0 : Integrable
      (fun p : ℝ × M => deriv (fun s => w s p.2) p.1) (τ.prod μ) := by
    have hi := integrable_gaussianPlaneProfile_mul_source_prod
      (contDiff_infty_iff_deriv.mp ha).2 hb hca.deriv hcb hK hτ
      (X.contMDiff.continuous.measurable.prodMk Y.contMDiff.continuous.measurable)
      (integrable_const (μ := μ) (1 : ℝ))
    convert hi.neg using 1
    funext p
    simp only [w, deriv_time_gaussianPlaneProfile (ha.differentiable (by simp)),
      Pi.neg_apply, mul_one]
  have hdt : Integrable
      (fun p : ℝ × M => deriv (fun s => q s p.2) p.1) (τ.prod μ) := by
    simpa only [q, initiallyNormalizedFloorDensity, deriv_div_const, deriv_add_const]
      using hdt0.div_const c
  have hflux := hR.sub hdt
  have hflux0 : Integrable (fun p : ℝ × M =>
      weightedDivergence g m (q p.1 • (v : (x : M) → TangentSpace I x)) p.2) (τ.prod μ) := by
    convert hflux using 1
    funext p
    simp only [Pi.sub_apply, continuityResidual, add_sub_cancel_left]
  refine ⟨hR, hflux0, (C + ε) / c, div_nonneg (add_nonneg hC hε.le) hc.le, ?_⟩
  intro s hs x
  change |(w s x + ε) / c| ≤ (C + ε) / c
  rw [abs_div, abs_of_pos hc]
  apply div_le_div_of_nonneg_right _ hc.le
  calc
    |w s x + ε| ≤ |w s x| + |ε| := abs_add_le _ _
    _ ≤ C + ε := by
      rw [abs_of_pos hε]
      exact add_le_add ((hcoef s hs (X x, Y x)).1) (le_refl ε)
end AnalyticMMP.TerminalMetric

