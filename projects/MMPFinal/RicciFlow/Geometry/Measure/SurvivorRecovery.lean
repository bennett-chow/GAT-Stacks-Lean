/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GeometricSurvivorSource

/-!
# Geometric recovery from residual, endpoint and action budgets

One theorem joins actual geometric survivors, their actual retained mass,
their every-time domination, and actual Riemannian trajectory averaging.
The output has the explicit positive denominator one minus residual loss.
The supplied budgets and source density must still be produced in a
singular-flow application; no such production is encoded as an assumption
equivalent to the final terminal/incoming metric equality.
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
  [T2Space M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
open MeasureTheory
variable [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Riemannian
/-- Recover distance from actual survivors and prescribed residual, endpoint and action budgets. -/
theorem dist_le_geometric_survivor_budgets
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    [IsProbabilityMeasure (((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ 0 x)))]
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbudget : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m v ρ s x) 0)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) ≤
      ENNReal.ofReal ε)
    (hεlt : ε < 1) (h : SmoothRiemannianMetric I M)
    {Z : Type*} [PseudoMetricSpace Z] (ι : M → Z)
    (hι : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) (p q : Z)
    {E₀ E₁ A : ℝ} (hA : 0 ≤ A)
    (hp : Integrable (fun x => dist p (ι x))
      (((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ 0 x))))
    (hq : Integrable (fun x => dist (ι x) q)
      (((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ L x))))
    (hE₀ : (∫ x, dist p (ι x)
      ∂(((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ 0 x)))) ≤ E₀)
    (hE₁ : (∫ x, dist (ι x) q
      ∂(((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ L x)))) ≤ E₁)
    (hbudgetA : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x, ENNReal.ofReal (h.inner x (v x) (v x))
      ∂((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal (ρ s x))) ≤ ENNReal.ofReal A) :
    dist p q ≤ (E₀ + E₁) / (1 - ε) + Real.sqrt (L * A / (1 - ε)) := by
  let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
  let μ := compactSupportSurvivorSource g v hsupp m ρ L
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hb := compactSupportSurvivorSource_bounds g v hsupp hm hmpos hρ hρpos hL hε hbudget
  let : IsFiniteMeasure μ := hb.1
  have hden : 0 < 1 - ε := sub_pos.mpr hεlt
  have hmass : 0 < μ.real Set.univ := hden.trans_le hb.2.1
  have hdom₀ := hb.2.2.2 0 ⟨le_rfl, hL⟩
  simp only [_root_.Diffeomorph.compactSupportTrajectories_initial] at hdom₀
  change Measure.map id μ ≤ ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x)) at hdom₀
  rw [Measure.map_id] at hdom₀
  have hdomL := hb.2.2.2 L ⟨hL, le_rfl⟩
  have he : Measurable (fun x => γ x L) :=
    ((continuous_eval_const L).comp γ.continuous).measurable
  have hpμ := hp.mono_measure hdom₀
  have hqμ := integrable_comp_of_map_le he.aemeasurable hdomL hq
  have hc₀ : (∫ x, dist p (ι x) ∂μ) ≤ E₀ :=
    (integral_mono_measure hdom₀ (Filter.Eventually.of_forall (fun _ => dist_nonneg)) hp).trans hE₀
  have hc₁ : (∫ x, dist (ι (γ x L)) q ∂μ) ≤ E₁ :=
    (integral_comp_le_of_map_le he.aemeasurable hdomL hq
      (Filter.Eventually.of_forall (fun _ => dist_nonneg))).trans hE₁
  have hact := compactSupportSurvivorSource_action_le
    g v hsupp hm hmpos hρ hρpos hL hε hbudget h
  have hactBound := (ENNReal.ofReal_le_ofReal_iff hA).mp (hact.trans hbudgetA)
  have hd := dist_le_endpoint_cost_add_sqrt_compactSupport_action
    h v hsupp ι hι μ hmass hL p q hpμ hqμ
  have hE₀n : 0 ≤ E₀ := (integral_nonneg (fun _ => dist_nonneg)).trans hE₀
  have hE₁n : 0 ≤ E₁ := (integral_nonneg (fun _ => dist_nonneg)).trans hE₁
  calc
    dist p q ≤
        ((∫ x, dist p (ι x) ∂μ) + (∫ x, dist (ι (γ x L)) q ∂μ)) / μ.real Set.univ +
        Real.sqrt (L * (∫ x, (∫ s in (0 : ℝ)..L,
          h.inner (γ x s) (v (γ x s)) (v (γ x s))) ∂μ) / μ.real Set.univ) := hd
    _ ≤ (E₀ + E₁) / μ.real Set.univ + Real.sqrt (L * A / μ.real Set.univ) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (add_le_add hc₀ hc₁) hmass.le
      · exact Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hactBound hL) hmass.le)
    _ ≤ _ := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (add_nonneg hE₀n hE₁n) hden hb.2.1
      · exact Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left (mul_nonneg hL hA) hden hb.2.1)
end DifferentialGeometry.Integral.Measure

