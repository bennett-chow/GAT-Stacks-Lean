/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.GeometricSurvivors
import RicciFlow.MeasureTheory.Measure.SurvivorMass

/-!
# The measure on whole geometric survivor trajectories

The explicit final killing weight reweights whole continuous paths. Its mass
loss is derived from the actual continuity residual, and its marginals at all
times in the closed forward interval are dominated by the prescribed densities.
The final compact-support specialization constructs the flow and path map.
All measures use canonical Borel structures.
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
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
open MeasureTheory
/-- Whole actual trajectories retain mass and have every forward marginal dominated. -/
theorem geometric_survivor_plan_bounds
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
    (γ : C(M, C(ℝ, M))) (hγ : ∀ x s, γ x s = Φ s x)
    [IsProbabilityMeasure (((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))).withDensity (fun x => ENNReal.ofReal (ρ 0 x)))]
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbudget : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m v ρ s x) 0)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) ≤
      ENNReal.ofReal ε) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let plan := Measure.map γ
      ((ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))).withDensity
        (fun x => ENNReal.ofReal (ODE.survivalWeight
          (fun s => max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)) L)))
    IsFiniteMeasure plan ∧ 1 - ε ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 ∧
      ∀ s ∈ Set.Icc 0 L, Measure.map (fun c : C(ℝ, M) => c s) plan ≤
        ν.withDensity (fun x => ENNReal.ofReal (ρ s x)) := by
  dsimp only
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let μ := ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))
  let k : M → ℝ → ℝ := fun x s =>
    max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)
  let w : ℝ → M → ℝ := fun s x => ODE.survivalWeight (k x) s
  have hn (s : ℝ) (x : M) : 0 ≤ k x s :=
    div_nonneg (le_max_right _ _) (hρpos s (Φ s x)).le
  have hkc (x : M) : Continuous (k x) := by
    have hc := continuous_continuityResidual_along_flow g v Φ hode hΦ hm hmpos hρ x
    have hρc := hρ.comp (contMDiff_fst.prodMk hΦ)
    have hd := hρc.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))
    exact (hc.neg.max continuous_const).div hd (fun s => ne_of_gt (hρpos s (Φ s x)))
  have hw := measurable_survivalWeight_geometric_flow g v Φ hode hΦ hm hmpos hρ
  have hwL := hw.comp (show Measurable (fun x : M => (L, x)) from
    measurable_const.prodMk measurable_id)
  change Measurable (w L) at hwL
  have hwn : 0 ≤ᵐ[μ] w L := Filter.Eventually.of_forall (fun x =>
    (ODE.survivalWeight_pos (k x) L).le)
  have hw1 : w L ≤ᵐ[μ] 1 := Filter.Eventually.of_forall (fun x =>
    ODE.survivalWeight_le_one hL (fun s _ => hn s x))
  have hloss : (∫⁻ x, ENNReal.ofReal (1 - w L x) ∂μ) ≤ ENNReal.ofReal ε :=
    (lintegral_geometric_survival_loss_le g v Φ hode hΦ hzero hm hmpos hρ hρpos hL).trans hbudget
  have hb := map_withDensity_real_univ_bounds_of_lintegral_loss
    γ.measurable hwL.aestronglyMeasurable hwn hw1 hε hloss
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  intro s hs
  have he : Measurable (fun c : C(ℝ, M) => c s) :=
    (continuous_eval_const s).measurable
  have heq : (fun c : C(ℝ, M) => c s) ∘ γ = Φ s := funext (fun x => hγ x s)
  have hd : Measure.map ((fun c : C(ℝ, M) => c s) ∘ γ)
      (μ.withDensity (fun x => ENNReal.ofReal (w s x))) ≤
      ν.withDensity (fun x => ENNReal.ofReal (ρ s x)) := by
    rw [heq]
    exact map_surviving_density_le_geometric_density g v Φ hode hΦ hzero hm hmpos hρ hρpos hs.1
  apply map_map_withDensity_le γ.measurable he _ hd
  exact Filter.Eventually.of_forall (fun x =>
    ENNReal.ofReal_le_ofReal (ODE.survivalWeight_antitone (hkc x) hs.2 (fun u _ => hn u x)))
end DifferentialGeometry.Integral.Measure

