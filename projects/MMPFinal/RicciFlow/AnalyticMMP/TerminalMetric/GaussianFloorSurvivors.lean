/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorCutoff
import RicciFlow.Geometry.Measure.CompactSupportSurvivors
import RicciFlow.Analysis.Integration.NegativePartProduct

/-!
# Actual cutoff survivors from a Gaussian floor residual budget

At a fixed weighted source, a strict residual budget below one selects
an actual compact cutoff field. Its already constructed whole-trajectory
survivor measure has positive retained mass, every-time marginal domination
and domination of every nonnegative measurable spacetime cost. No complete
uncut flow or arbitrary transport plan is supplied as a hypothesis.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩
/-- A strict floor-residual budget yields actual compact-field survivors with all marginals. -/
theorem exists_gaussian_floor_cutoff_survivors
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : C^∞⟮I, M; ℝ⟯) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : μ = (riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (he₁ : Integrable (fun x => mvfderiv I X x (v x) - 1) μ)
    (he₂ : Integrable (fun x => mvfderiv I Y x (v x)) μ)
    (he₃ : Integrable (fun x => weightedDivergence g m v x + X x / 2) μ)
    (hd : Integrable (weightedDivergence g m v) μ)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ) atTop (𝓝 0))
    {A ε L η : ℝ} (hv : ∀ x, g.inner x (v x) (v x) ≤ A ^ 2)
    (hε : 0 < ε) (hL : 0 ≤ L) (hηlt : η < 1)
    (hbudget : (∫ p : ℝ × M, |continuityResidual g m v
      (initiallyNormalizedFloorDensity μ
        (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε) p.1 p.2|
          ∂(volume.restrict (Set.Ioc 0 L)).prod μ) < η) :
    ∃ j : ℕ,
      let vj := multiplySmoothVectorField (χ j) v
      let hj := isCompact_tsupport_multiplySmoothVectorField (χ j) (hχc j) v
      let q := initiallyNormalizedFloorDensity μ
        (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε
      let plan := compactSupportSurvivorPlan g vj hj m q L
      IsFiniteMeasure plan ∧ 0 < plan.real Set.univ ∧
        1 - η ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 ∧
        (∀ s ∈ Set.Icc 0 L, Measure.map (fun c : C(ℝ, M) => c s) plan ≤
          μ.withDensity (fun x => ENNReal.ofReal (q s x))) ∧
        ∀ a : ℝ × M → ℝ≥0∞, Measurable a →
          (∫⁻ c, (∫⁻ s in Set.Ioc 0 L, a (s, c s)) ∂plan) ≤
            ∫⁻ s in Set.Ioc 0 L, ∫⁻ x, a (s, x)
              ∂μ.withDensity (fun x => ENNReal.ofReal (q s x)) := by
  subst μ
  let ν : Measure M := (riemannianVolumeMeasure I M g).withDensity
    (fun x => ENNReal.ofReal (m x))
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let w := fun s x => gaussianPlaneProfile a b s (X x, Y x)
  let q := initiallyNormalizedFloorDensity ν w ε
  have hτ : ∀ᵐ s ∂τ, s ∈ Set.Icc 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hcut := gaussian_floor_cutoff_residual_convergence
    g m v X Y ν τ isCompact_Icc hτ ha hb hca hcb han hbn he₁ he₂ he₃ hd
    χ hχc hχ0 hχ1 hlim he he0 hv hε
  obtain ⟨j, hjbudget⟩ := (hcut.2.2.eventually_lt_const hbudget).exists
  let vj := multiplySmoothVectorField (χ j) v
  have hj := isCompact_tsupport_multiplySmoothVectorField (χ j) (hχc j) v
  have hneg : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m vj q s x) 0) ∂ν) ≤
        ENNReal.ofReal η :=
    (lintegral_negativePart_prod_le_integral_abs (hcut.1 j).2).trans
      (ENNReal.ofReal_le_ofReal hjbudget.le)
  have hw := contMDiff_gaussianPlaneProfile_comp ha hb (X.contMDiff.prodMk_space Y.contMDiff)
  have hq := contMDiff_initiallyNormalizedFloorDensity (I := I) ν (w := w) hw ε
  have hwn : ∀ s x, 0 ≤ w s x := fun s x => gaussianPlaneProfile_nonneg han hbn s (X x, Y x)
  have hqpos := initiallyNormalizedFloorDensity_pos (μ := ν) hwn hε
  have hw0 : Integrable (w 0) ν := integrable_gaussianPlaneProfile_comp ha hb hca hcb
    (X.contMDiff.continuous.measurable.prodMk Y.contMDiff.continuous.measurable) 0
  let : IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (q 0 x))) :=
    isProbabilityMeasure_initiallyNormalizedFloorDensity hw0 (hwn 0) hε
  have hη : 0 ≤ η := (integral_nonneg fun _ => abs_nonneg _).trans hbudget.le
  have hp := compactSupportSurvivorPlan_bounds g vj hj hm hmpos hq hqpos hL hη hneg
  refine ⟨j, hp.1, (sub_pos.mpr hηlt).trans_le hp.2.1, hp.2.1, hp.2.2.1, hp.2.2.2, ?_⟩
  intro a ha
  exact compactSupportSurvivorPlan_action_le g vj hj hm hmpos hq hqpos hL hη hneg ha
end AnalyticMMP.TerminalMetric

