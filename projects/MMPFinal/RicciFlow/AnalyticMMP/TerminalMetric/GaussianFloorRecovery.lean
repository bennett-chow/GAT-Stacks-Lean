/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorSurvivors
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorWeightedAction
import RicciFlow.Geometry.Measure.SurvivorRecovery

/-!
# Marked distance recovery from actual Gaussian floor budgets

A strict uncut residual budget, actual endpoint costs and finite real
action are joined through the same compact cutoff construction. Cutting
the field cannot increase its measuring-metric action, and all initial
probability, smoothness and negative-part budget interfaces are produced.
The canonical singular-flow producers of these budgets remain separate.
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
/-- Actual Gaussian floor budgets recover marked distance after a compact-field cutoff. -/
theorem dist_le_gaussian_floor_budgets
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
          ∂(volume.restrict (Set.Ioc 0 L)).prod μ) < η)
    (h : SmoothRiemannianMetric I M)
    {Z : Type*} [PseudoMetricSpace Z] (ι : M → Z)
    (hι : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) (p₀ p₁ : Z)
    {E₀ E₁ Q : ℝ} (hQ0 : 0 ≤ Q)
    (hcost : Integrable (fun x => h.inner x (v x) (v x)) μ)
    (hp₀ : Integrable (fun x => dist p₀ (ι x))
      (μ.withDensity (fun x => ENNReal.ofReal
        (initiallyNormalizedFloorDensity μ
          (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε 0 x))))
    (hp₁ : Integrable (fun x => dist (ι x) p₁)
      (μ.withDensity (fun x => ENNReal.ofReal
        (initiallyNormalizedFloorDensity μ
          (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε L x))))
    (hE₀ : (∫ x, dist p₀ (ι x) ∂μ.withDensity (fun x => ENNReal.ofReal
      (initiallyNormalizedFloorDensity μ
        (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε 0 x))) ≤ E₀)
    (hE₁ : (∫ x, dist (ι x) p₁ ∂μ.withDensity (fun x => ENNReal.ofReal
      (initiallyNormalizedFloorDensity μ
        (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε L x))) ≤ E₁)
    (hQ : (∫ s in (0 : ℝ)..L, ∫ x,
      initiallyNormalizedFloorDensity μ
        (fun s x => gaussianPlaneProfile a b s (X x, Y x)) ε s x *
          h.inner x (v x) (v x) ∂μ) ≤ Q) :
    dist p₀ p₁ ≤ (E₀ + E₁) / (1 - η) + Real.sqrt (L * Q / (1 - η)) := by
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
  have hQn : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x, ENNReal.ofReal (h.inner x (v x) (v x))
      ∂ν.withDensity (fun x => ENNReal.ofReal (q s x))) ≤ ENNReal.ofReal Q := by
    rw [gaussian_floor_lintegral_action_eq
      (X.contMDiff.continuous.measurable.prodMk Y.contMDiff.continuous.measurable)
      ha hb hca hcb han hbn hcost (fun x => metric_inner_self_nonneg h x (v x)) hε hL]
    exact ENNReal.ofReal_le_ofReal hQ
  have hQcut : (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (h.inner x (vj x) (vj x))
        ∂ν.withDensity (fun x => ENNReal.ofReal (q s x))) ≤ ENNReal.ofReal Q := by
    apply le_trans _ hQn
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal
      (metric_energy_multiplySmoothVectorField_le h (χ j) v x (hχ0 j x) (hχ1 j x))
  exact dist_le_geometric_survivor_budgets g vj hj hm hmpos hq hqpos hL hη hneg hηlt
    h ι hι p₀ p₁ hQ0 hp₀ hp₁ hE₀ hE₁ hQcut
end AnalyticMMP.TerminalMetric

