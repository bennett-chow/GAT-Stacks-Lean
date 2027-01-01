/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.TerminalCoreSobolev
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Operator.Restriction

/-!
# Original open restriction and fixed-cutoff metric limits

The native open-subtype metric and its physical measure retain the actual
ambient energy. Compact C0 convergence then passes a fixed-cutoff bound.
-/
noncomputable section
open Set Filter Manifold MeasureTheory Bundle
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure Geometry.Operator CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Original restricted physical energy is integrable, exactly the ambient
set integral, and bounded by the whole ambient energy. -/
theorem integral_grad_energy_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hi : Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
      (riemannianVolumeMeasure I M g)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    And (Integrable (fun x : U => (g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      (gradFun (g.restrictOpen U) (fun y : U => u y) x))
      (riemannianVolumeMeasure I U (g.restrictOpen U)))
    (And ((∫ x : U, (g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x in (U : Set M), g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g)
    ((∫ x : U, (g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
      ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let e : M → ℝ := fun x => g.inner x (gradFun g u x) (gradFun g u x)
  have he (x : U) : (g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => u y) x)
      (gradFun (g.restrictOpen U) (fun y : U => u y) x) = e x := by
    have hd := gradFun_restrictOpen g U u x
      (hu.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hd
    change g.inner (x : M) _ _ = _
    rw [hd]
  have hv : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  have hiU : Integrable (fun x : U => e x)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
    apply (hv.integrable_map_iff (g := e)
      (μ := riemannianVolumeMeasure I U (g.restrictOpen U))).mp
    rw [map_riemannianVolumeMeasure_restrictOpen g U]
    exact hi.restrict
  have hiEq : (∫ x : U, e x ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
      ∫ x in (U : Set M), e x ∂riemannianVolumeMeasure I M g := by
    rw [← map_riemannianVolumeMeasure_restrictOpen g U, hv.integral_map]
  simp_rw [he]
  exact ⟨hiU, hiEq, hiEq.le.trans
    (setIntegral_le_integral hi (Eventually.of_forall fun x => metric_inner_self_nonneg g x _))⟩

/-- The cutoff is kept fixed while the original restricted metrics converge.
Both integrability and the ambient uniform energy bound survive the limit. -/
theorem fixed_cutoff_energy_limit_le
    (g : ℕ → SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (g₀ gRef : SmoothRiemannianMetric I U)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (huc : HasCompactSupport (fun x : U => u x))
    (hg : MetricCPConvergenceOn (tsupport (fun x : U => u x)) 0
      (fun j => (g j).restrictOpen U) g₀ gRef)
    (hi : ∀ j, Integrable (fun x => (g j).inner x (gradFun (g j) u x)
      (gradFun (g j) u x)) (riemannianVolumeMeasure I M (g j)))
    {C : ℝ} (hb : ∀ j, (∫ x, (g j).inner x (gradFun (g j) u x)
      (gradFun (g j) u x) ∂riemannianVolumeMeasure I M (g j)) ≤ C) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    And (Integrable (fun x : U => g₀.inner x (gradFun g₀ (fun y : U => u y) x)
      (gradFun g₀ (fun y : U => u y) x)) (riemannianVolumeMeasure I U g₀))
    ((∫ x : U, g₀.inner x (gradFun g₀ (fun y : U => u y) x)
      (gradFun g₀ (fun y : U => u y) x) ∂riemannianVolumeMeasure I U g₀) ≤ C) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have huU : ContMDiff I 𝓘(ℝ) ∞ (fun x : U => u x) := hu.comp contMDiff_subtype_val
  let e : U → ℝ := fun x => g₀.inner x (gradFun g₀ (fun y : U => u y) x)
    (gradFun g₀ (fun y : U => u y) x)
  have hec : Continuous e := TangentBundle.continuous_g_inner_of_smooth_sections g₀
    (gradG g₀ ⟨_, huU⟩) (gradG g₀ ⟨_, huU⟩)
  have hes : HasCompactSupport e := HasCompactSupport.of_support_subset_isCompact huc (by
    intro x hx
    by_contra hn
    have hz : gradFun g₀ (fun y : U => u y) x = 0 := by
      by_contra hv
      exact hn (support_gradFun_subset g₀ (fun y : U => u y) hv)
    apply hx
    dsimp only [e]
    rw [hz]
    simp only [map_zero])
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  refine ⟨hec.integrable_of_hasCompactSupport hes, ?_⟩
  apply le_of_tendsto (tendsto_integral_grad_energy_of_compact_c0
    (fun j => (g j).restrictOpen U) g₀ gRef huU huc hg)
  exact Eventually.of_forall fun j =>
    (integral_grad_energy_restrictOpen (g j) U hu (hi j)).2.2.trans (hb j)

end DifferentialGeometry.Geometry.Measure
