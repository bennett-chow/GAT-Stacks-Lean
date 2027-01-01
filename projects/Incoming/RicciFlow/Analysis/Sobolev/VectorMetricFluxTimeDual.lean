/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFluxTimeL2
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

/-! # Actual time-L2 realization of the moving vector flux in the H1 dual -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma flux_time_dual {V A : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A]
    (B : A → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun a : A × (V × V) => B a.1 a.2.1 a.2.2))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ a v w, |B a v w| ≤ L * ‖v‖ * ‖w‖)
    (T : ℝ) (p : ℝ → A) (hp : Continuous p) (Y : timeL2 V T) :
    ∃! F : timeL2 (V →L[ℝ] ℝ) T,
      (F =ᵐ[timeMeasure T] fun r => B (p r) (Y r)) ∧ ‖F‖ ≤ L * ‖Y‖ := by
  let f := fun r => B (p r) (Y r)
  have hm (z : V) : AEStronglyMeasurable (fun r => f r z) (timeMeasure T) :=
    hc.comp_aestronglyMeasurable
      (hp.aestronglyMeasurable.prodMk
        ((Lp.aestronglyMeasurable Y).prodMk aestronglyMeasurable_const))
  have hr := dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable f hm
  have hf : AEStronglyMeasurable f (timeMeasure T) :=
    ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hr).congr
      (ae_of_all _ fun r => (InnerProductSpace.toDual ℝ V).apply_symm_apply (f r))
  have hbF (r : ℝ) : ‖f r‖ ≤ L * ‖Y r‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _))
    intro z
    simpa only [f, Real.norm_eq_abs] using hb (p r) (Y r) z
  have hmem : MemLp f 2 (timeMeasure T) :=
    (Lp.memLp Y).of_le_mul hf (ae_of_all _ hbF)
  let F := hmem.toLp f
  have hF : F =ᵐ[timeMeasure T] f := hmem.coeFn_toLp
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF] with r hr
    rw [hr]
    exact hbF r
  · intro F' hF'
    exact Lp.ext (hF'.1.trans hF.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


/-- The actual moving flux is one native time-L2 path in the full H1 continuous dual. -/
theorem exists_vectorMetricFamilyFlux_time_dual
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (hKR : 0 ≤ R)
    (T : ℝ) (p : ℝ → K) (hp : Continuous p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Y : timeL2 (TensorH1Compl q 1 0) T,
      ∃! F : timeL2 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
        (F =ᵐ[timeMeasure T] fun r => vectorMetricFamilyFlux q g hb hA hR (p r) (Y r)) ∧
        ‖F‖ ≤ L * ‖Y‖ := by
  obtain ⟨L, hL, hLb⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hc := (vectorMetricFamilyFlux_continuous q g hb hA hR hg hKD hKR).2.2
  refine ⟨L, hL, fun Y => ?_⟩
  exact flux_time_dual (vectorMetricFamilyFlux q g hb hA hR) hc
    (zero_le_one.trans hL) (fun t a b => (hLb t a b).2.2) T p hp Y

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
