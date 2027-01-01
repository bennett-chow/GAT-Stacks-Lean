/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux

/-! # Native time-L2 realization of the moving vector flux -/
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
private lemma flux_time_L2 {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A]
    (B : A → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun a : A × (V × V) => B a.1 a.2.1 a.2.2))
    {L : ℝ} (hb : ∀ a v w, |B a v w| ≤ L * ‖v‖ * ‖w‖)
    (T : ℝ) (p : ℝ → A) (hp : Continuous p) (Y : timeL2 V T) (z : V) :
    ∃! f : timeL2 ℝ T,
      (f =ᵐ[timeMeasure T] fun r => B (p r) (Y r) z) ∧ ‖f‖ ≤ L * ‖z‖ * ‖Y‖ := by
  let f := fun r => B (p r) (Y r) z
  have hm : AEStronglyMeasurable f (timeMeasure T) :=
    hc.comp_aestronglyMeasurable
      (hp.aestronglyMeasurable.prodMk
        ((Lp.aestronglyMeasurable Y).prodMk aestronglyMeasurable_const))
  have hbF : ∀ᵐ r ∂timeMeasure T, ‖f r‖ ≤ (L * ‖z‖) * ‖Y r‖ := by
    filter_upwards [] with r
    simpa only [f, Real.norm_eq_abs, mul_right_comm] using hb (p r) (Y r) z
  have hf : MemLp f 2 (timeMeasure T) := (Lp.memLp Y).of_le_mul hm hbF
  let a := hf.toLp f
  have ha : a =ᵐ[timeMeasure T] f := hf.coeFn_toLp
  have hn : ‖a‖ ≤ (L * ‖z‖) * ‖Y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ha, hbF] with r hr hbr
    rwa [hr]
  refine ⟨a, ⟨ha, hn⟩, ?_⟩
  intro b hb'
  exact Lp.ext (hb'.1.trans ha.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


/-- The actual moving flux against a fixed H1 test has a unique time-L2 realization. -/
theorem exists_vectorMetricFamilyFlux_time_L2
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (hKR : 0 ≤ R)
    (T : ℝ) (p : ℝ → K) (hp : Continuous p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (Y : timeL2 (TensorH1Compl q 1 0) T)
      (z : TensorH1Compl q 1 0), ∃! f : timeL2 ℝ T,
        (f =ᵐ[timeMeasure T] fun r => vectorMetricFamilyFlux q g hb hA hR (p r) (Y r) z) ∧
        ‖f‖ ≤ L * ‖z‖ * ‖Y‖ := by
  obtain ⟨L, hL, hLb⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hc := (vectorMetricFamilyFlux_continuous q g hb hA hR hg hKD hKR).2.2
  refine ⟨L, hL, fun Y z => ?_⟩
  exact flux_time_L2 (vectorMetricFamilyFlux q g hb hA hR) hc
    (fun t a b => (hLb t a b).2.2) T p hp Y z

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
