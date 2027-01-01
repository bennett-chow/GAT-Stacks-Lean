/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiagonalRicciAction

/-! # Joint Ricci square continuity and physical curvature costs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Tensor0SBundle DifferentialGeometry.Geometry.Connection

/-- The action majorant controls actual integrals of continuous costs
dominated by the Ricci square, for the moving volume and shifted time. -/
def nativeCurvatureCostContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    let g := S.family.metric
    let R := fun t x => 2 * normSq0S (g t) x 2 (S.ricci t x)
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ContinuousOn (fun p : ℝ × M => R p.1 p.2) (D.regular ×ˢ (univ : Set M)) ∧
    ∀ s b L K : ℝ, Icc s b ⊆ D.regular → 0 ≤ K →
      nativeActionBound (timeMeasure (b - s)) (fun r => μ (s + r)) (fun r => R (s + r)) L →
      ∀ F : ℝ → M → ℝ,
        ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
        (∀ t ∈ Icc s b, ∀ x, F t x ∈ Icc 0 (K * R t x)) →
        slabAction S s (b - s) F

open DifferentialGeometry.Analysis DifferentialGeometry.Integral.DivergenceTheorem
open private scalar_rate from RicciFlow.Geometry.Flow.RicciFlow.NativeRicciTruncation
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
open private moving_mass slab_translate from RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma ricci_cost_cont (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    ContinuousOn (fun p : ℝ × M =>
      2 * normSq0S (S.family.metric p.1) p.2 2 (S.ricci p.1 p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hz : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
    refine ⟨fun z i j =>
      hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  let u := fun t => (⟨S.scalar t, scalarSmoothOfSolution S t⟩ : C^∞⟮I, M; ℝ⟯)
  have hl := laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hz u
    (scalar_joint S hS)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun t => S.scalar t p.2) p.1)
      (D.regular ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((scalar_joint S hS).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  apply (hθ.continuousOn.sub hl).congr
  intro p hp
  have h := (scalar_rate S hS hp.1 p.2).deriv
  rw [laplacian_levi_eq _ (scalarSmoothOfSolution S p.1)] at h
  exact (sub_eq_iff_eq_add'.mpr h).symm

/-- The moving-volume integral is measurable before we use the action
majorant. Pointwise domination then gives both integrability conclusions. -/
theorem native_curvature_cost (S : SolutionOn (I := I) (M := M) D) :
    nativeCurvatureCostContract S := by
  intro hS g R μ
  refine ⟨ricci_cost_cont S hS, ?_⟩
  rintro s b L K hr hk ⟨w, hw, _, hh⟩ F hf hd
  have ha : ∀ᵐ r ∂timeMeasure (b - s),
      Integrable (F (s + r)) (μ (s + r)) ∧
      (∫ x, F (s + r) x ∂μ (s + r)) ∈ Icc 0 (K * w r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b - s)),
      hh] with r hr' h
    have ht : s + r ∈ Icc s b := ⟨le_add_of_nonneg_right hr'.1, by linarith [hr'.2]⟩
    have hdom := hd _ ht
    have hi := h.1.const_mul K
    have hif : Integrable (F (s + r)) (μ (s + r)) := by
      refine hi.mono' (slice_cont hf ht).aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hdom x).1]
      exact (hdom x).2
    refine ⟨hif, integral_nonneg (fun x => (hdom x).1), ?_⟩
    apply (integral_mono hif hi (fun x => (hdom x).2)).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2.2 hk
  have hm := (moving_mass S hS F hr hf).comp_quasiMeasurePreserving
    (slab_translate s b).quasiMeasurePreserving
  refine ⟨ha.mono fun _ h => h.1, (hw.const_mul K).mono' hm ?_⟩
  filter_upwards [ha] with r h
  rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]
  exact h.2.2

end DifferentialGeometry.PDE.RicciFlow
end
