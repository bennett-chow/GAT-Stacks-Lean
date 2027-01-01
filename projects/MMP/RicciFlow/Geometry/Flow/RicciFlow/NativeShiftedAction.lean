/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.TimeIntegral

/-! # Time measurability and translation of the geometric action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- Pass from a time majorant to the shifted action and the actual time integral. -/
def nativeShiftedActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a b B : ℝ) (F : ℝ → M → ℝ), Icc a b ⊆ D.regular →
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc a b ×ˢ (univ : Set M)) →
    nativeActionBound (volume.restrict (Icc a b)) μ F B →
    slabAction S a (b - a) F ∧
    (∫ r, ∫ x, F (a + r) x ∂μ (a + r) ∂timeMeasure (b - a)) ≤ B

private lemma slab_translate (a b : ℝ) :
    MeasurePreserving (fun r => a + r) (timeMeasure (b - a)) (volume.restrict (Icc a b)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Icc (a := a) (b := b))
  have e : (fun r => a + r) ⁻¹' Icc a b = Icc 0 (b - a) := by
    ext r
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [e] at h
  exact h

omit [I.Boundaryless] in
private lemma moving_mass {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (F : ℝ → M → ℝ) (hr : Icc a b ⊆ D.regular)
    (hf : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc a b ×ˢ (univ : Set M))) :
    AEStronglyMeasurable
      (fun t => ∫ x, F t x ∂riemannianVolumeMeasure I M (S.family.metric t))
      (volume.restrict (Icc a b)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let g := S.family.metric
  let : SigmaFinite (riemannianVolumeMeasure I M (g a)) :=
    riemannianVolumeMeasure_sigmaFinite (g a)
  have hd : ContinuousOn (fun z : ℝ × M => riemannianVolumeDensity (g a) (g z.1) z.2)
      (Icc a b ×ˢ (univ : Set M)) :=
    riemannianVolumeDensity_family_continuousOn (g a) g fun α i j =>
      (hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hr α i j).continuousOn
  refine aestronglyMeasurable_integral_riemannianVolumeMeasure (g a) g _
    (f := fun p : ℝ × M => F p.1 p.2) ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hd.smul hf).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

omit [I.Boundaryless] in
/-- Use the physical volume density and translate Lebesgue time exactly. -/
theorem native_shifted_action {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) :
    nativeShiftedActionContract S := by
  intro hS a b B F hr μ hf hb
  obtain ⟨w, hi, hw, h⟩ := hb
  let G := fun t => ∫ x, F t x ∂μ t
  have hg : Integrable G (volume.restrict (Icc a b)) := by
    refine hi.mono' (moving_mass S hS F hr hf) ?_
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae ht.2.1)]
    exact ht.2.2
  have hm := slab_translate a b
  refine ⟨⟨hm.quasiMeasurePreserving.ae (h.mono fun _ hh => hh.1),
    hm.integrable_comp_of_integrable hg⟩, ?_⟩
  exact (hm.integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding G).le.trans
    ((integral_mono_ae hg hi (h.mono fun _ ht => ht.2.2)).trans hw)

end DifferentialGeometry.PDE.RicciFlow
end
