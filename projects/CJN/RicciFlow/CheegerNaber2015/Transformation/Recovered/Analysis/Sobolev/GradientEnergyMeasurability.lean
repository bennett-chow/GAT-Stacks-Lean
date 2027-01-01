/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport

/-! Measurable actual gradient energy without global compactness. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Tensor.Coordinates Analysis.Sobolev.IntrinsicLp
open Analysis.Sobolev.Chart Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- Almost-everywhere differentiability suffices for measurability of the actual
gradient energy on a noncompact manifold. A countable chart cover replaces the
finite global partition used in the compact library statement. -/
theorem normGradSqFun_aestronglyMeasurable_noncompact
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {ν : Measure M}
    (hu : ∀ᵐ x ∂ν, MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    AEStronglyMeasurable (normGradSqFun g u) ν := by
  classical
  let μ := ν
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let source : M → Set M := fun a => (chartAt H a).source
  have hsource (a : M) : MeasurableSet (source a) := (chartAt H a).open_source.measurableSet
  let gram (a : M) (i j : Fin (Module.finrank ℝ E)) : M → ℝ :=
    (source a).piecewise (fun x => chartInvGramMatrix (I := I) g a x i j) (fun _ => 0)
  let part (a : M) (i : Fin (Module.finrank ℝ E)) (x : M) : ℝ :=
    partialDeriv (E := E) i (scalarOnE (I := I) a u) (extChartAtExt (I := I) a x)
  let q (a : M) (x : M) : ℝ := ∑ i, ∑ j, gram a i j x * part a j x * part a i x
  have hgram (a : M) (i j : Fin (Module.finrank ℝ E)) : Measurable (gram a i j) := by
    have hc : ContinuousOn (fun x => chartInvGramMatrix (I := I) g a x i j) (source a) := by
      simpa only [source, trivializationAt_baseSet_eq_chartAt_source] using
        (chartInvGramMatrix_entry_contMDiffOn (I := I) g a i j).continuousOn
    exact hc.measurable_piecewise continuous_const.continuousOn (hsource a)
  have hpart (a : M) (i : Fin (Module.finrank ℝ E)) : Measurable (part a i) := by
    unfold part partialDeriv
    exact (measurable_fderiv_apply_const ℝ (scalarOnE (I := I) a u) (chartModelBasis E i)).comp
      (extChartAtExt_measurable (I := I) (α := a))
  have hq (a : M) : Measurable (q a) := by
    unfold q
    refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
    refine Finset.measurable_fun_sum Finset.univ fun j _ => ?_
    exact ((hgram a i j).mul (hpart a j)).mul (hpart a i)
  have hlocal (a : M) : AEStronglyMeasurable (normGradSqFun g u) (μ.restrict (source a)) := by
    apply (hq a).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem (μ := μ) (hsource a)] with x hx hxs
    unfold q gram part
    simp only [piecewise_eq_of_mem (source a) _ _ hxs]
    rw [extChartAtExt_apply_of_mem (I := I) (α := a) hxs]
    exact (grad_norm_sq_chart (I := I) g a hx hxs).symm
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds
    (fun a : M => (chartAt H a).open_source.mem_nhds (mem_chart_source H a))
  let : Encodable s := hs.toEncodable
  have hwhole : (⋃ a : s, source a) = univ := by
    simpa only [iUnion_subtype, source] using hcover
  have hall := AEStronglyMeasurable.iUnion (fun a : s => hlocal a)
  rwa [hwhole, Measure.restrict_univ] at hall

/-- On every finite-volume measurable or nonmeasurable set, intrinsic Lipschitz
functions have finite actual gradient energy. -/
theorem integrableOn_normGradSq_lipschitz_of_measure_ne_top
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {S : Set M}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hS : riemannianVolumeMeasure I M g S ≠ ⊤) :
    IntegrableOn (normGradSqFun g u) S (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hu)
  apply (integrable_const ((L : ℝ) ^ 2)).mono_nonneg hm.restrict
    (Eventually.of_forall (normGradSqFun_nonneg g u))
  apply Eventually.of_forall
  intro x
  have hh := grad_norm_le_lip_all g hu (x := x)
  have he := Real.sq_sqrt (normGradSqFun_nonneg g u x)
  have hs := Real.sqrt_nonneg (normGradSqFun g u x)
  change Real.sqrt (normGradSqFun g u x) ≤ L at hh
  nlinarith [L.coe_nonneg]

/-- Compact intrinsic Lipschitz functions have integrable actual gradient
energy on noncompact manifolds. Smoothness and finite total volume are absent. -/
theorem integrable_normGradSq_compact_lipschitz
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport u) :
    Integrable (normGradSqFun g u) (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hu)
  have hbound (x : M) : normGradSqFun g u x ≤ (L : ℝ) ^ 2 := by
    have hh := grad_norm_le_lip_all g hu (x := x)
    have he := Real.sq_sqrt (normGradSqFun_nonneg g u x)
    have hs := Real.sqrt_nonneg (normGradSqFun g u x)
    change Real.sqrt (normGradSqFun g u x) ≤ L at hh
    nlinarith [L.coe_nonneg]
  have hsupp := hasCompactSupport_normGradSqFun g hc
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport (normGradSqFun g u))).mp
  have hconst : IntegrableOn (fun _ : M => (L : ℝ) ^ 2)
      (tsupport (normGradSqFun g u)) μ := integrableOn_const hsupp.measure_lt_top.ne
  exact hconst.mono_nonneg hm.restrict
    (Eventually.of_forall (normGradSqFun_nonneg g u)) (Eventually.of_forall hbound)
end DifferentialGeometry
