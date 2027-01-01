/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.GradientEnergyMeasurability

/-! Actual weak gradients of intrinsic Lipschitz functions without compactness. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual almost-everywhere differential is an intrinsic weak gradient on
a noncompact manifold. No global boundedness or compact support is required. -/
theorem weak_grad_of_lip_noncompact
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    HasWeakRiemannianGradLp g u (gradFun g u) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨?_, ?_⟩
  · intro Y
    have hlocal (a : M) : ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
        AEStronglyMeasurable (fun x => g.inner x (gradFun g u x) (Y x))
          (μ.restrict U) := by
      obtain ⟨χ, hχ, hc, hχone⟩ :=
        Analysis.exists_bump_nhds (I := I) (isCompact_singleton : IsCompact ({a} : Set M))
      have hn : {x : M | χ x = 1} ∈ 𝓝 a := by
        change ∀ᶠ x in 𝓝 a, χ x = 1
        simpa only [nhdsSet_singleton, Filter.EventuallyEq, Pi.one_apply] using hχone
      obtain ⟨U, hUχ, hU, ha⟩ := mem_nhds_iff.mp hn
      let X := smoothSmul χ hχ Y
      have hX : HasCompactSupport X := hc.smul_right
      have hm :=
        (integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
          g X hX hu).1.aestronglyMeasurable.restrict (s := U)
      refine ⟨U, hU, ha, hm.congr ?_⟩
      filter_upwards [ae_restrict_mem (μ := μ) hU.measurableSet] with x hx
      have hχx : χ x = 1 := hUχ hx
      change tangentSectionAction X u x = g.inner x (gradFun g u x) (Y x)
      simp only [tangentSectionAction, ← inner_gradFun g u x (X x)]
      simp only [X, smoothSmul_apply, hχx, one_smul]
    choose U hU ha hm using hlocal
    obtain ⟨s, hs, hcover⟩ := countable_cover_nhds (fun a => (hU a).mem_nhds (ha a))
    let : Encodable s := hs.toEncodable
    have hwhole : (⋃ a : s, U a) = univ := by simpa only [iUnion_subtype] using hcover
    have hall := AEStronglyMeasurable.iUnion (fun a : s => hm a)
    rwa [hwhole, Measure.restrict_univ] at hall
  · intro X hX
    have hibp :=
      (integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
        g X hX hu).2
    calc
      ∫ x, g.inner x (gradFun g u x) (X x) ∂μ = ∫ x, tangentSectionAction X u x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => inner_gradFun g u x (X x)
      _ = _ := hibp
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
