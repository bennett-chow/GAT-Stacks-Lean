/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCharts
import DifferentialGeometry.Topology.Manifold.CompactSectionExtension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Compactness.Lindelof

/-!
# Local uniqueness of intrinsic weak gradients

Compact tests and a countable local frame cover remove ambient compactness.
The source-congruence argument adapts DifferentialGeometry
Analysis/Sobolev/Intrinsic/WeakProduct.lean at revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342, under Apache License 2.0.
See LICENSES/DifferentialGeometry-Apache-2.0.txt and the retained NOTICE.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weak differentiation is unchanged by changing the scalar representative a.e. -/
theorem HasWeakRiemannianGradLp.congr_ae
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    HasWeakRiemannianGradLp g v G := by
  refine ⟨hG.1, fun X hX => ?_⟩
  rw [hG.pairing_eq X hX]
  congr 1
  apply integral_congr_ae
  filter_upwards [huv] with x hx
  rw [hx]

private theorem pairing_ae_eq_of_locallyIntegrable
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G G' : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G) (hG' : HasWeakRiemannianGradLp g u G')
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (hG'n : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G' x) (G' x)))
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport X) :
    (fun x => g.inner x (G x) (X x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (G' x) (X x)) := by
  have hi := (hG.pairing_integrable_of_hasCompactSupport hGn X hXc).sub
    (hG'.pairing_integrable_of_hasCompactSupport hG'n X hXc)
  have hz := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := I)
    hi.locallyIntegrable (fun φ hφ hφc => by
      let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
        smoothSmul (I := I) φ hφ X
      have hYc : HasCompactSupport Y := hφc.smul_right
      have h1 := hG.pairing_integrable_of_hasCompactSupport hGn Y hYc
      have h2 := hG'.pairing_integrable_of_hasCompactSupport hG'n Y hYc
      have heq := hG.pairing_inner_eq hG' Y hYc
      have he : (fun x => φ x • (g.inner x (G x) (X x) -
          g.inner x (G' x) (X x))) =
          (fun x => g.inner x (G x) (Y x) - g.inner x (G' x) (Y x)) := by
        funext x
        change φ x * (_ - _) = _
        simp only [Y, smoothSmul_apply, map_smul, smul_eq_mul, mul_sub]
      simp only [Pi.sub_apply]
      rw [he, integral_sub h1 h2, heq, sub_self])
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

/-- Intrinsic weak gradients with locally integrable metric norms are unique
almost everywhere, without compactness or completeness of the source. -/
theorem HasWeakRiemannianGradLp.ae_eq_of_locallyIntegrable
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G G' : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G) (hG' : HasWeakRiemannianGradLp g u G')
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (hG'n : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G' x) (G' x)))
      (riemannianVolumeMeasure I M g)) :
    G =ᵐ[riemannianVolumeMeasure I M g] G' := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hlocal (α : M) : ∃ K : Set M, α ∈ interior K ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ K → G x = G' x := by
    obtain ⟨K, hK, hαK, hKs⟩ := exists_compact_subset
      (chartAt H α).open_source (mem_chart_source H α)
    have hframe (i : Fin (Module.finrank ℝ E)) :
        ∃ Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
          HasCompactSupport Z ∧ ∀ x ∈ K, Z x = chartBasisVecFiber (I := I) α i x := by
      apply DifferentialGeometry.Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
        (TangentSpace I) hK (chartBasisVecFiber (I := I) α i)
      intro x hx
      refine ⟨(chartAt H α).source, (chartAt H α).open_source.mem_nhds (hKs hx),
        chartBasisVecFiber (I := I) α i, ?_, fun _ _ _ => rfl⟩
      have hb := chartBasisVec_contMDiffOn (I := I) α i
      rw [TangentBundle.trivializationAt_baseSet] at hb
      exact hb
    choose Z hZc hZeq using hframe
    have hall : ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ i,
        g.inner x (G x) (Z i x) = g.inner x (G' x) (Z i x) :=
      ae_all_iff.mpr (fun i => pairing_ae_eq_of_locallyIntegrable hG hG' hGn hG'n (Z i) (hZc i))
    refine ⟨K, hαK, ?_⟩
    filter_upwards [hall] with x hx hxK
    have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hKs hxK
    have hlin : (g.inner x (G x)).toLinearMap = (g.inner x (G' x)).toLinearMap := by
      apply (chartBasisFamily (I := I) α hbase).ext
      intro i
      have hi := hx i
      rw [hZeq i x hxK] at hi
      simpa only [ContinuousLinearMap.coe_coe, chartBasisFamily_apply] using hi
    have heval := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (G x - G' x)) hlin
    have hzero : g.inner x (G x - G' x) (G x - G' x) = 0 := by
      rw [map_sub (g.inner x), sub_apply]
      exact sub_eq_zero.mpr heval
    by_contra hne
    exact (ne_of_gt (g.pos x (G x - G' x) (sub_ne_zero.mpr hne))) hzero
  choose K hxK hKG using hlocal
  obtain ⟨S, hSc, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, hxK x⟩)
  let : Countable S := hSc.to_subtype
  have hall : ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ α : S, x ∈ K α → G x = G' x :=
    ae_all_iff.mpr (fun α => hKG α)
  filter_upwards [hall] with x hx
  obtain ⟨α, hαS, hxα⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  exact hx ⟨α, hαS⟩ (interior_subset hxα)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
