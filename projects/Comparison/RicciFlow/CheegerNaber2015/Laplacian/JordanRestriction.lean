/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalJordanComparison
import RicciFlow.CheegerNaber2015.Laplacian.DistributionalMeasure
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalRestriction
import DifferentialGeometry.Topology.SigmaCompactOpen

/-! Local equality between an ambient signed Laplacian and a Jordan pair on an open subtype. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On all measurable subsets of an interior open set, the ambient finite
signed Laplacian has the mass of the whole-domain positive and negative parts.
Only the two compact smooth test identities are needed. -/
theorem IsLaplacianMeasureOn.variation_eq_subtype_jordan_sum
    {g : SmoothRiemannianMetric I M} {f : M → ℝ} {σ : SignedMeasure M}
    (U : TopologicalSpace.Opens M) {V K : Set M} (hσ : IsLaplacianMeasureOn g f V σ)
    (hVK : V ⊆ K) (hK : IsCompact K) (hKU : K ⊆ U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    ∀ (P N : Measure U) [IsFiniteMeasureOnCompacts P] [IsFiniteMeasureOnCompacts N],
      P ⟂ₘ N →
      (∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, f x * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) →
      ∀ {A : Set M}, MeasurableSet A → A ⊆ V →
        σ.variation A = (P + N) ((Subtype.val : U → M) ⁻¹' A) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  intro P N _ _ hPN ht A hA hAV
  let ι := (Subtype.val : U → M)
  let W := ι ⁻¹' V
  have hW : MeasurableSet W := hσ.isOpen.measurableSet.preimage continuous_subtype_val.measurable
  have hme : MeasurableEmbedding ι :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have hKO {S : Set M} (hS : IsCompact S) (hSU : S ⊆ U) : IsCompact (ι ⁻¹' S) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hS
      (fun x hx => ⟨⟨x, hSU hx⟩, rfl⟩)
  have hfin (ν : Measure U) [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasure (ν.restrict W) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (preimage_mono hVK)).trans_lt ((hKO hK hKU).measure_lt_top (μ := ν))).ne
  let : IsFiniteMeasure (P.restrict W) := hfin P
  let : IsFiniteMeasure (N.restrict W) := hfin N
  let P' := (P.restrict W).map ι
  let N' := (N.restrict W).map ι
  have hrest : (P' + N').restrict V = σ.variation.restrict V := by
    apply jordan_sum_restrict_eq_signed_variation_of_integral_eq (I := I)
      (hme.mutuallySingular_map (hPN.mono Measure.restrict_le_self Measure.restrict_le_self))
      hσ.isOpen
    intro φ hc hs
    let ψ : C^∞⟮I, U; ℝ⟯ :=
      ⟨fun x => φ (x : M), φ.contMDiff.comp (contMDiff_subtype_val (I := I) (U := U))⟩
    have hcψ : HasCompactSupport (ψ : U → ℝ) :=
      (hKO hc (hs.trans (hVK.trans hKU))).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage (φ : M → ℝ) continuous_subtype_val)
    have heval (ν : Measure U) :
        (∫ x, φ x ∂(ν.restrict W).map ι) = (∫ x, ψ x ∂ν) := by
      rw [hme.integral_map]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
    rw [heval P, heval N, ← ht ψ hcψ, ← hσ.test φ hc hs]
    have hΔ (x : U) : ΔG (g.restrictOpen U) ψ x = ΔG g φ (x : M) := by
      have hlev := laplacian_levi_eq (g.restrictOpen U) ψ.contMDiff x
      change laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
        (fun y : U => φ (y : M)) x = ΔG (g.restrictOpen U) ψ x at hlev
      rw [← hlev, laplacian_restrictOpen g U φ φ.contMDiff]
      exact laplacian_levi_eq g φ.contMDiff (x : M)
    simp_rw [hΔ]
    have htrans (v : M → ℝ) :
        (∫ x : U, v (x : M) ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          ∫ x in (U : Set M), v x ∂riemannianVolumeMeasure I M g := by
      rw [← hme.integral_map, map_riemannianVolumeMeasure_restrictOpen g U]
    rw [htrans (fun x => f x * ΔG g φ x)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hoff : x ∉ tsupport (φ : M → ℝ) := fun hy => hx (hKU (hVK (hs hy)))
    change f x * ΔG g ⟨φ, φ.contMDiff⟩ x = 0
    apply mul_eq_zero_of_right
    rw [Δ_g_congr_of_eventuallyEq g φ.contMDiff contMDiff_const
      (notMem_tsupport_iff_eventuallyEq.mp hoff)]
    exact Δ_g_const g 0 x
  have hh := congrArg (fun ν : Measure M => ν A) hrest.symm
  have hm : MeasurableSet (ι ⁻¹' A) := hA.preimage hme.measurable
  have hind : ι ⁻¹' A ∩ W = ι ⁻¹' A := inter_eq_left.mpr (preimage_mono hAV)
  simpa only [Measure.restrict_apply hA, inter_eq_left.mpr hAV, P', N', Measure.add_apply,
    hme.map_apply, Measure.restrict_apply hm, hind] using! hh

end DifferentialGeometry
