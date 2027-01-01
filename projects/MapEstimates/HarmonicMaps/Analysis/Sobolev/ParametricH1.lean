/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricWeakPairing
import HarmonicMaps.Analysis.Integration.ParametricLocalIntegrability
import Mathlib.MeasureTheory.Function.L2Space

import HarmonicMaps.Analysis.Integration.ParametricL2

/-! # Local L2 transport in an actual parametrization

Actual local integrability applied to the squared norm transfers L2 on compact
coordinate sets. The retained coordinate gradient is recovered with compact
Jacobian-weighted tests; no differentiability of the rough map is assumed.
This is a local membership statement, not a full-source quantitative bound.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual retained directional weak-gradient coefficient is L2 on each
compact coordinate subset, with no ambient-gradient measurability assumption. -/
theorem HasWeakRiemannianGradLp.memLp_two_parametric_gradient_of_isCompact
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (w : E)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ Ψ.source) :
    MemLp (fun z => g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w))
      2 (volume.restrict K) := by
  classical
  borelize E
  obtain ⟨φ, hφ, hcφ, hsφ, _, hφone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := 𝓘(ℝ, E)) hK Ψ.open_source hKs
  let b := stdOrthonormalBasis ℝ E
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨X, hXc, _, hXval, _⟩ := exists_compact_parametric_vector_test g Ψ b
    (contMDiff_iff_contDiff.mp hφ) hcφ hsφ w
  have hx := memLp_two_comp_parametrization_of_isCompact g Ψ₁
    (hG.pairing_memLp_of_hasCompactSupport hGn X hXc) hK hKs
  have hJ := (continuousOn_orthonormalParamDensity g b Ψ.open_source
    Ψ₁.contMDiffOn_toFun).mono hKs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hJ
  have hJtop := memLp_top_of_bound (μ := volume.restrict K)
    (hJ.aestronglyMeasurable_of_isCompact hK hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)
  have hj : MemLp (fun z => orthonormalParamDensity g Ψ₁ b z *
      g.inner (Ψ₁ z) (G (Ψ₁ z)) (X (Ψ₁ z))) 2 (volume.restrict K) := hJtop.fun_mul hx
  apply hj.ae_eq
  exact ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
    change orthonormalParamDensity g Ψ b z * g.inner (Ψ z) (G (Ψ z)) (X (Ψ z)) = _
    rw [hXval z (hKs hz), map_smul, smul_eq_mul, hφone.self_of_nhdsSet hz]
    have hn : orthonormalParamDensity g Ψ b z ≠ 0 :=
      (orthonormalParamDensity_pos g Ψ₁ b (hKs hz)).ne'
    simp only [Pi.one_apply, one_div]
    rw [mul_inv_cancel_left₀ hn]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual H1 witness on every relatively compact open parametrization
subdomain, retaining the original intrinsic gradient pointwise. -/
def HasWeakRiemannianGradLp.parametricMemH1Witness
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVs : closure V ⊆ Ψ.source) :
    DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z)) V := by
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := WithLp.measurableSpace 2 _
  haveI : BorelSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  haveI : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  refine { memLp := ?_
           weakGrad := fun z => WithLp.toLp 2 (fun i =>
             g.inner (Ψ z) (G (Ψ z))
               (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z (EuclideanSpace.single i 1)))
           weakGrad_component_memLp := ?_
           isWeakGrad := ?_ }
  · exact (memLp_two_comp_parametrization_of_isCompact g
      (Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)) hu hVc hVs).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
  · intro i
    exact (hG.memLp_two_parametric_gradient_of_isCompact hGn Ψ
      (EuclideanSpace.single i 1) hVc hVs).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
  · intro i
    exact DeGiorgi.HasWeakPartialDeriv.restrict hV (subset_closure.trans hVs)
      (hG.hasWeakPartialDeriv_parametric (hu.locallyIntegrable (by norm_num))
        (hGn.locallyIntegrable (by norm_num)) Ψ i)

/-- The constructed H1 witness uses precisely the retained original intrinsic
weak gradient paired with the actual parametrization differential. -/
theorem HasWeakRiemannianGradLp.parametricMemH1Witness_weakGrad
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVs : closure V ⊆ Ψ.source)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hG.parametricMemH1Witness hu hGn Ψ hV hVc hVs).weakGrad z i =
      g.inner (Ψ z) (G (Ψ z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z (EuclideanSpace.single i 1)) := rfl

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
