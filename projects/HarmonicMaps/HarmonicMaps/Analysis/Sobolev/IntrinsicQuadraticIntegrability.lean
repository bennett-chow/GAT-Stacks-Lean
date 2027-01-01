/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCharts
import HarmonicMaps.Geometry.Riemannian.MetricPairings
import HarmonicMaps.Geometry.Operator.CompactSupport
import DifferentialGeometry.Topology.Manifold.CompactSectionExtension
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Quadratic pairings of the original intrinsic weak gradient

Compact smooth frame extensions and inverse metric coefficients derive local
measurability and integrability. Compact covariant tests then give global
integrability without compactness or completeness of the source.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth tangent endomorphism paired quadratically with the actual weak
H1 gradient is locally integrable for the actual Riemannian volume. -/
theorem HasWeakRiemannianGradLp.locallyIntegrable_inner_smoothHom
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace (E →L[ℝ] E)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y)))) :
    LocallyIntegrable (fun x => g.inner x (G x) (T x (G x)))
      (riemannianVolumeMeasure I M g) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  intro α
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
  let Y (i : Fin (Module.finrank ℝ E)) :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => T x (Z i x), hT.clm_bundle_apply (Z i).contMDiff⟩
  have hYc (i : Fin (Module.finrank ℝ E)) : HasCompactSupport (Y i) := by
    apply HasCompactSupport.of_support_subset_isCompact (hZc i)
    intro x hx
    by_contra hn
    have hz : Z i x = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hx (by change T x (Z i x) = 0; rw [hz, map_zero])
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun x => chartInvGramMatrix g α x i j *
        (g.inner x (G x) (Z j x) * g.inner x (G x) (Y i x))) K
        (riemannianVolumeMeasure I M g) := by
    have hprod := (hG.pairing_memLp_of_hasCompactSupport hGn (Z j) (hZc j)).integrable_mul
      (hG.pairing_memLp_of_hasCompactSupport hGn (Y i) (hYc i))
    apply hprod.integrableOn.continuousOn_mul _ hK
    exact ((chartInvGramMatrix_entry_contMDiffOn g α i j).continuousOn).mono
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hKs)
  refine ⟨K, mem_interior_iff_mem_nhds.mp hαK, ?_⟩
  have hs : IntegrableOn (fun x => ∑ i, ∑ j, chartInvGramMatrix g α x i j *
      (g.inner x (G x) (Z j x) * g.inner x (G x) (Y i x))) K
      (riemannianVolumeMeasure I M g) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  apply hs.congr_fun _ hK.measurableSet
  intro x hx
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hKs hx
  let B := chartBasisFamily (I := I) α hbase
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      B.coord i (G x) = ∑ j, chartInvGramMatrix g α x i j * g.inner x (G x) (Z j x) := by
    rw [coord_eq_sum_inverseMetric_mul_inner g x B _ (chartInvGram_inverse g α hbase)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hZeq j x hx, g.symm]
    simp only [B, chartBasisFamily_apply]
  symm
  calc
    g.inner x (G x) (T x (G x)) =
        g.inner x (G x) (T x (∑ i, B.coord i (G x) • B i)) := by
      rw [show (∑ i, B.coord i (G x) • B i) = G x from B.sum_repr (G x)]
    _ = ∑ i, B.coord i (G x) * g.inner x (G x) (T x (B i)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, chartInvGramMatrix g α x i j *
        (g.inner x (G x) (Z j x) * g.inner x (G x) (Y i x)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have heq : Y i x = T x (B i) := by
        change T x (Z i x) = T x (B i)
        rw [hZeq i x hx]
        simp only [B, chartBasisFamily_apply]
      rw [heq]
      ring


/-- A compact smooth vector test has integrable quadratic covariant pairing
against the original H1 gradient. The connection may be any smooth connection. -/
theorem HasWeakRiemannianGradLp.integrable_inner_cov_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport X) :
    Integrable (fun x => g.inner x (G x) (cov X x (G x)))
      (riemannianVolumeMeasure I M g) := by
  have hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, cov X x⟩ : TotalSpace (E →L[ℝ] E)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) := by
    rw [← contMDiffOn_univ]
    exact hcov.contMDiff.contMDiff X.contMDiff.contMDiffOn
  have hi := (hG.locallyIntegrable_inner_smoothHom hGn (cov X) hT).integrableOn_isCompact hXc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [covariantDerivative_eq_zero_of_notMem_tsupport cov X hx, zero_apply, map_zero]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
