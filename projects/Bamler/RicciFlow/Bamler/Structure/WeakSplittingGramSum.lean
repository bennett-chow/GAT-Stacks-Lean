/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingSubband

/-! # Total weak Gram error on a closed subband

The actual sum over all ordered coordinate pairs, used in Bamler III
`eq_int_chi_X_small`. Spatial and time integrability justify both sum exchanges.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual total absolute Gram error retains an integrable k²δr²
budget on every contained closed interval, including coincident endpoints. -/
theorem IsWeakSplittingMap.gram_sum_integrable_and_le_subband
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T δ r s d : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap g K T δ r p y)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hstart : splittingStart T δ r ≤ s) (hsd : s ≤ d)
    (hend : d ≤ splittingEnd T δ r) :
    let F := fun t => ∫ x, ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ (k : ℝ) ^ 2 * δ * r ^ 2 := by
  classical
  let ν := fun t => conjugateKernelMeasure g K T p t
  let G := fun (q : Fin k × Fin k) t x =>
    |(g t).inner x (gradientFun (g t) (y q.1 t) x) (gradientFun (g t) (y q.2 t) x) -
      (if q.1 = q.2 then 1 else 0)|
  let A := fun q t => ∫ x, G q t x ∂ν t
  let F := fun t => ∫ x, ∑ i, ∑ j, G (i, j) t x ∂ν t
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ _
  have ho := splitting_time_order (T := T) hδ.1 hδ.2 hr
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hstart hend
  have htime : Icc s d ⊆ Icc a T :=
    fun t ht => ⟨ha.trans (hsub ht).1, (hsub ht).2.trans ho.2.le⟩
  have haT : a < T := ha.trans_lt (ho.1.trans ho.2)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hGc (q : Fin k × Fin k) :
      ContinuousOn (Function.uncurry (G q)) (Icc s d ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y q.1) (y q.2)
      (hys q.1) (hys q.2)).sub continuousOn_const).abs
  have hAc (q : Fin k × Fin k) : ContinuousOn (A q) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime (G q) (hGc q)
  have hFc : ContinuousOn F (Icc s d) := by
    have hh := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => ∑ q : Fin k × Fin k, G q t x)
      (continuousOn_finsetSum Finset.univ (fun q _ => hGc q))
    simpa only [F, Fintype.sum_prod_type] using hh
  have heq (t : ℝ) (ht : t ∈ Icc s d) : F t = ∑ q : Fin k × Fin k, A q t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (q : Fin k × Fin k) : Integrable (G q t) (ν t) :=
      (continuousOn_univ.mp ((hGc q).uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      F t = ∫ x, ∑ q : Fin k × Fin k, G q t x ∂ν t := by
        simp only [F, Fintype.sum_prod_type]
      _ = ∑ q : Fin k × Fin k, A q t := integral_finsetSum Finset.univ (fun q _ => hi q)
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  calc
    (∫ t in s..d, F t) = ∫ t in s..d, ∑ q : Fin k × Fin k, A q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact heq t (by simpa only [uIcc_of_le hsd] using ht)
    _ = ∑ q : Fin k × Fin k, ∫ t in s..d, A q t :=
      intervalIntegral.integral_finsetSum
        (fun q _ => (hAc q).intervalIntegrable_of_Icc hsd)
    _ ≤ ∑ _q : Fin k × Fin k, δ * r ^ 2 := by
      apply Finset.sum_le_sum
      intro q _
      exact hy.gram_integral_le_subband hK hg ha hTb hδ.1 hδ.2 hr hstart hsd hend q.1 q.2
    _ = (k : ℝ) ^ 2 * δ * r ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end RicciFlow.Bamler.Structure
