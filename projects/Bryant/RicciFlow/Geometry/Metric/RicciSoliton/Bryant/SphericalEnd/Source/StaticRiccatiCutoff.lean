/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Localized
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity

/-! # Noncompact parabolic quadratic comparison with a bounded spatial drift

Use Qin's smooth lower supports for distance cutoffs and his localized
quadratic maximum principle. Cauchy--Schwarz bounds the additional drift
term on the lower support by a constant times the reciprocal cutoff radius.
The error vanishes as the radius tends to infinity. No spatial growth bound
on the scalar satisfying the differential inequality is needed.
-/
open Bundle Filter Set Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- Bounded drift is enough to exhaust the compact-support maximum principle.
The local upper Ricci assumption is satisfied by every Ricci-flat static solution. -/
theorem quadratic_lower_bound_of_complete_with_bounded_drift
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c B : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hB : 0 ≤ B)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (S.base.metric t)) (o : M)
    (hRic : ∀ t ∈ Ioc 0 T, ∀ x : M, riemannianEDistOf (S.base.metric t) o x < 1 →
      ∀ v : TangentSpace I x, ricciTensor (S.base.metric t) x v v ≤ 0)
    (Z : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (hZ : ∀ t ∈ Ioc 0 T, ∀ x, √((S.base.metric t).inner x (Z t x) (Z t x)) ≤ B)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (htime : ∀ t ∈ Ioc 0 T, ∀ x, DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hspace : ∀ t ∈ Ioc 0 T, ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hgrad : ∀ t ∈ Ioc 0 T, ∀ x,
      MDiffAt (T% fun y => gradientFun (S.base.metric t) (u t) y) x)
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, c * u t x ^ 2 ≤ parabolicOperatorWithDrift (flowG S) t Z u t x) :
    -(1 : ℝ) / c ≤ T * u T o := by
  obtain ⟨C, hC, hprofile⟩ := Analysis.CutoffProfile.exists_deriv_sq
  let A := Analysis.CutoffProfile.derivBound
  have hA : 0 ≤ A := Analysis.CutoffProfile.derivBound_nonneg
  let N := (Module.finrank ℝ E : ℝ) - 1
  have hN : 0 ≤ N := by
    apply sub_nonneg.mpr
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  let δ (a : ℝ) := A * (a * (2 * N * A ^ 2) + a ^ 2) + B * √C * a
  let ε (a : ℝ) := C * a ^ 2
  have H (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      -(1 + T * (δ a + 2 * ε a)) / c ≤ T * u T o := by
    let χ := fun s y => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (S.base.metric s) o y)
    obtain ⟨K, hK, hsupport⟩ := exists_compact_distance_cutoff_support S.base.metric
      hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete o ha
    have hχcont := continuousOn_distance_cutoff S.base.metric ordConnected_Icc
      (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete o a
    have hbound := cutoff_quadratic_lower_bound_on_compact_support (flowG S) Z hT hc
      (δ := δ a) (ε := ε a) (by dsimp [δ, ε]; positivity) χ u K hK
      (fun _ _ _ => Analysis.CutoffProfile.evalue_mem_Icc _) hsupport
      (continuous_fst.continuousOn.mul ((hχcont.mul hu).mono
        (Set.prod_mono (Subset.rfl) (Set.subset_univ K)))) hu htime hspace hgrad hPu (by
        intro t ht x _ _
        obtain ⟨φ, heq, hle, htφ, hsφ, hgφ, hPφ, hgg⟩ :=
          distance_cutoff_lower_support_with_gradient_ratio S hS (hreg ht) ht.1
            (hcomplete t ⟨ht.1.le, ht.2⟩) o (R := 1) (K := 0) one_pos le_rfl
            (fun y hy v => by simpa only [zero_mul] using hRic t ht y (by simpa using hy) v)
            ha.le (by simpa using ha') hprofile x
        refine ⟨φ, heq, hle, htφ, hsφ, hgφ, ?_, hgg⟩
        let V := gradientFun (S.base.metric t) (φ t) x
        have hφ1 : φ t x ≤ 1 := heq.trans_le (Analysis.CutoffProfile.evalue_mem_Icc _).2
        have hV : √((S.base.metric t).inner x V V) ≤ √C * a := by
          have hsq : (S.base.metric t).inner x V V ≤ C * a ^ 2 :=
            hgg.trans (by simpa using mul_le_mul_of_nonneg_left hφ1 (mul_nonneg hC (sq_nonneg a)))
          simpa [Real.sqrt_mul hC, Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt hsq
        have hip := abs_inner_le_sqrt_mul_sqrt (S.base.metric t) x (Z t x) V
        have hcross : -((S.base.metric t).inner x (Z t x) V) ≤ B * √C * a :=
          (neg_le_abs _).trans (hip.trans (by
            rw [mul_assoc]
            exact mul_le_mul (hZ t ht x) hV (Real.sqrt_nonneg _) hB))
        have hzero : parabolicOperatorWithDrift (flowG S) t Z φ t x =
            parabolicOperatorWithDrift (flowG S) t (fun _ _ => 0) φ t x -
            (S.base.metric t).inner x (Z t x) V := by
          simp only [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm, map_zero,
            zero_apply, add_zero, gradientAt, V, flowG]
          ring
        rw [hzero]
        dsimp [δ, A, N] at *
        simp only [div_one, zero_mul, add_zero] at hPφ
        linarith only [hPφ, hcross])
    have hχ : χ T o = 1 := by
      simp only [χ, riemannianEDistOf_self, mul_zero]
      apply Analysis.CutoffProfile.evalue_one_of_le
      norm_num
    simpa only [hχ, one_mul] using hbound T ⟨hT, le_rfl⟩ o
  have hlim : Continuous (fun a : ℝ => -(1 + T * (δ a + 2 * ε a)) / c) := by
    dsimp [δ, ε]; fun_prop
  have hle := le_of_tendsto (hlim.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ a in 𝓝[>] (0 : ℝ), -(1 + T * (δ a + 2 * ε a)) / c ≤ T * u T o by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
        with a ha ha'
      exact H a ha ha')
  simpa [δ, ε] using hle

end
end BryantBlueprint.SphericalEnd
