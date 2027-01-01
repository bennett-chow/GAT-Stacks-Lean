/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRiccatiCutoff
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary

/-! # The bounded heat comparison principle on the complete Ricci-flat source

Qin's localized heat maximum principle uses a sequence of parabolic barrier
cutoffs. Construct the sequence from his distance lower supports using only
the vanishing Ricci tensor, without any bound on the full curvature tensor.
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
  [ConnectedSpace M]

/-- The required cutoffs have vanishing errors even when the Ricci-flat curvature tensor
is unbounded at infinity. -/
theorem nonempty_heatBarrierCutoffSequence_of_ricciFlat
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
    {D : RealTimeInterval} {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hreg : Ioc 0 T ⊆ D.regular) (o : M) :
    Nonempty (ParabolicBarrierCutoffSequence (flowG (SolutionOn.const g D)) T o) := by
  let S := SolutionOn.const g D
  have hS := isSolutionOn_const_of_ricciTensor_eq_zero g hric D
  obtain ⟨C, hC, hprofile⟩ := Analysis.CutoffProfile.exists_deriv_sq
  let A := Analysis.CutoffProfile.derivBound
  have hA : 0 ≤ A := Analysis.CutoffProfile.derivBound_nonneg
  let N := (Module.finrank ℝ E : ℝ) - 1
  have hN : 0 ≤ N := by
    apply sub_nonneg.mpr
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  let a := fun n : ℕ => (1 / ((n : ℝ) + 1)) / 2
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hlta (n : ℕ) : a n < 1 := by
    have H : (1 : ℝ) / (n + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [a]; linarith only [H]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  let ε := fun n => A * (a n * (2 * N * A ^ 2) + a n ^ 2) + C * a n ^ 2
  have hcore (n : ℕ) : 0 ≤ A * (a n * (2 * N * A ^ 2) + a n ^ 2) := by
    have := (ha n).le; positivity
  let χ := fun n (t : ℝ) y => Analysis.CutoffProfile.evalue
    (ENNReal.ofReal (a n) * riemannianEDistOf g o y)
  choose K hK hz using (fun n => exists_compact_distance_cutoff_support S.base.metric
    hS.smoothMetric.metricTensor_cont isCompact_Icc hslab (fun _ _ => hg) o (ha n))
  refine ⟨⟨χ, ε, K, (fun n => add_nonneg (hcore n) (mul_nonneg hC (sq_nonneg _))), ?_, hK, hz,
    (fun _ _ _ _ => Analysis.CutoffProfile.evalue_mem_Icc _), ?_, ?_, ?_⟩⟩
  · have hε : Continuous (fun z : ℝ => A * (z * (2 * N * A ^ 2) + z ^ 2) + C * z ^ 2) := by
      fun_prop
    simpa only [Function.comp_def, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      using (hε.continuousAt (x := 0)).tendsto.comp ha0
  · intro t _
    apply Eventually.of_forall
    intro n
    simp only [χ, riemannianEDistOf_self, mul_zero]
    exact Analysis.CutoffProfile.evalue_one_of_le (by norm_num)
  · intro n
    exact (continuousOn_distance_cutoff S.base.metric ordConnected_Icc
      (hS.smoothMetric.metricTensor_cont.mono hslab) (fun _ _ => hg) o (a n)).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ (K n)))
  intro n t ht htpos x _
  apply Classical.choice
  let d := riemannianEDistOf g o x
  have hd := riemannianEDistOf_ne_top g o x
  have hv : Analysis.CutoffProfile.evalue (ENNReal.ofReal (a n) * d) =
      Analysis.CutoffProfile.value (a n * d.toReal) := by
    rw [Analysis.CutoffProfile.evalue_eq_value (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha n).le]
  obtain ⟨φ, heq, hlower, htime, hspace, hgrad, hsq, hpar⟩ :=
    exists_distance_cutoff_lower_support_at S hS (hreg ⟨htpos, ht.2⟩) hg o (R := 1) (K := 0)
      one_pos le_rfl (fun y _ v => by change ricciTensor g y v v ≤ 0 * _; rw [hric, zero_mul])
      (a n) (ha n).le (by simpa using hlta n) x
  refine ⟨⟨φ, heq, hlower.filter_mono nhdsWithin_le_nhds, htime.differentiableWithinAt,
    hspace, hgrad, ?_, ?_⟩⟩
  · have hs := mul_le_mul_of_nonneg_right (hprofile (a n * d.toReal)) (sq_nonneg (a n))
    change _ ≤ _ * φ t x
    rw [heq]
    change _ ≤ ε n * Analysis.CutoffProfile.evalue (ENNReal.ofReal (a n) * d)
    rw [hv]
    have hpos := (Analysis.CutoffProfile.mem_Icc (a n * d.toReal)).1
    have hscaled := mul_nonneg (hcore n) hpos
    change _ ≤ (deriv Analysis.CutoffProfile.value (a n * d.toReal)) ^ 2 * a n ^ 2 at hsq
    change g.inner x (gradientFun g (φ t) x) (gradientFun g (φ t) x) ≤
      ε n * Analysis.CutoffProfile.value (a n * d.toReal)
    change g.inner x (gradientFun g (φ t) x) (gradientFun g (φ t) x) ≤ _ at hsq
    dsimp only [ε]
    nlinarith only [hsq, hs, hscaled]
  · unfold parabolicOperatorWithDrift heatOperatorWithDrift
    rw [htime.derivWithin (uniqueDiffOn_Icc hT t ht)]
    have he : A * (a n * (2 * N * A ^ 2) + a n ^ 2) ≤ ε n :=
      le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg (a n)))
    apply le_trans _ he
    simpa only [laplacianAt, flowG, driftTerm, SolutionFamily.connection, map_zero, zero_apply,
      add_zero, div_one, zero_mul, N, A, S, Connection.LeviCivita_eq_leviCivitaConnectionOfMetric]
      using hpar

end
end BryantBlueprint.SphericalEnd
