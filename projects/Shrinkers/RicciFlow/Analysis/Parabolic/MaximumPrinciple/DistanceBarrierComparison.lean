/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.ExponentialCutoffSupport
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.CutoffComparison

/-! # Complete comparison from actual distance-barrier data -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Bounded comparison at the top face, using a continuous proper distance and
its scaled Calabi supports. The differential inequality is needed only where
the subsolution is positive. The actual-flow producer discharges the distance
and support hypotheses in the geometric application. -/
theorem bounded_subsolution_nonpos_of_distance_supports
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T n K B : ℝ} (hT : 0 ≤ T) (hn : 0 ≤ n) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (d : ℝ → M → ℝ) (O : M) (hdO : d T O = 0)
    (hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hproper : ∀ R : ℝ, 0 < R → ∃ A : Set M, IsCompact A ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ A, R ≤ d t x)
    (hsupport : ∀ t ∈ Ioc 0 T, ∀ x, 0 < d t x → ∃ ψ : ℝ → M → ℝ,
      ψ t x = Real.exp (K * t) * d t x ∧
      (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (univ : Set M)] (t, x),
        Real.exp (K * p.1) * d p.1 p.2 ≤ ψ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => ψ s x) (Icc 0 t) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ t) y) ∧
      MDiffAt (T% fun y => gradientFun (G.metric t) (ψ t) y) x ∧
      (G.metric t).inner x (gradientFun (G.metric t) (ψ t) x)
        (gradientFun (G.metric t) (ψ t) x) = Real.exp (2 * K * t) ∧
      -Real.exp (K * t) * (2 * n / d t x + n * Real.sqrt K) ≤
        parabolicOperatorWithDrift G t (fun _ y => (0 : TangentSpace I y)) ψ t x)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hus : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, 0 < u t x →
      parabolicOperatorWithDrift G t (fun _ y => (0 : TangentSpace I y)) u t x ≤ 0)
    (hub : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B) (hinit : ∀ x, u 0 x ≤ 0) :
    u T O ≤ 0 := by
  obtain ⟨C, hC, hprofile⟩ := DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_sq
  let F := fun a : ℝ => B * (distanceCutoffError n K T a +
    2 * (C * a ^ 2 * Real.exp (2 * K * T))) * T
  have hbound (a : ℝ) (ha : 0 < a) : u T O ≤ F a := by
    let χ := fun t x => DifferentialGeometry.Analysis.CutoffProfile.value
      (a * (Real.exp (K * t) * d t x))
    obtain ⟨A, hA, hout⟩ := hproper (2 / a) (div_pos (by norm_num) ha)
    have hsupp : ∀ t ∈ Icc 0 T, ∀ x ∉ A, χ t x = 0 := by
      intro t ht x hx
      apply DifferentialGeometry.Analysis.CutoffProfile.zero_of_two_le
      have hr := hout t ht x hx
      have hr0 : 0 ≤ d t x := (div_nonneg (by norm_num) ha.le).trans hr
      have hexp : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK ht.1)
      have hm := mul_le_mul_of_nonneg_right hexp hr0
      have hmul := mul_le_mul_of_nonneg_left hm ha.le
      have hrad := (div_le_iff₀ ha).mp hr
      nlinarith only [hmul, hrad]
    have hecont : Continuous (fun p : ℝ × M => Real.exp (K * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hχc : ContinuousOn (fun p : ℝ × M => χ p.1 p.2)
        (Icc 0 T ×ˢ (univ : Set M)) :=
      DifferentialGeometry.Analysis.CutoffProfile.contDiff.continuous.comp_continuousOn
        (continuousOn_const.mul (hecont.continuousOn.mul hd))
    have hδ := distanceCutoffError_nonneg (K := K) (T := T) hn ha.le
    have hε : 0 ≤ C * a ^ 2 * Real.exp (2 * K * T) := by positivity
    have hh := cutoff_subsolution_le_of_positive G (fun _ y => (0 : TangentSpace I y))
      hB (add_nonneg hδ (mul_nonneg (by norm_num) hε)) χ u A hA
      (fun _ _ _ => (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1) hsupp
      ((hχc.mul hu).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ A))) hu hut
      (fun t ht x => (hus t ht).mdifferentiable (by norm_num) x)
      (fun t ht x => (gradientFun_contMDiffAt_one (G.metric t)
        (hus t ht).contMDiffAt).mdifferentiableAt (by norm_num)) hPu hub
      (fun x => mul_nonpos_of_nonneg_of_nonpos
        (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1 (hinit x)) (fun t ht x _ _ => ?_)
    · have heq : χ T O = 1 := by
        dsimp only [χ]
        rw [hdO, mul_zero, mul_zero]
        exact DifferentialGeometry.Analysis.CutoffProfile.one_of_le_one (by norm_num)
      simpa only [heq, one_mul, F] using hh T ⟨hT, le_rfl⟩ O
    · have hdt : ContinuousWithinAt (fun p : ℝ × M => d p.1 p.2)
          (Icc 0 t ×ˢ (univ : Set M)) (t, x) :=
        (hd (t, x) ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩).mono
          (Set.prod_mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩) Set.Subset.rfl)
      obtain ⟨φ, he, hl, htime, hspace, hgrad, hop, hsq⟩ :=
        exponential_cutoff_lower_support G le_rfl hn hK hC ha hprofile d x hdt
          (hsupport t ht x)
      refine ⟨φ, he, hl, htime, hspace, hgrad,
        hop.trans (distanceCutoffError_mono_time hn hK ha.le ht.2), ?_⟩
      apply hsq.trans
      apply mul_le_mul_of_nonneg_right _ ?_
      · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C * a ^ 2)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      · rw [he]
        exact (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1
  have hF : Continuous F := by dsimp only [F, distanceCutoffError]; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [F, distanceCutoffError, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, add_zero] using hh
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  exact ge_of_tendsto hlim (hpos.mono fun a ha => hbound a ha)

end RicciFlow.Analysis.Parabolic
