/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.ExponentialCutoffSupport
import RicciFlow.Analysis.Parabolic.LiYau.QuadraticCutoff
import RicciFlow.Analysis.Parabolic.LiYau.DriftCutoff

/-! # Quadratic comparison from complete distance barriers -/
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

/-- Actual distance barriers remove the compact cutoff from the quadratic
comparison. Neither the unknown nor the logarithmic drift needs a global bound. -/
theorem quadratic_subsolution_le_of_distance_supports
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (V : ℝ → (x : M) → TangentSpace I x)
    {T m n K D : ℝ} (hT : 0 ≤ T) (hm : 0 ≤ m) (hn : 0 < n)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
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
      -Real.exp (K * t) * (2 * m / d t x + m * Real.sqrt K) ≤
        parabolicOperatorWithDrift G t (fun _ y => (0 : TangentSpace I y)) ψ t x)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hus : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, D < u t x →
      8 * n * t * parabolicOperatorWithDrift G t (fun s y => (-2 : ℝ) • V s y) u t x ≤
        8 * n * u t x - (u t x) ^ 2 -
          4 * t * u t x * (G.metric t).inner x (V t x) (V t x))
    (hinit : ∀ x, u 0 x ≤ 0) : u T O ≤ max D (8 * n) := by
  obtain ⟨C, hC, hprofile⟩ := DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_sq
  let F := fun a : ℝ => max D (8 * n * (1 + T * distanceCutoffError m K T a +
    (2 + 2 * n) * T * (C * a ^ 2 * Real.exp (2 * K * T))))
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
    have hδ := distanceCutoffError_nonneg (K := K) (T := T) hm ha.le
    have hε : 0 ≤ C * a ^ 2 * Real.exp (2 * K * T) := by positivity
    have hh := quadratic_cutoff_subsolution_le G (fun s y => (-2 : ℝ) • V s y)
      hn hD hδ hε χ u (fun t x => (G.metric t).inner x (V t x) (V t x)) A hA
      (fun _ _ _ => DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _) hsupp
      ((hχc.mul hu).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ A))) hu hut
      (fun t ht x => (hus t ht).mdifferentiable (by norm_num) x)
      (fun t ht x => (gradientFun_contMDiffAt_one (G.metric t)
        (hus t ht).contMDiffAt).mdifferentiableAt (by norm_num)) hPu
      (fun x => mul_nonpos_of_nonneg_of_nonpos
        (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1 (hinit x))
      (fun t ht x hχpos _ => ?_)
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
        exponential_cutoff_lower_support G le_rfl hm hK hC ha hprofile d x hdt
          (hsupport t ht x)
      have hsq' : (G.metric t).inner x (gradientFun (G.metric t) (φ t) x)
          (gradientFun (G.metric t) (φ t) x) ≤
            C * a ^ 2 * Real.exp (2 * K * T) * φ t x := by
        apply hsq.trans
        apply mul_le_mul_of_nonneg_right _ ?_
        · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C * a ^ 2)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        · rw [he]
          exact (DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _).1
      refine ⟨φ, he, hl, htime, hspace, hgrad, ?_, hsq'⟩
      exact logarithmic_drift_cutoff_error G V φ t t x hn (he.symm ▸ hχpos)
        (hop.trans (distanceCutoffError_mono_time hm hK ha.le ht.2)) hsq'
  have hF : Continuous F := by dsimp only [F, distanceCutoffError]; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (max D (8 * n))) := by
    have hh : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [F, distanceCutoffError, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, add_zero, mul_one] using hh
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  exact ge_of_tendsto hlim (hpos.mono fun a ha => hbound a ha)

end RicciFlow.Analysis.Parabolic
