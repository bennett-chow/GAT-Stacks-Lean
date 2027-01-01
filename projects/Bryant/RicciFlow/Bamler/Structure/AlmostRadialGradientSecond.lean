/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FirstFourthInterpolation
import RicciFlow.Bamler.Structure.AlmostRadialGradientFirstSmall
import RicciFlow.Bamler.Structure.AlmostRadialGradientFourth

/-! # Second radial-gradient moment from first and fourth moments

The interpolation step after `eq_int_chi_X_small` in Bamler III, with an
explicit cutoff and the homogeneous fourth-degree radius factor.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In full splitting dimension, the actual second radial-gradient moment
is bounded using a first-moment accuracy and any positive dimensionless cutoff. -/
theorem IsStrongSplittingMap.almostRadial_gradient_energy_interpolation_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε γ L r : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) (hγε : γ ≤ ε) (hL : 0 < L)
    (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2)
    (hfirst : δ ≤ almostRadialGradientFirstThreshold (Module.finrank ℝ E) γ) :
    let n := (Module.finrank ℝ E : ℝ)
    let C := 8192 * (n + 4) * (4 / ε ^ 3 + 4 / ε ^ 4 + n / (2 * ε ^ 3)) +
      401408 * n ^ 4 / ε ^ 3
    let F := fun t => ∫ x,
      normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (L * γ + C / L ^ 2) * r ^ 4 := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let n := (Module.finrank ℝ E : ℝ)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let Q := fun t x => normGradSqFun (g t) (q t) x
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  let C := 8192 * (n + 4) * (4 / ε ^ 3 + 4 / ε ^ 4 + n / (2 * ε ^ 3)) +
    401408 * n ^ 4 / ε ^ 3
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hη0 : 0 < min ε (1 / 8 : ℝ) := lt_min hε.1 (by norm_num)
  have hηε : min ε (1 / 8 : ℝ) ≤ ε := min_le_left _ _
  have hη1 := hηε.trans_lt hε.2
  have hηsq : (min ε (1 / 8 : ℝ)) ^ 2 ≤ min ε (1 / 8) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hηsq, hηε, hη0]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hbefore : Icc s d ⊆ Ico a T :=
    fun t ht => ⟨(ha.trans hstart).trans ht.1, ht.2.trans_lt ho.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (hbefore.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hTb)))
      Subset.rfl)
  have hys i := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm
      (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p)).continuousOn
  have hQ0 (t : ℝ) (x : M) : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
  have htwo (t : ℝ) (x : M) : Real.sqrt (Q t x) ^ 2 = Q t x :=
    Real.sq_sqrt (hQ0 t x)
  have hfour (t : ℝ) (x : M) : Real.sqrt (Q t x) ^ 4 = Q t x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, htwo]
  have hi := second_moment_time_integrable_and_le_first_fourth hK hg
    (ha.trans hstart) ho.1.le ho.2 hTb p (fun t x => Real.sqrt (Q t x))
    hQc.sqrt (mul_pos hL hr)
  simp_rw [htwo, hfour, abs_of_nonneg (Real.sqrt_nonneg _)] at hi
  have hγ1 := hγε.trans_lt hε.2
  have hoγ := splitting_time_order (T := T) hγ hγ1 hr
  have hγstart : splittingStart T γ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγε) (sq_nonneg r)) T
  have hγend : d ≤ splittingEnd T γ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hγε (sq_nonneg r)) T
  have hb1 := hy.almostRadial_gradient_l1_small hss hst hS hK hg ha hTb hflow
    ⟨hγ, hγ1⟩ hfirst
  have hfirstBound : A (fun t x => Real.sqrt (Q t x)) ≤ γ * r ^ 3 := by
    apply le_trans ?_ hb1.2
    exact intervalIntegral.integral_mono_interval (μ := volume) hγstart ho.1.le hγend
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => Real.sqrt_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoγ.1.le).mpr hb1.1)
  have hb4 := hy.almostRadial_gradient_fourth_integrable_and_le hss hst hS hK hg ha hTb
    hflow hε hsmall
  have hδ1 := hss.epsilon_lt_one.le
  have h3 : 4 * δ / ε ^ 3 ≤ 4 / ε ^ 3 :=
    div_le_div_of_nonneg_right (by linarith only [hδ1]) (pow_nonneg hε.1.le 3)
  have h4 : 4 * δ / ε ^ 4 ≤ 4 / ε ^ 4 :=
    div_le_div_of_nonneg_right (by linarith only [hδ1]) (pow_nonneg hε.1.le 4)
  have hfourthBound : A (fun t x => Q t x ^ 2) ≤ C * r ^ 6 := by
    apply hb4.2.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 6)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h3 h4) le_rfl) (by positivity : 0 ≤ 8192 * (n + 4))) le_rfl
  refine ⟨hi.1, hi.2.trans ?_⟩
  calc
    _ ≤ (L * r) * (γ * r ^ 3) + (L * r)⁻¹ ^ 2 * (C * r ^ 6) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirstBound (mul_pos hL hr).le)
        (mul_le_mul_of_nonneg_left hfourthBound (sq_nonneg _))
    _ = _ := by dsimp only [C, n]; field_simp

end RicciFlow.Bamler.Structure
