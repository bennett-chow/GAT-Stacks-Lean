/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AbsoluteEnergyDefect
import RicciFlow.Bamler.Structure.AlmostRadialEnergySmall
import RicciFlow.Bamler.Structure.AlmostRadialGradientSecondSmall
import RicciFlow.Bamler.Structure.AlmostRadialFullDimensionParameters

/-! # Full-dimensional radial potential and gradient smallness

The final exponent-zero step after `eq_int_chi_X_small` in Bamler III.
The all-radius theorem has homogeneous radius degree four. The unit-radius
corollary matches `eq_almost_radial_5`; the printed all-radius gradient
normalization is a separate unresolved source-correspondence question.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual full-dimensional radial potential and its gradient energy
are small with homogeneous fourth-degree scaling on the original closed band. -/
theorem IsStrongSplittingMap.almostRadial_fullDimension_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialFullDimensionThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T r p y
    let F := fun t => ∫ x, (|q t x| + normGradSqFun (S.base.metric t) (q t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let β := ε / 2
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let Q := fun t x => normGradSqFun (g t) (q t) x
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  have hβ0 : 0 < β := half_pos hε.1
  have hβε : β ≤ ε := (half_lt_self hε.1).le
  have hβ1 := hβε.trans_lt hε.2
  have hspec := almostRadialFullDimensionThreshold_spec (Module.finrank ℝ E) Y hε.1
  have hsecond : δ ≤ almostRadialGradientSecondThreshold (Module.finrank ℝ E) β :=
    hsmall.trans hspec.2.2
  have hcap := hsecond.trans
    (almostRadialGradientSecondThreshold_spec (Module.finrank ℝ E) hβ0).2.1
  have hη0 : 0 < min β (1 / 8 : ℝ) := lt_min hβ0 (by norm_num)
  have hηβ : min β (1 / 8 : ℝ) ≤ β := min_le_left _ _
  have hη1 := hηβ.trans_lt hβ1
  have hηsq : (min β (1 / 8 : ℝ)) ^ 2 ≤ min β (1 / 8) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδβ : δ ≤ β := by linarith only [hcap, hηsq, hηβ, hη0]
  have hδε := hδβ.trans hβε
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hoβ := splitting_time_order (T := T) hβ0 hβ1 hr
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hβstart : splittingStart T β r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hβ0 hβε) (sq_nonneg r)) T
  have hβend : d ≤ splittingEnd T β r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hβε (sq_nonneg r)) T
  have hbefore : Icc s d ⊆ Ico a T :=
    fun t ht => ⟨(ha.trans hstart).trans ht.1, ht.2.trans_lt ho.2⟩
  have hys i := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have habs := abs_time_integrable_and_le_gradient_energy_defect hK hg
    (ha.trans hstart) ho.1.le ho.2 hTb p q hq (show (0 : ℝ) < 4 by norm_num)
  have hbQ := hy.almostRadial_gradient_energy_small hss hst hS hK hg ha hTb hflow
    ⟨hβ0, hβ1⟩ hsecond
  have hbD := hy.almostRadial_energy_defect_small hss hst hS hK hg ha hTb hflow
    ⟨hβ0, hβ1⟩ (hsmall.trans hspec.2.1) hanchor
  have hQb : A Q ≤ β * r ^ 4 := by
    apply le_trans ?_ hbQ.2
    exact intervalIntegral.integral_mono_interval (μ := volume) hβstart ho.1.le hβend
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => normGradSqFun_nonneg _ _ _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoβ.1.le).mpr hbQ.1)
  have hDb : A (fun t x => |Q t x - 4 * q t x|) ≤ β * r ^ 4 := by
    apply le_trans ?_ hbD.2
    exact intervalIntegral.integral_mono_interval (μ := volume) hβstart ho.1.le hβend
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoβ.1.le).mpr hbD.1)
  have hAb : A (fun t x => |q t x|) ≤ (ε / 4) * r ^ 4 :=
    habs.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hDb hQb)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)).trans_eq (by dsimp only [β]; ring))
  have htime := hbefore.trans Ico_subset_Icc_self
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn
  have hFc : ContinuousOn (Function.uncurry (fun t x => |q t x| + Q t x))
      (Icc s d ×ˢ univ) := hq.continuousOn.abs.add hQc
  have hFi := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime _ hFc
  have hUi := (intervalIntegrable_iff_integrableOn_Icc_of_le ho.1.le).mpr habs.1
  have hQi := (intervalIntegrable_iff_integrableOn_Icc_of_le ho.1.le).mpr
    (hbQ.1.mono_set (Icc_subset_Icc hβstart hβend))
  have hsum : A (fun t x => |q t x| + Q t x) = A (fun t x => |q t x|) + A Q := by
    calc
      _ = ∫ t in s..d, ((∫ x, |q t x| ∂ν t) + ∫ x, Q t x ∂ν t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ho.1.le] at ht
        let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
        have hi (f : ℝ → M → ℝ)
            (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
            Integrable (f t) (ν t) :=
          (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact integral_add (hi (fun t x => |q t x|) hq.continuousOn.abs) (hi Q hQc)
      _ = _ := intervalIntegral.integral_add hUi hQi
  refine ⟨hFi.integrableOn_Icc, ?_⟩
  change A (fun t x => |q t x| + Q t x) ≤ ε * r ^ 4
  rw [hsum]
  have hpos := mul_nonneg hε.1.le (pow_nonneg hr.le 4)
  dsimp only [β] at hQb
  nlinarith only [hAb, hQb, hpos]

/-- The fifth radial inequality at exponent zero and unit radius, with the
actual potential and original closed band. -/
theorem IsStrongSplittingMap.almostRadial_fifth_unit
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hss : IsAlmostSelfsimilar S K T δ 1 p) (hst : IsAlmostStatic S K T δ 1 p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialFullDimensionThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1 ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T 1 p y
    let F := fun t => ∫ x, (|q t x| + normGradSqFun (S.base.metric t) (q t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε 1) (splittingEnd T ε 1)) ∧
      (∫ t in (splittingStart T ε 1)..(splittingEnd T ε 1), F t) ≤ ε := by
  simpa only [one_pow, mul_one] using
    hy.almostRadial_fullDimension_energy_small hss hst hS hK hg ha hTb hflow hε hsmall hanchor

end RicciFlow.Bamler.Structure
