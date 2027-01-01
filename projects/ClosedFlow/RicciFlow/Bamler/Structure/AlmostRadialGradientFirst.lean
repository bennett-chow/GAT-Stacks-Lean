/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FullFrameGradient
import RicciFlow.Bamler.Structure.AlmostRadialGradientEnergy
import RicciFlow.Bamler.Structure.AlmostRadialPairingSmall
import RicciFlow.Bamler.Structure.WeakSplittingGramSum

/-! # First moment of the actual radial gradient in full splitting dimension

The continuous full-frame reduction in Bamler III after
`eq_int_chi_X_small`, with actual Gram and pairing error estimates.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Full splitting dimension gives an integrable first radial-gradient moment,
controlled by the actual splitting accuracy and a chosen pairing accuracy. -/
theorem IsStrongSplittingMap.almostRadial_gradient_l1_quantitative_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε γ r : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) (hγε : γ ≤ ε)
    (hsmall : δ ≤ (min ε (1 / 4)) ^ 2 / 2)
    (hpair : δ ≤ almostRadialPairingThreshold (Module.finrank ℝ E)
      (γ / ((Module.finrank ℝ E : ℝ) + 1))) :
    let n := (Module.finrank ℝ E : ℝ)
    let F := fun t => ∫ x, Real.sqrt
      (normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (Real.sqrt 2 * γ + Real.sqrt (2 * n ^ 2 * δ) *
          Real.sqrt ((32 * (n / 2 + δ / ε) + 192 * n ^ 2) / ε ^ 2)) * r ^ 3 := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let n := (Module.finrank ℝ E : ℝ)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let Q := fun t x => normGradSqFun (g t) (q t) x
  let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let G := fun t x => ∑ i, ∑ j,
    |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
      (if i = j then 1 else 0)|
  let A := fun (f : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, f t x ∂ν t
  let C := (32 * (n / 2 + δ / ε) + 192 * n ^ 2) / ε ^ 2
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hε0 := hε.1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hη0 : 0 < min ε (1 / 4 : ℝ) := lt_min hε.1 (by norm_num)
  have hηε : min ε (1 / 4 : ℝ) ≤ ε := min_le_left _ _
  have hη1 := hηε.trans_lt hε.2
  have hηsq : (min ε (1 / 4 : ℝ)) ^ 2 ≤ min ε (1 / 4) := by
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
  have hys i := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hfull := full_frame_gradient_l1_integrable_and_le hK hg (ha.trans hstart) ho.1.le
    ho.2 hTb q y (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p) hys (by simp) p
  have hw := hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr
  have hGram := hw.gram_sum_integrable_and_le_subband hK hg ha hTb
    ⟨hδ, hss.epsilon_lt_one⟩
      hr hstart ho.1.le hend
  have hG : A G ≤ n ^ 2 * δ * r ^ 2 := hGram.2
  have hE := hy.almostRadial_gradient_energy_integrable_and_le hss hS hK hg ha hTb
    ((Ioo_subset_Ioo ha le_rfl).trans hflow) hε hsmall
  have hQ : A Q ≤ C * r ^ 4 := hE.2.trans_eq (by dsimp only [C, n]; ring)
  have hγ1 := hγε.trans_lt hε.2
  have hoγ := splitting_time_order (T := T) hγ hγ1 hr
  have hγstart : splittingStart T γ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγε) (sq_nonneg r)) T
  have hγend : d ≤ splittingEnd T γ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hγε (sq_nonneg r)) T
  have hPγ := hy.almostRadial_pairing_sum_l1_small hss hst hS hK hg ha hTb hflow
    ⟨hγ, hγ1⟩ hpair
  have hP : (∑ i, A (fun t x => |P i t x|)) ≤ γ * r ^ 3 := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hPγ.2
    exact intervalIntegral.integral_mono_interval (μ := volume) hγstart ho.1.le hγend
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoγ.1.le).mpr (hPγ.1 i))
  have herror : Real.sqrt (2 * A G) * Real.sqrt (A Q) ≤
      (Real.sqrt (2 * n ^ 2 * δ) * Real.sqrt C) * r ^ 3 := by
    calc
      _ ≤ Real.sqrt (2 * (n ^ 2 * δ * r ^ 2)) * Real.sqrt (C * r ^ 4) :=
        mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG (by norm_num)))
          (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [show 2 * (n ^ 2 * δ * r ^ 2) = (2 * n ^ 2 * δ) * r ^ 2 by ring,
          Real.sqrt_mul (by positivity : 0 ≤ 2 * n ^ 2 * δ), Real.sqrt_sq hr.le,
          show C * r ^ 4 = C * (r ^ 2) ^ 2 by ring,
          Real.sqrt_mul hC, Real.sqrt_sq (sq_nonneg r)]
        ring
  refine ⟨hfull.1, hfull.2.trans ?_⟩
  calc
    _ ≤ Real.sqrt 2 * (γ * r ^ 3) +
        (Real.sqrt (2 * n ^ 2 * δ) * Real.sqrt C) * r ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)) herror
    _ = _ := by dsimp only [C]; ring

end RicciFlow.Bamler.Structure
