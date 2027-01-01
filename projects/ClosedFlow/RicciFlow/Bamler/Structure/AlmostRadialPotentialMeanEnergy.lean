/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotentialMean
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMean
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment

/-! # Quantitative mean defect of the actual radial potential

Bamler III `eq_q_8nk`, with an explicit all-radius coefficient. The existing
Nash-stability producer requires positive tangent dimension; this hypothesis
is retained explicitly, unlike the dimension-unrestricted exact identity.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual signed spatial mean defect has an integrable absolute time
trace controlled by selfsimilar Nash stability and coordinate second moments. -/
theorem IsStrongSplittingMap.almostRadial_potential_mean_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let g := S.base.metric
    let F := fun t => |∫ x, 4 * almostRadialPotential g K T r p y t x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ))
      ∂conjugateKernelMeasure g K T p t|
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        δ * (32 * (1 + Y / ε) / ε ^ 2 + 16 * (k : ℝ) / ε) * r ^ 4 := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => |∫ x, 4 * q t x -
    8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν t|
  let B := fun i t => (∫ x, y i t x ^ 2 ∂ν t) - 2 * (T - t)
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let C := δ * (32 * (1 + Y / ε) / ε + 16 * (k : ℝ)) * r ^ 2
  have hε0 := hε.1
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hδε' : δ ≤ ε := by linarith only [hδε, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε') (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε' (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hoδ.2.le).trans hss.time_domain
  have hK' := hK.restrict hg ha (hstart.trans_lt (ho.1.trans ho.2)) hTb
  have hg' := hg.mono ha hTb
  have hY := hss.nash_lower_parameter_nonneg hS hK' hg' le_rfl le_rfl
    hflow hss.time_domain hanchor
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hfield : ContinuousOn
      (fun z : ℝ × M => 4 * q z.1 z.2 -
        8 * (T - z.1) * ((Module.finrank ℝ E : ℝ) - (k : ℝ))) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul hq.continuousOn).sub
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).mul continuousOn_const)
  have hFc : ContinuousOn F (Icc s d) :=
    (hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime
      (fun t x => 4 * q t x - 8 * (T - t) *
        ((Module.finrank ℝ E : ℝ) - (k : ℝ))) hfield).abs
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ C := by
    have hn := hss.centered_potential_mean_abs_le hS hK' hg' le_rfl le_rfl hflow
      hss.time_domain hε hδε' hanchor ht
    change |∫ x, kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)
      ∂ν t| ≤ 2 * δ * (1 + Y / ε) at hn
    rw [integral_centered_kernelPotential_eq_nash_sub hK' (hsub ht).1
      (hbefore ht).2 le_rfl p W] at hn
    have hb (i : Fin k) : |B i t| ≤ 4 * δ * r ^ 2 :=
      hy.second_moment_error_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
        hδ hε hδε hr ht i
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτU : T - t ≤ r ^ 2 / ε := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hsum : |∑ i : Fin k, B i t| ≤ (k : ℝ) * (4 * δ * r ^ 2) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (fun i _ => hb i)).trans_eq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hid := almostRadialPotential_mean_defect_eq hK hTb (hbefore ht)
      (fun i => continuousOn_univ.mp ((hys i).continuousOn.uncurry_left t ht)) r p
    change (∫ x, 4 * q t x - 8 * (T - t) *
      ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν t) =
      16 * (T - t) * (pointedNashEntropy g K t T p - W) - 4 * ∑ i, B i t at hid
    change |∫ x, 4 * q t x - 8 * (T - t) *
      ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν t| ≤ C
    rw [hid]
    calc
      _ ≤ |16 * (T - t) * (pointedNashEntropy g K t T p - W)| + |4 * ∑ i, B i t| :=
        abs_sub _ _
      _ = (16 * (T - t)) * |pointedNashEntropy g K t T p - W| + 4 * |∑ i, B i t| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hτ), abs_mul]
        norm_num
      _ ≤ (16 * (T - t)) * (2 * δ * (1 + Y / ε)) +
          4 * ((k : ℝ) * (4 * δ * r ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
          (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ ≤ (16 * (r ^ 2 / ε)) * (2 * δ * (1 + Y / ε)) +
          4 * ((k : ℝ) * (4 * δ * r ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτU (by norm_num)) (by positivity)) le_rfl
      _ = C := by dsimp only [C]; ring
  have hlen : d - s ≤ r ^ 2 / ε := by
    dsimp only [s, d, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    (hFc.intervalIntegrable_of_Icc ho.1.le) (intervalIntegrable_const (c := C)) hp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  refine ⟨hFc.integrableOn_Icc, hb.trans ?_⟩
  calc
    _ ≤ (r ^ 2 / ε) * C := mul_le_mul_of_nonneg_right hlen hC
    _ = _ := by dsimp only [C]; ring

end RicciFlow.Bamler.Structure
