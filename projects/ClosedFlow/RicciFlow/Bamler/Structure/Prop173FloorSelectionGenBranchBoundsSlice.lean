/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingRelativeEnergy
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-! # Row slice energies of a strong splitting map, for any number of coordinates

Bamler III, arXiv:2009.03243v2, `Prop_properties_splitting_map` and the old-time energy
premise of `Lem_transformation_estimates`. For an actual strong map `w` with `k`
coordinates, tolerance `η` and scale `r`, every fixed real combination
`u = Σ_j a_j w_j` is caloric, its integrated gradient energy is antitone in time, and its
band deviation from `|a|²` is at most `(Σ_j |a_j|)² η r² ≤ k |a|² η r²`. Hence at an interior
slice `t` the energy of `u` is at most `|a|² (1 + k η r² / (t - start))`. This is the
operator-norm slice Gram bound used for `l + 1` coordinates; for at most two coordinates the
cruder `IsStrongSplittingMap.relative_matrix_slice_energy_lt` suffices.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Row slice energy of a matrix action on a strong map.** At an interior time `t` of the
band of an actual `η`-strong map `y` with `k` coordinates, row `i` of `A y` has gradient
energy at most `(Σ_j A_ij²) (1 + k η r² / (t - start))`. -/
theorem IsStrongSplittingMap.linearAction_slice_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T η r t : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T η r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T η r) (splittingEnd T η r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T η r) (splittingEnd T η r) ⊆ J.carrier)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (ht : t ∈ Ioo (splittingStart T η r) (splittingEnd T η r))
    (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    (∫ x, normGradSqFun (S.base.metric t) (splittingLinearAction A y i t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      (∑ j, A i j ^ 2) * (1 + k * η * r ^ 2 / (t - splittingStart T η r)) := by
  classical
  let s := splittingStart T η r
  let d := splittingEnd T η r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let u := splittingLinearAction A y i
  let G := fun (l m : Fin k) (t : ℝ) (x : M) =>
    (g t).inner x (gradientFun (g t) (y l t) x) (gradientFun (g t) (y m t) x)
  let δf := fun (l m : Fin k) => (if l = m then 1 else 0 : ℝ)
  let h := fun (l m : Fin k) (t : ℝ) => ∫ x, |G l m t x - δf l m| ∂ν t
  let F := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
  let c := ∑ j, A i j ^ 2
  have horder := splitting_time_order (T := T) hη.1 hη.2 hr
  have hsd : s < d := horder.1
  have hdT : d < T := horder.2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨ha.trans ht.1, ht.2.trans hdT.le⟩
  have haT : a < T := ha.trans_lt (hsd.trans hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  obtain ⟨hus, huh⟩ := splittingLinearAction_smooth_heatWithin g (Icc s d) k y A
    hy.smooth hy.heat
  have hG (l m : Fin k) : ContinuousOn (Function.uncurry (G l m)) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (y l) (y m) (hy.smooth l) (hy.smooth m)
  have hE : ContinuousOn (Function.uncurry (fun t x => normGradSqFun (g t) (u t) x))
      (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric (hus i)).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ hE
  have hhc (l m : Fin k) : ContinuousOn (h l m) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (((hG l m).sub continuousOn_const).abs)
  have hanti : AntitoneOn F (Icc s d) :=
    conjugate_heat_gradient_energy_antitoneOn S hS hK hg ha hdT hTb hflow hcarrier p u
      (hus i) (fun t ht x =>
        (huh i t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hc : c = ∑ l, ∑ m, A i l * A i m * δf l m := by
    simp only [δf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      c, sq]
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
      |F t - c| ≤ ∑ l, ∑ m, (|A i l| * |A i m|) * h l m t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hdiff (j : Fin k) (x : M) : MDifferentiableAt I 𝓘(ℝ) (y j t) x :=
      (splitting_component_contMDiff (hy.smooth j) ht).mdifferentiableAt (by simp)
    have hsum : u t = ∑ m, A i m • y m t := by
      ext z
      simp [u, splittingLinearAction]
    have hpt (x : M) : normGradSqFun (g t) (u t) x =
        ∑ l, ∑ m, A i l * A i m * G l m t x := by
      change (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) = _
      rw [hsum]
      exact gradient_pairing_sum_smul (g t) (fun l => hdiff l x) (fun l => hdiff l x)
        (A i) (A i)
    have hiE : Integrable (fun x => normGradSqFun (g t) (u t) x) (ν t) :=
      (continuousOn_univ.mp (hE.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiG (l m : Fin k) : Integrable (fun x => |G l m t x - δf l m|) (ν t) := by
      have hc' : ContinuousOn (Function.uncurry fun t x => |G l m t x - δf l m|)
          (Icc s d ×ˢ univ) := ((hG l m).sub continuousOn_const).abs
      exact (continuousOn_univ.mp (hc'.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq : F t - c = ∫ x, (normGradSqFun (g t) (u t) x - c) ∂ν t := by
      rw [integral_sub hiE (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul, F]
    have hx (x : M) : |normGradSqFun (g t) (u t) x - c| ≤
        ∑ l, ∑ m, (|A i l| * |A i m|) * |G l m t x - δf l m| := by
      have hd : normGradSqFun (g t) (u t) x - c =
          ∑ l, ∑ m, A i l * A i m * (G l m t x - δf l m) := by
        rw [hpt, hc, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [abs_mul, abs_mul]
    have hiS : Integrable (fun x => ∑ l, ∑ m, (|A i l| * |A i m|) * |G l m t x - δf l m|)
        (ν t) :=
      integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
        (hiG l m).const_mul _
    rw [heq]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (hiE.sub (integrable_const c)).abs hiS hx).trans_eq ?_
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
      (hiG l m).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => (hiG l m).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
  have hweak := hy.isWeakSplittingMap hη.1 hη.2 hr
  have hgram (l m : Fin k) : (∫ t in s..d, h l m t) ≤ η * r ^ 2 :=
    hweak.gram_integral_le hK hg ha hTb hη.1 hη.2 hr l m
  have hbound : (∫ t in s..d, |F t - c|) ≤ (k : ℝ) * c * η * r ^ 2 := by
    have hrow (l : Fin k) : ContinuousOn (fun t => ∑ m, (|A i l| * |A i m|) * h l m t)
        (Icc s d) :=
      continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (hhc l m)
    have hii (l m : Fin k) : IntervalIntegrable (fun t => (|A i l| * |A i m|) * h l m t)
        volume s d :=
      (continuousOn_const.mul (hhc l m)).intervalIntegrable_of_Icc hsd.le
    have hLc : ContinuousOn (fun t => |F t - c|) (Icc s d) := (hFc.sub continuousOn_const).abs
    have hRc : ContinuousOn (fun t => ∑ l, ∑ m, (|A i l| * |A i m|) * h l m t) (Icc s d) :=
      continuousOn_finsetSum _ fun l _ => hrow l
    have hle := intervalIntegral.integral_mono_on (μ := volume) hsd.le
      (hLc.intervalIntegrable_of_Icc hsd.le) (hRc.intervalIntegrable_of_Icc hsd.le) hpoint
    rw [intervalIntegral.integral_finsetSum fun l _ =>
      (hrow l).intervalIntegrable_of_Icc hsd.le] at hle
    have hsum : (∑ l, ∫ t in s..d, ∑ m, (|A i l| * |A i m|) * h l m t) ≤
        ∑ l, ∑ m, (|A i l| * |A i m|) * (η * r ^ 2) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [intervalIntegral.integral_finsetSum fun m _ => hii l m]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgram l m) (by positivity)
    have hcs : (∑ l, |A i l|) ^ 2 ≤ (k : ℝ) * c := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => |A i l|)
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs, c] using h1
    have hfac : (∑ l, ∑ m, (|A i l| * |A i m|) * (η * r ^ 2)) =
        (∑ l, |A i l|) ^ 2 * (η * r ^ 2) := by
      rw [pow_two (∑ l, |A i l|), Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    have hηr : 0 ≤ η * r ^ 2 := by have := hη.1; positivity
    calc (∫ t in s..d, |F t - c|) ≤ _ := hle
      _ ≤ _ := hsum
      _ = _ := hfac
      _ ≤ (k : ℝ) * c * (η * r ^ 2) := mul_le_mul_of_nonneg_right hcs hηr
      _ = _ := by ring
  have hres := (antitoneOn_bounds_of_integral_abs_le hanti hFc ht.1 ht.2 hbound).2
  calc (∫ x, normGradSqFun (S.base.metric t) (splittingLinearAction A y i t) x
        ∂conjugateKernelMeasure S.base.metric K T p t) = F t := rfl
    _ ≤ c + (k : ℝ) * c * η * r ^ 2 / (t - s) := hres
    _ = _ := by ring

end RicciFlow.Bamler.Structure
