/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialTime
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # The weighted radial time error reduced to actual derivative errors

Bamler III `eq_partialt_f_W` and `eq_partialt_yi2`. The closed epsilon
band is strictly inside the original coordinate band before taking ordinary
time derivatives. No derivative or integrability budget is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual radial time derivative is integrable and bounded by four
times the weighted potential-time error plus the weighted coordinate-square sum.
The exponent is any real number; all integrability is derived on the compact band. -/
theorem IsStrongSplittingMap.almostRadial_weighted_time_defect_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ < ε) (hr : 0 < r) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let W := pointedNashEntropy g K (T - r ^ 2) T p
    let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
    let A := fun f => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x, f t x ∂ν t
    let F := fun t => ∫ x, |deriv (fun s => almostRadialPotential g K T r p y s x) t| *
      w t x ∂ν t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        4 * A (fun t x => |deriv (fun s =>
          (T - s) * (kernelPotential g K s T p x - W)) t| * w t x) +
        A (fun t x => (∑ i : Fin k, |deriv (fun s => y i s x ^ 2) t|) * w t x) := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let f := fun t => kernelPotential g K t T p
  let P := fun t x => (T - t) * sliceLaplacian g t (f t) x -
    (Module.finrank ℝ E : ℝ) / 2 -
    (perelmanDifferentialBracket (g t) (T - t) (f t) x - W)
  let C := fun i t x => 2 * y i t x * sliceLaplacian g t (y i t) x
  let D := fun t x => 4 * P t x - ∑ i : Fin k, C i t x
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let F := fun t => ∫ x, |deriv (fun u => almostRadialPotential g K T r p y u x) t| *
    w t x ∂ν t
  let FP := fun t => ∫ x, |P t x| * w t x ∂ν t
  let FC := fun t => ∫ x, (∑ i : Fin k, |C i t x|) * w t x ∂ν t
  have hs : splittingStart T δ r < s :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 hδ).mpr hδε) (sq_pos_of_pos hr)) T
  have hd : d < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hδε (sq_pos_of_pos hr)) T
  have hsubo : Icc s d ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hd⟩
  have hsub := hsubo.trans Ioo_subset_Icc_self
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s ≤ d := ho.1.le
  have htime : Icc s d ⊆ Ioo a T := fun t ht =>
    ⟨ha.trans_lt (hs.trans_le ht.1), ht.2.trans_lt ho.2⟩
  have htimec : Icc s d ⊆ Icc a T := htime.trans Ioo_subset_Icc_self
  have hm := hg.contMDiffOn.mono
    (prod_mono (htimec.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (htime.trans Ioo_subset_Ico_self) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hPc : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    (((continuousOn_const.sub continuousOn_fst).mul
      (contMDiffOn_laplacian_of_joint_metric_within_normed g (u := f) hm hf).continuousOn).sub
        continuousOn_const).sub
      ((kernelPotential_bracket_contMDiffOn_closed_band hK hg (ha.trans hs.le)
        ho.2 hTb p).continuousOn.sub continuousOn_const)
  have hCc (i : Fin k) : ContinuousOn (Function.uncurry (C i)) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul (hys i).continuousOn).mul
      (contMDiffOn_laplacian_of_joint_metric_within_normed g hm (hys i)).continuousOn
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul hPc).sub
      (continuousOn_finsetSum Finset.univ (fun i _ => hCc i))
  have hheat (t : ℝ) (ht : t ∈ Icc s d) (i : Fin k) (x : M) :=
    (hy.heat i t (hsub ht) x).hasDerivAt (Icc_mem_nhds (hsubo ht).1 (hsubo ht).2)
  have hPder (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      deriv (fun u => (T - u) * (f u x - W)) t = P t x := by
    have hp := (((hasDerivAt_id t).const_sub T).fun_mul
      ((kernelPotential_earlier_hasDerivAt S hS hflow hg hK (htime ht) hTb p x).sub_const W))
    have hp' : HasDerivAt (fun u => (T - u) * (f u x - W)) (P t x) t := by
      apply hp.congr_deriv
      dsimp only [P, f, g, id_eq]
      unfold perelmanDifferentialBracket sliceLaplacian
      field_simp [(sub_pos.mpr (htime ht).2).ne']
      ring
    exact hp'.deriv
  have hCder (t : ℝ) (ht : t ∈ Icc s d) (i : Fin k) (x : M) :
      deriv (fun u => y i u x ^ 2) t = C i t x := by
    simpa only [C, g, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_def]
      using ((hheat t ht i x).pow 2).deriv
  have hDder (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      deriv (fun u => almostRadialPotential g K T r p y u x) t = D t x := by
    have hh := (almostRadialPotential_hasDerivAt S hS hflow hg hK (htime ht) hTb
      (hheat t ht) r p x).deriv
    simpa only [D, P, C, f, g, W, Finset.mul_sum, mul_assoc] using hh
  have hmov (u : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, u t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hs.le).trans_lt (ho.1.trans ho.2)) hTb p htimec u hc
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hPw : ContinuousOn (Function.uncurry (fun t x => |P t x| * w t x))
      (Icc s d ×ˢ univ) := hPc.abs.mul hw
  have hCw : ContinuousOn (Function.uncurry (fun t x => (∑ i : Fin k, |C i t x|) * w t x))
      (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => (hCc i).abs)).mul hw
  have hDw : ContinuousOn (Function.uncurry (fun t x => |D t x| * w t x))
      (Icc s d ×ˢ univ) := hDc.abs.mul hw
  have hFc : ContinuousOn F (Icc s d) :=
    (hmov (fun t x => |D t x| * w t x) hDw).congr (fun t ht => by
      dsimp only [F]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun x => congrArg (fun z => |z| * w t x) (hDder t ht x)))
  have hPi := (hmov (fun t x => |P t x| * w t x) hPw).intervalIntegrable_of_Icc
    (μ := volume) hsd
  have hCi := (hmov (fun t x => (∑ i : Fin k, |C i t x|) * w t x) hCw).intervalIntegrable_of_Icc
    (μ := volume) hsd
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 4 * FP t + FC t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htimec ht).1 (htimec ht).2 hTb p
    have hi (u : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) : Integrable (u t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      F t = ∫ x, |D t x| * w t x ∂ν t := integral_congr_ae
        (Filter.Eventually.of_forall
          (fun x => congrArg (fun z => |z| * w t x) (hDder t ht x)))
      _ ≤ ∫ x, 4 * (|P t x| * w t x) + (∑ i : Fin k, |C i t x|) * w t x ∂ν t := by
        apply integral_mono (hi _ hDw) (((hi _ hPw).const_mul 4).add (hi _ hCw))
        intro x
        have htri : |D t x| ≤ 4 * |P t x| + ∑ i : Fin k, |C i t x| :=
          (abs_sub _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
            (Finset.abs_sum_le_sum_abs _ _))
        change |D t x| * w t x ≤
          4 * (|P t x| * w t x) + (∑ i : Fin k, |C i t x|) * w t x
        simpa only [w, add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right htri (Real.exp_pos (α * kernelPotential g K t T p x)).le
      _ = 4 * FP t + FC t := by
        rw [integral_add ((hi _ hPw).const_mul 4) (hi _ hCw), integral_const_mul]
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd
    (hFc.intervalIntegrable_of_Icc hsd) ((hPi.const_mul 4).add hCi) hp
  rw [intervalIntegral.integral_add (hPi.const_mul 4) hCi,
    intervalIntegral.integral_const_mul] at hb
  refine ⟨hFc.integrableOn_Icc, hb.trans_eq ?_⟩
  congr 1
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => congrArg (fun z => |z| * w t x) (hPder t ht' x).symm))
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards [] with x
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg abs (hCder t ht' i x).symm

end RicciFlow.Bamler.Structure
