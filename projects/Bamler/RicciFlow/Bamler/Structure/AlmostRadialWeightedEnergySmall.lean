/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeightedEnergyBound
import RicciFlow.Bamler.Structure.AlmostRadialFullDimension
import RicciFlow.Analysis.Heat.Evolving.WeightedEnergyInterpolation

/-! # Weighted third and full-dimensional fifth radial inequalities

The same actual doubled-weight majorant and unweighted smallness drive both
conclusions. The fifth is literal at unit radius; its homogeneous all-radius
form remains distinct from the printed squared-gradient normalization.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem weighted_radial_density_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedEnergyThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hφ0 : ∀ u v : ℝ, 0 ≤ v → 0 ≤ φ (u, v))
    (hφbound : ∀ u v : ℝ, 0 ≤ v → φ (u, v) ≤ v + 4 * |u|)
    (hbase :
      let η := almostRadialWeightedEnergyTolerance (Module.finrank ℝ E) Y ε
      let q := almostRadialPotential S.base.metric K T r p y
      let F := fun t => ∫ x, φ (q t x, normGradSqFun (S.base.metric t) (q t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t
      IntegrableOn F (Icc (splittingStart T η r) (splittingEnd T η r)) ∧
        (∫ t in (splittingStart T η r)..(splittingEnd T η r), F t) ≤ η * r ^ 4) :
    let q := almostRadialPotential S.base.metric K T r p y
    let F := fun t => ∫ x, φ (q t x, normGradSqFun (S.base.metric t) (q t) x) *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  let g := S.base.metric
  let N := Module.finrank ℝ E
  let q := almostRadialPotential g K T r p y
  let Q := fun t x => normGradSqFun (g t) (q t) x
  let F := fun t x => φ (q t x, Q t x)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let A := fun (u : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, u t x ∂ν t
  let η := almostRadialWeightedEnergyTolerance N Y ε
  let C := almostRadialWeightedEnergyBound N Y ε
  have htol := almostRadialWeightedEnergyTolerance_spec N Y hε.1
  have hη0 : 0 < η := htol.1
  have hηε : η ≤ ε := htol.2.1
  have hη1 := hηε.trans_lt hε.2
  have hspec := almostRadialWeightedEnergyThreshold_spec N Y hε.1
  have hmoment : δ ≤ (min ε (1 / 8)) ^ 2 / 2 := hsmall.trans hspec.2.2.1
  have hdim := hsmall.trans hspec.2.1
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hθ0 : 0 < min ε (1 / 8 : ℝ) := lt_min hε.1 (by norm_num)
  have hθε : min ε (1 / 8 : ℝ) ≤ ε := min_le_left _ _
  have hθ1 := hθε.trans_lt hε.2
  have hθsq : (min ε (1 / 8 : ℝ)) ^ 2 ≤ min ε (1 / 8) := by
    nlinarith only [mul_nonneg hθ0.le (sub_nonneg.mpr hθ1.le)]
  have hδε : δ ≤ ε := by linarith only [hmoment, hθsq, hθε, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    hφ.comp_continuousOn (hq.continuousOn.prodMk hQc)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
        (prod_mono hbefore Subset.rfl)).continuousOn)
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x := hφ0 _ _ (normGradSqFun_nonneg _ _ _)
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := (Real.exp_pos _).le
  have hcs := weighted_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) ho.1.le ho.2 hTb p F w hFc hw
    (fun t _ x => hF0 t x) (fun t _ x => hw0 t x)
  have hw2 (t : ℝ) (x : M) : w t x ^ 2 =
      Real.exp (2 * α * kernelPotential g K t T p x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hM := hy.almostRadial_doubled_weight_majorant_integrable_and_le
    hss hS hK hg ha hTb hflow hε hmoment hdim hα hanchor
  have hF2c : ContinuousOn (Function.uncurry (fun t x => F t x * w t x ^ 2))
      (Icc s d ×ˢ univ) := hFc.mul (hw.pow 2)
  have hM2c : ContinuousOn
      (Function.uncurry (fun t x => (Q t x + 4 * |q t x|) * w t x ^ 2))
      (Icc s d ×ˢ univ) :=
    (hQc.add (continuousOn_const.mul hq.continuousOn.abs)).mul (hw.pow 2)
  have hFt := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime
    (fun t x => F t x * w t x ^ 2) hF2c
  have hMt := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime
    (fun t x => (Q t x + 4 * |q t x|) * w t x ^ 2) hM2c
  have hF2 : A (fun t x => F t x * w t x ^ 2) ≤ C * r ^ 4 := by
    apply le_trans _ hM.2
    have hcompare := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
      (hFt.intervalIntegrable_of_Icc ho.1.le) (hMt.intervalIntegrable_of_Icc ho.1.le)
      (fun t ht => ?_)
    · simpa only [hw2] using hcompare
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (u : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) : Integrable (u t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_mono (hi (fun t x => F t x * w t x ^ 2) hF2c)
      (hi (fun t x => (Q t x + 4 * |q t x|) * w t x ^ 2) hM2c)
      (fun x => mul_le_mul_of_nonneg_right
        (hφbound _ _ (normGradSqFun_nonneg _ _ _)) (sq_nonneg _))
  have hoη := splitting_time_order (T := T) hη0 hη1 hr
  have hU : A F ≤ η * r ^ 4 := by
    apply le_trans _ hbase.2
    exact intervalIntegral.integral_mono_interval (μ := volume)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T)
      ho.1.le (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
      (Filter.Eventually.of_forall (fun t => integral_nonneg (hF0 t)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hoη.1.le).mpr hbase.1)
  have hsqrt {z c : ℝ} (hc : 0 ≤ c) (hz : z ≤ c * r ^ 4) :
      Real.sqrt z ≤ Real.sqrt c * r ^ 2 := by
    apply (Real.sqrt_le_sqrt hz).trans_eq
    rw [Real.sqrt_mul hc, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  have hC0 : 0 ≤ C := almostRadialWeightedEnergyBound_nonneg N Y ε
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  calc
    _ ≤ (Real.sqrt η * r ^ 2) * (Real.sqrt C * r ^ 2) :=
      mul_le_mul (hsqrt hη0.le hU) (hsqrt hC0 hF2) (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt η * Real.sqrt C) * r ^ 4 := by ring
    _ ≤ ε * r ^ 4 := mul_le_mul_of_nonneg_right htol.2.2 (pow_nonneg hr.le 4)


/-- The third radial inequality with the full closed positive-exponent range,
actual integrability and all positive radii. -/
theorem IsStrongSplittingMap.almostRadial_weighted_energy_defect_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedEnergyThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T r p y
    let F := fun t => ∫ x,
      |normGradSqFun (S.base.metric t) (q t) x - 4 * q t x| *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  have htol := almostRadialWeightedEnergyTolerance_spec (Module.finrank ℝ E) Y hε.1
  have hspec := almostRadialWeightedEnergyThreshold_spec (Module.finrank ℝ E) Y hε.1
  have hbase := hy.almostRadial_energy_defect_small hss hst hS hK hg ha hTb hflow
    ⟨htol.1, htol.2.1.trans_lt hε.2⟩ (hsmall.trans hspec.2.2.2.1) hanchor
  apply weighted_radial_density_small hy hss hS hK hg ha hTb hflow hε hsmall hα hanchor
    (fun z => |z.2 - 4 * z.1|)
    ((continuous_snd.sub (continuous_const.mul continuous_fst)).abs)
    (fun _ _ _ => abs_nonneg _) _ hbase
  intro u v hv
  simpa only [abs_of_nonneg hv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    using abs_sub v (4 * u)

/-- Full-dimensional weighted radial energy with homogeneous fourth radius degree. -/
theorem IsStrongSplittingMap.almostRadial_weighted_fullDimension_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedEnergyThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T r p y
    let F := fun t => ∫ x,
      (|q t x| + normGradSqFun (S.base.metric t) (q t) x) *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  have htol := almostRadialWeightedEnergyTolerance_spec (Module.finrank ℝ E) Y hε.1
  have hspec := almostRadialWeightedEnergyThreshold_spec (Module.finrank ℝ E) Y hε.1
  have hbase := hy.almostRadial_fullDimension_energy_small hss hst hS hK hg ha hTb hflow
    ⟨htol.1, htol.2.1.trans_lt hε.2⟩ (hsmall.trans hspec.2.2.2.2) hanchor
  apply weighted_radial_density_small hy hss hS hK hg ha hTb hflow hε hsmall hα hanchor
    (fun z => |z.1| + z.2) (continuous_fst.abs.add continuous_snd)
    (fun u _ hv => add_nonneg (abs_nonneg u) hv) _ hbase
  intro u v _
  linarith only [abs_nonneg u]

/-- The literal fifth radial inequality at unit radius, with positive exponents. -/
theorem IsStrongSplittingMap.almostRadial_weighted_fifth_unit
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε α Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hss : IsAlmostSelfsimilar S K T δ 1 p) (hst : IsAlmostStatic S K T δ 1 p)
    (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedEnergyThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1 ^ 2) T p) :
    let q := almostRadialPotential S.base.metric K T 1 p y
    let F := fun t => ∫ x,
      (|q t x| + normGradSqFun (S.base.metric t) (q t) x) *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε 1) (splittingEnd T ε 1)) ∧
      (∫ t in (splittingStart T ε 1)..(splittingEnd T ε 1), F t) ≤ ε := by
  simpa only [one_pow, mul_one] using
    hy.almostRadial_weighted_fullDimension_energy_small hss hst hS hK hg ha hTb hflow
      hε hsmall hα hanchor

end RicciFlow.Bamler.Structure
