/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.LaterSelfsimilarIntegralTransfer
import RicciFlow.Bamler.Structure.AlmostRadialConstruction
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative

/-! # Radial errors at an earlier pole

The orientation needed in Bamler III, Prop_extending_splitting_maps_almost_radial:
the earlier pole's measure is controlled by an exponential weight of the later
selfsimilar pole. No selfsimilarity of the earlier pole is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff NNReal ENNReal BigOperators
namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem radial_error_continuity
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ < ε) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let B := Icc (splittingStart T ε r) (splittingEnd T ε r)
    ContinuousOn (fun z : ℝ × M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (q z.1) z.2 - (2 : ℝ) •
        (metricTensor0S (g z.1) z.2 - ∑ i : Fin k,
          (differential1FormFun (I := I) (y i z.1) z.2).product
            (differential1FormFun (I := I) (y i z.1) z.2)))) (B ×ˢ univ) ∧
      (∀ i, ContinuousOn (fun z : ℝ × M => |(g z.1).inner z.2
        (gradientFun (g z.1) (q z.1) z.2)
        (gradientFun (g z.1) (y i z.1) z.2)|) (B ×ˢ univ)) ∧
      ContinuousOn (fun z : ℝ × M => |normGradSqFun (g z.1) (q z.1) z.2 -
        4 * q z.1 z.2|) (B ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × M => |deriv (fun t => q t z.2) z.1|) (B ×ˢ univ) := by
  dsimp only
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let Bδ := Icc (splittingStart T δ r) (splittingEnd T δ r)
  let Bε := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hr := hss.radius_pos
  have hδ := hss.epsilon_pos
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hoε := splitting_time_order (T := T) hε.1 hε.2 hr
  have hs : splittingStart T δ r < splittingStart T ε r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right ((inv_lt_inv₀ hε.1 hδ).mpr hδε)
      (sq_pos_of_pos hr)) T
  have hd : splittingEnd T ε r < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hδε (sq_pos_of_pos hr)) T
  have hsubo : Bε ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hd⟩
  have hsub : Bε ⊆ Bδ := hsubo.trans Ioo_subset_Icc_self
  have htime : Bδ ⊆ Ico a T := fun t ht => ⟨ha.trans ht.1, ht.2.trans_lt hoδ.2⟩
  have hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Bδ ×ˢ univ) :=
    almostRadialPotential_contMDiffOn hK hTb htime hy.smooth r p
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Bδ ⊆ Icc a b from fun t ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩) Subset.rfl)
  have hH := almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg
    ha hoδ.1 hoδ.2 hTb
    (fun t ht => hss.time_domain ⟨ht.1, ht.2.trans hoδ.2.le⟩) hy.smooth r p
  have hP (i : Fin k) := (gradient_pairing_continuousOn_family g hm q (y i) hq
    (hy.smooth i)).abs
  have hE : ContinuousOn (fun z : ℝ × M =>
      |normGradSqFun (g z.1) (q z.1) z.2 - 4 * q z.1 z.2|) (Bδ ×ˢ univ) :=
    ((gradient_norm_sq_continuousOn_family g hm q hq).sub
    (continuousOn_const.mul hq.continuousOn)).abs
  have hqOpen := hq.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hD := (ChartedSpace.contMDiffOn_time_derivative isOpen_Ioo 0
    (hqOpen.of_le (by simp))).continuousOn.abs
  exact ⟨hH.mono (prod_mono hsub Subset.rfl),
    fun i => (hP i).mono (prod_mono hsub Subset.rfl),
    hE.mono (prod_mono hsub Subset.rfl), hD.mono (prod_mono hsubo Subset.rfl)⟩

/-- The four actual radial errors transfer to any earlier pole on a common
closed subband. The original strong coordinates, selfsimilar/static pole and
Nash anchor produce the small errors; no transferred budgets are inputs. -/
theorem IsStrongSplittingMap.almostRadial_errors_at_earlier_pole
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U δ ε r Y D β θ w s d : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β) (hθ : θ ∈ Ioo (0 : ℝ) 1) (horder : U ≤ T)
    (hsmall : δ ≤ min (crossPoleTransferThreshold (Module.finrank ℝ E) (Y + 1) D β θ)
      (almostRadialThreshold (Module.finrank ℝ E) Y ε))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - U| ≤ β⁻¹ * r ^ 2) (hw : w ∈ Icc (U - β⁻¹ * r ^ 2) U) (z : M)
    (hsd : s ≤ d) (hband : Icc s d ⊆ Icc (U - r ^ 2) (U - θ * r ^ 2))
    (hsource : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let ho := splitting_time_order (T := T) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
    let hδβ := (hsmall.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ.1).2.1
    let hw' := distanceExpansion_initial_time_valid hβ hss.epsilon_pos hδβ ha hsep
      (by simpa only [min_eq_right horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 (horder.trans hTb) z)).toReal
        ≤ D * r →
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let Hq := fun t => ∫ x, normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x))) ∂ν t
    let Pq := fun i t => ∫ x, |(g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)| ∂ν t
    let Eq := fun t => ∫ x, |normGradSqFun (g t) (q t) x - 4 * q t x| ∂ν t
    let Dq := fun t => ∫ x, |deriv (fun v => q v x) t| ∂ν t
    let A := fun F => ∫ t in s..d, F t
    let C := crossPoleTransferBound (Module.finrank ℝ E) (Y + 1) D β θ
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc s d ×ˢ univ) ∧
      IntegrableOn Hq (Icc s d) ∧ (∀ i, IntegrableOn (Pq i) (Icc s d)) ∧
      IntegrableOn Eq (Icc s d) ∧ IntegrableOn Dq (Icc s d) ∧
      r⁻¹ ^ 2 * A Hq ≤ C * ε ∧ (∑ i : Fin k, r⁻¹ ^ 3 * A (Pq i)) ≤ C * ε ∧
      r⁻¹ ^ 4 * A Eq ≤ C * ε ∧ r⁻¹ ^ 2 * A Dq ≤ C * ε := by
  classical
  dsimp only
  intro hW
  let n := Module.finrank ℝ E
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let α := crossPoleTransferExponent n
  let weight := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let μ := fun t => conjugateKernelMeasure g K T p t
  let ν := fun t => conjugateKernelMeasure g K U z t
  let C := crossPoleTransferBound n (Y + 1) D β θ
  let Bs := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let H := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
      (differential1FormFun (I := I) (y i t) x).product
        (differential1FormFun (I := I) (y i t) x)))
  let P := fun i t x => |(g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)|
  let E := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
  let Dt := fun t x => |deriv (fun v => q v x) t|
  let source := fun F : ℝ → M → ℝ =>
    ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x, weight t x * F t x ∂μ t
  let target := fun F : ℝ → M → ℝ => ∫ t in s..d, ∫ x, F t x ∂ν t
  have htr := hsmall.trans (min_le_left _ _)
  have hrad := hsmall.trans (min_le_right _ _)
  have hC : 0 ≤ C := (crossPoleTransferBound_pos _ _ _ _ _).le
  have ho := splitting_time_order (T := T) hε.1 hε.2 hss.radius_pos
  have hδε : δ < ε := by
    let η := min (min ε ε⁻¹) (1 / 2)
    have hη : 0 < η := lt_min (lt_min hε.1 (inv_pos.mpr hε.1)) (by norm_num)
    have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hc := (hrad.trans (almostRadialThreshold_spec n Y hε.1).2.2.2.2).trans
      (almostRadialWeightedTimeThreshold_spec n Y hη).2.2.1
    have hm0 : 0 < min η (1 / 32) := lt_min hη (by norm_num)
    have hmη : min η (1 / 32) ≤ η := min_le_left _ _
    have hm1 := hmη.trans_lt hη1
    have hsq : (min η (1 / 32)) ^ 2 ≤ min η (1 / 32) := by
      nlinarith only [mul_nonneg hm0.le (sub_nonneg.mpr hm1.le)]
    linarith only [hc, hsq, hmη, hηε, hε.1]
  have hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((n : ℝ) + 2))) :=
    ⟨(crossPoleTransferExponent_spec n).1.1.le, (crossPoleTransferExponent_spec n).2⟩
  have hR := hy.almostRadial_homogeneous_estimates hss hst hS hK hg ha hTb hflow
    hε.1 hrad hα hanchor
  rw [uIcc_of_le ho.1.le] at hR
  obtain ⟨hq, hHi, hPi, hEi, hDi, hHb, hPb, hEb, hDb, _⟩ := hR
  obtain ⟨hHc, hPc, hEc, hDc⟩ := radial_error_continuity hy hss hS hK hg ha hTb hε hδε
  have transfer (F : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry F) (Bs ×ˢ univ))
      (h0 : ∀ t x, 0 ≤ F t x)
      (hi : IntegrableOn (fun t => ∫ x, weight t x * F t x ∂μ t) Bs) :
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) ∧ target F ≤ C * source F := by
    have hh := hss.conjugate_integral_at_earlier_pole_le_weighted hS hK hg ha hTb hflow
      hβ hθ horder htr hanchor hsep hw z hsd hband F
      (hc.mono (prod_mono hsource Subset.rfl)) (fun t _ x => h0 t x) hW
    refine ⟨hh.1, hh.2.2.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact intervalIntegral.integral_mono_interval
      (hsource (left_mem_Icc.mpr hsd)).1 hsd (hsource (right_mem_Icc.mpr hsd)).2
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x =>
        mul_nonneg (Real.exp_pos _).le (h0 t x))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ho.1.le).mpr hi)
  have hH := transfer H hHc (fun t x => normSq0S_nonneg _ _ _ _) (by
    simpa only [H, weight, μ, g, q, α, n, mul_comm] using hHi)
  have hP (i : Fin k) := transfer (P i) (hPc i) (fun _ _ => abs_nonneg _) (hPi i)
  have hE := transfer E hEc (fun _ _ => abs_nonneg _) (by
    simpa only [E, weight, μ, g, q, α, n, mul_comm] using hEi)
  have hD := transfer Dt hDc (fun _ _ => abs_nonneg _) (by
    simpa only [Dt, weight, μ, g, q, α, n, mul_comm] using hDi)
  have scale (F : ℝ → M → ℝ) (m : ℕ) (hb : target F ≤ C * source F) :
      r⁻¹ ^ m * target F ≤ C * (r⁻¹ ^ m * source F) := by
    calc
      _ ≤ r⁻¹ ^ m * (C * source F) := mul_le_mul_of_nonneg_left hb
        (pow_nonneg (inv_nonneg.mpr hss.radius_pos.le) m)
      _ = _ := by ring
  have hHb' : r⁻¹ ^ 2 * source H ≤ ε := by
    simpa only [source, H, weight, μ, g, q, α, n, mul_comm] using hHb
  have hPb' : (∑ i : Fin k, r⁻¹ ^ 3 * source (P i)) ≤ ε := hPb
  have hEb' : r⁻¹ ^ 4 * source E ≤ ε := by
    simpa only [source, E, weight, μ, g, q, α, n, mul_comm] using hEb
  have hDb' : r⁻¹ ^ 2 * source Dt ≤ ε := by
    simpa only [source, Dt, weight, μ, g, q, α, n, mul_comm] using hDb
  refine ⟨hq.mono (prod_mono hsource Subset.rfl), hH.1, fun i => (hP i).1,
    hE.1, hD.1, (scale H 2 hH.2).trans (mul_le_mul_of_nonneg_left hHb' hC), ?_,
    (scale E 4 hE.2).trans (mul_le_mul_of_nonneg_left hEb' hC),
    (scale Dt 2 hD.2).trans (mul_le_mul_of_nonneg_left hDb' hC)⟩
  calc
    _ ≤ ∑ i : Fin k, C * (r⁻¹ ^ 3 * source (P i)) :=
      Finset.sum_le_sum (fun i _ => scale (P i) 3 (hP i).2)
    _ = C * ∑ i : Fin k, r⁻¹ ^ 3 * source (P i) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hPb' hC

end RicciFlow.Bamler.Structure
