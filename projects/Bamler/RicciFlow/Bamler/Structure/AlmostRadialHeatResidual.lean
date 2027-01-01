/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # The almost-radial heat residual from actual splitting errors

The trace reduction before eq_a_geq_12la2 in Bamler III. The residual uses
the original closed-band within derivative, as required for mean propagation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Calculus RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

private theorem sum_diag_abs_le_sqrt_full {k : ℕ} (A : Fin k → Fin k → ℝ) :
    (∑ i : Fin k, |A i i|) ≤ Real.sqrt (k : ℝ) *
      Real.sqrt (∑ i : Fin k, ∑ j : Fin k, |A i j| ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin k => (1 : ℝ)) (fun i => |A i i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hdiag : (∑ i : Fin k, |A i i| ^ 2) ≤ ∑ i : Fin k, ∑ j : Fin k, |A i j| ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg |A i j|) (Finset.mem_univ i)
  have hh := Real.sqrt_le_sqrt
    (hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (α := ℝ) k)))
  simpa only [Real.sqrt_sq (Finset.sum_nonneg (fun i _ => abs_nonneg (A i i))),
    Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) k)] using hh

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical radial heat residual under any actual later kernel pole
is controlled by its time-derivative, Hessian and full Gram errors. All
integrability is derived on the original closed coordinate band. -/
theorem almostRadialPotential_heat_residual_le_splitting_errors
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U s d r : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (hcarrier : Icc s d ⊆ J.carrier)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let Hq := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
    let D := fun t x => |deriv (fun v => q v x) t|
    let B := fun t x => |derivWithin (fun v => q v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (q t) x +
        2 * ((Module.finrank ℝ E : ℝ) - (k : ℝ))|
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    IntegrableOn (fun t => ∫ x, B t x ∂ν t) (Icc s d) ∧
      A B ≤ A D + Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt (d - s) *
        Real.sqrt (A Hq) + 2 * Real.sqrt (k : ℝ) * Real.sqrt (d - s) * Real.sqrt (A G) := by
  classical
  rcases hsd.eq_or_lt with rfl | hsd'
  · dsimp only
    constructor
    · simp only [Icc_self]
      exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
    · simp
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K U z t
  let n := (Module.finrank ℝ E : ℝ)
  let Hq := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let Gij := fun (i j : Fin k) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
      (if i = j then 1 else 0)
  let G := fun t x => ∑ i : Fin k, ∑ j : Fin k, |Gij i j t x| ^ 2
  let Dw := fun t x => derivWithin (fun v => q v x) (Icc s d) t
  let B := fun t x => |Dw t x - laplacian (LeviCivita (g t)) (g t) (q t) x +
    2 * (n - (k : ℝ))|
  let A := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  change IntegrableOn (fun t => ∫ x, B t x ∂ν t) (Icc s d) ∧
    A B ≤ A (fun t x => |deriv (fun v => q v x) t|) +
      Real.sqrt n * Real.sqrt (d - s) * Real.sqrt (A Hq) +
      2 * Real.sqrt (k : ℝ) * Real.sqrt (d - s) * Real.sqrt (A G)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have htimeT : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have htimeU : Icc s d ⊆ Icc a U := fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from fun t ht =>
      ⟨(htimeT ht).1, (htimeT ht).2.le.trans hTb⟩) Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb htimeT hy r p
  have hH : ContinuousOn (Function.uncurry Hq) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg has hsd' hdT hTb
      hcarrier hy r p
  have hGij (i j : Fin k) : ContinuousOn (Function.uncurry (Gij i j)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_continuousOn_family g hm (y i) (y j) (hy i) (hy j)).sub continuousOn_const
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ => (hGij i j).abs.pow 2))
  have hDw : ContinuousOn (Function.uncurry Dw) (Icc s d ×ˢ univ) := by
    intro v hv
    exact (hq.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn v hv
  have hB : ContinuousOn (Function.uncurry B) (Icc s d ×ˢ univ) :=
    ((contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hm hq).continuousOn.add
      continuousOn_const).abs
  have hmov (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdU))
      hUb z htimeU F hF
  have hBi := (hmov B hB).intervalIntegrable_of_Icc (μ := volume) hsd'.le
  have hDi := (hmov (fun t x => |Dw t x|) hDw.abs).intervalIntegrable_of_Icc
    (μ := volume) hsd'.le
  have hHi := (hmov (fun t x => Real.sqrt (Hq t x)) hH.sqrt).intervalIntegrable_of_Icc
    (μ := volume) hsd'.le
  have hGi := (hmov (fun t x => Real.sqrt (G t x)) hG.sqrt).intervalIntegrable_of_Icc
    (μ := volume) hsd'.le
  have hp (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      B t x ≤ |Dw t x| + Real.sqrt n * Real.sqrt (Hq t x) +
        2 * Real.sqrt (k : ℝ) * Real.sqrt (G t x) := by
    have hqs : ContMDiff I 𝓘(ℝ) ∞ (q t) := contMDiffOn_univ.mp
      (hq.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun v _ => ⟨ht, mem_univ v⟩))
    let L := laplacian (LeviCivita (g t)) (g t) (q t) x -
      2 * (n - ∑ i : Fin k, normGradSqFun (g t) (y i t) x)
    have htrace : |L| ≤ Real.sqrt n * Real.sqrt (Hq t x) := by
      have hh := Real.sqrt_le_sqrt
        (laplacian_splitting_defect_sq_le (g t) hqs (fun i => y i t) 2 x)
      change Real.sqrt (L ^ 2) ≤ Real.sqrt (n * Hq t x) at hh
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hn] using hh
    have hdiag := sum_diag_abs_le_sqrt_full (fun i j => Gij i j t x)
    have hid : Dw t x - laplacian (LeviCivita (g t)) (g t) (q t) x +
        2 * (n - (k : ℝ)) = Dw t x - L + 2 * ∑ i : Fin k, Gij i i t x := by
      simp only [Gij, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      change Dw t x - _ + 2 * (n - (k : ℝ)) = Dw t x - L +
        2 * ((∑ i : Fin k, normGradSqFun (g t) (y i t) x) - (k : ℝ))
      dsimp only [L]
      ring
    calc
      B t x = |Dw t x - L + 2 * ∑ i : Fin k, Gij i i t x| := congrArg abs hid
      _ ≤ |Dw t x| + |L| + 2 * (∑ i : Fin k, |Gij i i t x|) := by
        have hh := (abs_add_le (Dw t x - L) (2 * ∑ i : Fin k, Gij i i t x)).trans
          (add_le_add (abs_sub (Dw t x) L) le_rfl)
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hh
        exact hh.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)))
      _ ≤ |Dw t x| + Real.sqrt n * Real.sqrt (Hq t x) +
          2 * Real.sqrt (k : ℝ) * Real.sqrt (G t x) := by
        have hh := add_le_add (add_le_add (le_refl |Dw t x|) htrace)
          (mul_le_mul_of_nonneg_left hdiag (show (0 : ℝ) ≤ 2 by norm_num))
        simpa only [mul_assoc] using hh
  have hslice (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, B t x ∂ν t) ≤ (∫ x, |Dw t x| ∂ν t) +
        Real.sqrt n * (∫ x, Real.sqrt (Hq t x) ∂ν t) +
        (2 * Real.sqrt (k : ℝ)) * (∫ x, Real.sqrt (G t x) ∂ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htimeU ht).1 (htimeU ht).2 hUb z
    have hi (F : ℝ → M → ℝ)
        (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) : Integrable (F t) (ν t) :=
      (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hDspace : Integrable (fun x => |Dw t x|) (ν t) := hi (fun t x => |Dw t x|) hDw.abs
    have hHspace : Integrable (fun x => Real.sqrt n * Real.sqrt (Hq t x)) (ν t) :=
      (hi (fun t x => Real.sqrt (Hq t x)) hH.sqrt).const_mul (Real.sqrt n)
    have hGspace : Integrable (fun x => 2 * Real.sqrt (k : ℝ) * Real.sqrt (G t x)) (ν t) :=
      (hi (fun t x => Real.sqrt (G t x)) hG.sqrt).const_mul (2 * Real.sqrt (k : ℝ))
    have hDHspace : Integrable (fun x => |Dw t x| + Real.sqrt n * Real.sqrt (Hq t x))
        (ν t) := hDspace.add hHspace
    have hh := integral_mono (hi B hB) (hDHspace.add hGspace) (hp t ht)
    change (∫ x, B t x ∂ν t) ≤ ∫ x,
      (|Dw t x| + Real.sqrt n * Real.sqrt (Hq t x)) +
        2 * Real.sqrt (k : ℝ) * Real.sqrt (G t x) ∂ν t at hh
    rw [integral_add hDHspace hGspace, integral_add hDspace hHspace,
      integral_const_mul, integral_const_mul] at hh
    exact hh
  have hb := intervalIntegral.integral_mono_on hsd'.le hBi
    ((hDi.add (hHi.const_mul (Real.sqrt n))).add (hGi.const_mul (2 * Real.sqrt (k : ℝ)))) hslice
  rw [intervalIntegral.integral_add (hDi.add (hHi.const_mul (Real.sqrt n)))
      (hGi.const_mul (2 * Real.sqrt (k : ℝ))),
    intervalIntegral.integral_add hDi (hHi.const_mul (Real.sqrt n))] at hb
  simp only [intervalIntegral.integral_const_mul] at hb
  have hOne : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = d - s := by
    have heq : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = ∫ _t in s..d, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd'.le] using ht
      let : IsProbabilityMeasure (ν t) :=
        hK.isProbabilityMeasure_conjugate (htimeU ht').1 (htimeU ht').2 hUb z
      simp
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using heq
  have hcs (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
      (hF0 : ∀ t x, 0 ≤ F t x) :
      A (fun t x => Real.sqrt (F t x)) ≤ Real.sqrt (d - s) * Real.sqrt (A F) := by
    have hh := (abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd'.le hdU hUb z
      (fun _ _ => 1) (fun t x => Real.sqrt (F t x)) continuousOn_const hF.sqrt).2
    simp only [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hF0 _ _)] at hh
    rw [hOne] at hh
    exact hh
  have hdt : A (fun t x => |Dw t x|) = A (fun t x => |deriv (fun v => q v x) t|) :=
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd'.le ν q (fun _ _ v => |v|)
  change A B ≤ A (fun t x => |Dw t x|) +
    Real.sqrt n * A (fun t x => Real.sqrt (Hq t x)) +
    (2 * Real.sqrt (k : ℝ)) * A (fun t x => Real.sqrt (G t x)) at hb
  rw [hdt] at hb
  refine ⟨(hmov B hB).integrableOn_Icc, hb.trans ?_⟩
  have hh := add_le_add (add_le_add (le_refl (A (fun t x => |deriv (fun v => q v x) t|)))
    (mul_le_mul_of_nonneg_left (hcs Hq hH (fun _ _ => normSq0S_nonneg _ _ _ _))
      (Real.sqrt_nonneg n)))
    (mul_le_mul_of_nonneg_left (hcs G hG (fun _ _ => Finset.sum_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
      (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg (k : ℝ))))
  simpa only [mul_assoc] using hh

end RicciFlow.Bamler.Structure
