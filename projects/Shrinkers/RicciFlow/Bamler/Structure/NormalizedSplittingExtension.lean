/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingErrorBounds
import RicciFlow.Geometry.Operator.Gradient.Affine
import Mathlib.Data.Fin.Tuple.Basic

/-! # Appending a normalized weak splitting coordinate from actual integral bounds -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Append the prescribed normalized scalar as a weak splitting coordinate.
The four inputs are actual analytic bounds; deriving them from primary geometric
data is a separate obligation. The old coordinates are retained exactly. -/
theorem IsStrongSplittingMap.weak_splitting_snoc_normalized_of_integral_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T U δ ε r₀ r a₀ : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T δ r₀ p y)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart U ε r) (hUb : U ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (ha₀ : 0 < a₀)
    (hsub : Icc (splittingStart U ε r) (splittingEnd U ε r) ⊆
      Icc (splittingStart T δ r₀) (splittingEnd T δ r₀))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart U ε r) (splittingEnd U ε r) ×ˢ univ)) :
    let s := splittingStart U ε r
    let d := splittingEnd U ε r
    let ν := fun t => conjugateKernelMeasure g K U z t
    (∀ i j : Fin k, r⁻¹ ^ 2 * (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂ν t) ≤ ε) →
    (∀ i : Fin k, r⁻¹ ^ 2 / (2 * Real.sqrt a₀) * (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (y i t) x)| ∂ν t) ≤ ε) →
    (r⁻¹ ^ 2 * (∫ t in s..d, ∫ x,
      |normGradSqFun (g t) (u t) x / (4 * a₀) - 1| ∂ν t) ≤ ε) →
    (r⁻¹ / (2 * Real.sqrt a₀) * (∫ t in s..d, ∫ x,
      |derivWithin (fun v => u v x) (Icc s d) t - sliceLaplacian g t (u t) x| ∂ν t) ≤ ε) →
    IsWeakSplittingMap g K U ε r z (Fin.snoc y (fun t x => u t x / (2 * Real.sqrt a₀))) := by
  let s := splittingStart U ε r
  let d := splittingEnd U ε r
  let ν := fun t => conjugateKernelMeasure g K U z t
  let c := 2 * Real.sqrt a₀
  let w := fun t x => u t x / c
  let v : Fin (k + 1) → ℝ → M → ℝ := Fin.snoc y w
  dsimp only
  intro hold hmixed henergy hheat
  have hsd : s < d := (splitting_time_order (T := U) hε₀ hε₁ hr).1
  have hc : 0 < c := mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀)
  have hcsq : c ^ 2 = 4 * a₀ := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt ha₀.le]; ring
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w)
      (Icc s d ×ˢ univ) := hu.div_const c
  have hv (i : Fin (k + 1)) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (v i)) (Icc s d ×ˢ univ) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [v, Fin.snoc_last] using hw
    · simpa only [v, Fin.snoc_castSucc] using hys j
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    splitting_component_contMDiff hu ht
  have hgrad (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      gradientFun (g t) (w t) x = c⁻¹ • gradientFun (g t) (u t) x := by
    simpa only [w, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      gradientFun_const_smul (g t) c⁻¹ ((hus t ht).mdifferentiable (by simp) x)
  have hnorm (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      (g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (w t) x) =
        normGradSqFun (g t) (u t) x / (4 * a₀) := by
    rw [hgrad t ht x]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change c⁻¹ * (c⁻¹ * normGradSqFun (g t) (u t) x) = _
    calc
      _ = normGradSqFun (g t) (u t) x / c ^ 2 := by ring
      _ = _ := by rw [hcsq]
  have hpair (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (y i t) x)| =
        |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (y i t) x)| / c := by
    rw [hgrad t ht x]
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    ring
  have hres (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      |derivWithin (fun q => w q x) (Icc s d) t - sliceLaplacian g t (w t) x| =
        |derivWithin (fun q => u q x) (Icc s d) t - sliceLaplacian g t (u t) x| / c := by
    have hL : sliceLaplacian g t (w t) x = sliceLaplacian g t (u t) x / c := by
      simpa only [sliceLaplacian, w, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
        laplacian_const_smul (LeviCivita (g t)) (g t) c⁻¹
          ((hus t ht).mdifferentiable (by simp)) (gradientFun_mdiffAt (g t) (hus t ht) x)
    rw [hL]
    change |derivWithin (fun q => u q x / c) (Icc s d) t - _| = _
    rw [derivWithin_div_const, ← sub_div, abs_div, abs_of_pos hc]
  have hscaled (F : ℝ → M → ℝ) :
      (∫ t in s..d, ∫ x, F t x / c ∂ν t) = (∫ t in s..d, ∫ x, F t x ∂ν t) / c := by
    simp only [integral_div, intervalIntegral.integral_div]
  have hmixed' (i : Fin k) : r⁻¹ ^ 2 * (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (y i t) x)| ∂ν t) ≤ ε := by
    have he : (∫ t in s..d, ∫ x,
        |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (y i t) x)| ∂ν t) =
        (∫ t in s..d, ∫ x,
          |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (y i t) x)| ∂ν t) / c := by
      rw [← hscaled]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using ht
      exact integral_congr_ae (Filter.Eventually.of_forall (hpair i t ht'))
    rw [he]
    convert hmixed i using 1
    ring
  refine ⟨hv, ?_, ?_⟩
  · intro i
    rw [splittingHeatError_eq_ofReal_intervalIntegral hK hg has hUb hε₀ hε₁ hr z (v i) (hv i)]
    apply ENNReal.ofReal_le_ofReal
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [v, Fin.snoc_last]
      have he : (∫ t in s..d, ∫ x,
          |derivWithin (fun q => w q x) (Icc s d) t - sliceLaplacian g t (w t) x| ∂ν t) =
          (∫ t in s..d, ∫ x,
            |derivWithin (fun q => u q x) (Icc s d) t - sliceLaplacian g t (u t) x| ∂ν t) / c := by
        rw [← hscaled]
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using ht
        exact integral_congr_ae (Filter.Eventually.of_forall (hres t ht'))
      change r⁻¹ * _ ≤ ε
      rw [he]
      convert hheat using 1
      ring
    · simp only [v, Fin.snoc_castSucc]
      have he : (∫ t in s..d, ∫ x,
          |derivWithin (fun q => y j q x) (Icc s d) t -
            sliceLaplacian g t (y j t) x| ∂ν t) = 0 := by
        calc
          _ = ∫ _t in s..d, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using ht
            have hz (x : M) : derivWithin (fun q => y j q x) (Icc s d) t =
                sliceLaplacian g t (y j t) x :=
              ((hy.heat j t (hsub ht') x).mono hsub).derivWithin (uniqueDiffOn_Icc hsd t ht')
            simp only [hz, sub_self, abs_zero, integral_zero]
          _ = 0 := intervalIntegral.integral_zero
      change r⁻¹ * _ ≤ ε
      rw [he, mul_zero]
      exact hε₀.le
  · intro i j
    rw [splittingGramError_eq_ofReal_integral hK hg has hUb hε₀ hε₁ hr z v hv i j]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd.le]
    refine Fin.lastCases ?_ (fun m => ?_) i
    · refine Fin.lastCases ?_ (fun n => ?_) j
      · simp only [v, Fin.snoc_last, ite_true]
        have he : (∫ t in s..d, ∫ x,
            |(g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (w t) x) - 1| ∂ν t) =
            ∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x / (4 * a₀) - 1| ∂ν t := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using ht
          exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
            congrArg (fun q : ℝ => |q - 1|) (hnorm t ht' x)))
        change r⁻¹ ^ 2 * _ ≤ ε
        rw [he]
        exact henergy
      · simpa only [v, Fin.snoc_last, Fin.snoc_castSucc,
          (Fin.castSucc_ne_last n).symm, ite_false, sub_zero]
          using hmixed' n
    · refine Fin.lastCases ?_ (fun n => ?_) j
      · simpa only [v, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ite_false,
          sub_zero, (g _).symm] using hmixed' m
      · simpa only [v, Fin.snoc_castSucc, Fin.castSucc_inj] using hold m n

end RicciFlow.Bamler.Structure
