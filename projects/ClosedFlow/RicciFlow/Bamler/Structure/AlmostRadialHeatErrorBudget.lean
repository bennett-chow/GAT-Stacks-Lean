/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHeatError
import RicciFlow.Bamler.Structure.Splitting

/-! # The actual normalized radial heat error at the extension scale -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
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

/-- Actual splitting-error caps and the actual radial mean lower bound give
an explicit normalized heat budget. This is an analytic engine, not the
primary-data extension theorem. All parameters and measures remain actual. -/
theorem almostRadial_normalized_heat_error_le_extension_budget
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U r η β ℓ σ : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : 0 < β) (hβsq : β ^ 2 ≤ η)
    (hℓ : 0 < ℓ) (hr : 0 < r) (hk : k ≤ Module.finrank ℝ E)
    (hTb : T ≤ b) (hUb : U ≤ b) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let ρ := β * (ℓ * r)
    let s := splittingStart U η ρ
    let d := splittingEnd U η ρ
    let w := U - ρ ^ 2
    let a₀ := ∫ x, q w x ∂ν w
    let n := (Module.finrank ℝ E : ℝ)
    let Hq := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
    let D := fun t x => |deriv (fun v => q v x) t|
    let B := fun t x => |derivWithin (fun v => q v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (q t) x|
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    a ≤ s → d < T → Icc s d ⊆ J.carrier →
    (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) →
    (ℓ * r) ^ 2 / 2 ≤ a₀ →
    A Hq ≤ σ * r ^ 2 → A G ≤ σ * r ^ 2 → A D ≤ σ * r ^ 2 →
    IntegrableOn (fun t => ∫ x, B t x ∂ν t) (Icc s d) ∧
      ρ⁻¹ / (2 * Real.sqrt a₀) * A B ≤
        σ / (β * ℓ ^ 2) + 3 * (n + 1) * Real.sqrt σ / (β * ℓ) + 2 * n * β / η := by
  dsimp only
  intro has hdT hcarrier hy hmean hHb hGb hDb
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K U z t
  let ρ := β * (ℓ * r)
  let s := splittingStart U η ρ
  let d := splittingEnd U η ρ
  let w := U - ρ ^ 2
  let a₀ := ∫ x, q w x ∂ν w
  let n := (Module.finrank ℝ E : ℝ)
  let Hq := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
  let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
  let D := fun t x => |deriv (fun v => q v x) t|
  let B := fun t x => |derivWithin (fun v => q v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (q t) x|
  let A := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  have hL : 0 < ℓ * r := mul_pos hℓ hr
  have hρ : 0 < ρ := mul_pos hβ hL
  have ho := splitting_time_order (T := U) hη.1 (hη.2.trans_lt (by norm_num)) hρ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hkreal : (k : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hk
  have hlen : d - s ≤ ρ ^ 2 / η := by
    have hh := mul_nonneg hη.1.le (sq_nonneg ρ)
    dsimp only [s, d, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [hh]
  have houter : ρ ^ 2 / η ≤ (ℓ * r) ^ 2 := by
    apply (div_le_iff₀ hη.1).mpr
    have hh := mul_le_mul_of_nonneg_right hβsq (sq_nonneg (ℓ * r))
    dsimp only [ρ]
    nlinarith only [hh]
  have hrootLen : Real.sqrt (d - s) ≤ ℓ * r := by
    have hh := Real.sqrt_le_sqrt (hlen.trans houter)
    rwa [Real.sqrt_sq hL.le] at hh
  have hD0 : 0 ≤ A D := intervalIntegral.integral_nonneg_of_forall ho.1.le
    (fun _ => integral_nonneg (fun _ => abs_nonneg _))
  have hσ : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr)).mp (hD0.trans hDb)
  have hrootH := Real.sqrt_le_sqrt hHb
  have hrootG := Real.sqrt_le_sqrt hGb
  rw [Real.sqrt_mul hσ, Real.sqrt_sq hr.le] at hrootH hrootG
  have hrootN : Real.sqrt n ≤ n + 1 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hn, sq_nonneg n])
  have hrootK : Real.sqrt (k : ℝ) ≤ n + 1 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hn, hkreal, sq_nonneg n])
  have hdim : |2 * (n - (k : ℝ))| ≤ 2 * n := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hkreal))]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hk0]
  have herror := almostRadialPotential_heat_error_le_splitting_errors (r := r) (p := p) (z := z)
    hS hK hg has ho.1.le hdT ho.2 hTb hUb hcarrier hy
  have hbound : A B ≤ σ * r ^ 2 + (n + 1) * (ℓ * r) * (Real.sqrt σ * r) +
      2 * (n + 1) * (ℓ * r) * (Real.sqrt σ * r) + 2 * n * (ρ ^ 2 / η) := by
    apply herror.2.trans
    gcongr
    exact sub_nonneg.mpr ho.1.le
  have ha₀ : 0 < a₀ := (half_pos (sq_pos_of_pos hL)).trans_le hmean
  have hden : ℓ * r ≤ 2 * Real.sqrt a₀ := by
    have hs := Real.sq_sqrt ha₀.le
    have hs0 := Real.sqrt_nonneg a₀
    nlinarith only [hmean, hs, hs0, hL]
  have hB0 : 0 ≤ A B := intervalIntegral.integral_nonneg_of_forall ho.1.le
    (fun _ => integral_nonneg (fun _ => abs_nonneg _))
  have hfactor : ρ⁻¹ / (2 * Real.sqrt a₀) ≤ 1 / (ρ * (ℓ * r)) := by
    have hh := one_div_le_one_div_of_le (mul_pos hρ hL)
      (mul_le_mul_of_nonneg_left hden hρ.le)
    convert hh using 1
    ring
  refine ⟨herror.1, ?_⟩
  calc
    _ ≤ (1 / (ρ * (ℓ * r))) * A B := mul_le_mul_of_nonneg_right hfactor hB0
    _ ≤ (1 / (ρ * (ℓ * r))) * (σ * r ^ 2 + (n + 1) * (ℓ * r) * (Real.sqrt σ * r) +
        2 * (n + 1) * (ℓ * r) * (Real.sqrt σ * r) + 2 * n * (ρ ^ 2 / η)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp only [ρ]; field_simp; ring

end RicciFlow.Bamler.Structure
