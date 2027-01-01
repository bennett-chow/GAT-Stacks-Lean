/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialNormalizedEnergy
import RicciFlow.Bamler.Structure.SplittingExtensionScaleParameters

/-! # The actual normalized radial gradient error at the extension scale -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
private theorem normalized_budget_algebra
    {n k η β ℓ r σ a₀ τ H G D E : ℝ}
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : 0 < β) (hβsq : β ^ 2 ≤ η)
    (hℓ : 0 < ℓ) (hr : 0 < r) (hτ : 0 ≤ τ)
    (hτcap : τ ≤ (β * (ℓ * r)) ^ 2 / η)
    (ha : (ℓ * r) ^ 2 / 2 ≤ a₀)
    (hH0 : 0 ≤ H) (hG0 : 0 ≤ G) (hD0 : 0 ≤ D) (hE0 : 0 ≤ E)
    (hH : H ≤ σ * r ^ 2) (hG : G ≤ σ * r ^ 2)
    (hD : D ≤ σ * r ^ 2) (hE : E ≤ σ * r ^ 4) :
    let ρ := β * (ℓ * r)
    let R := D + Real.sqrt n * Real.sqrt τ * Real.sqrt H +
      2 * Real.sqrt k * Real.sqrt τ * Real.sqrt G
    ρ⁻¹ ^ 2 * (β * τ + (β + 1) * (E / (4 * a₀) +
        τ / a₀ * (|2 * (n - k)| * τ + R)) +
        (Real.pi * (ρ ^ 2 / η) / β) *
          ((2 * H + 32 * k * G + (16 * n + 32 * k ^ 2) * τ) / (4 * a₀))) ≤
      β / η + 2 * (σ / (2 * β ^ 2 * ℓ ^ 4) + 4 * n * β ^ 2 / η ^ 2 +
        2 * σ / (η * ℓ ^ 2) + 6 * (n + 1) * Real.sqrt σ / (η * ℓ)) +
        Real.pi / (η * β) * ((1 + 16 * n) * σ / ℓ ^ 2 +
          (16 * n + 32 * n ^ 2) * β ^ 2 / (2 * η)) := by
  let L := ℓ * r
  let ρ := β * L
  let R := D + Real.sqrt n * Real.sqrt τ * Real.sqrt H +
    2 * Real.sqrt k * Real.sqrt τ * Real.sqrt G
  let B := σ / (2 * β ^ 2 * ℓ ^ 4) + 4 * n * β ^ 2 / η ^ 2 +
    2 * σ / (η * ℓ ^ 2) + 6 * (n + 1) * Real.sqrt σ / (η * ℓ)
  have hηpos := hη.1
  have hL : 0 < L := mul_pos hℓ hr
  have hρ : 0 < ρ := mul_pos hβ hL
  have ha₀ : 0 < a₀ := (half_pos (sq_pos_of_pos hL)).trans_le ha
  have hσ : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr)).mp (hD0.trans hD)
  have hβ1 : β ≤ 1 := by nlinarith [hη.2]
  have hτL : τ ≤ L ^ 2 := by
    apply hτcap.trans
    apply (div_le_iff₀ hηpos).mpr
    have hh := mul_le_mul_of_nonneg_right hβsq (sq_nonneg L)
    dsimp only [L]
    nlinarith only [hh]
  have hτroot : Real.sqrt τ ≤ L := (Real.sqrt_le_left hL.le).mpr hτL
  have hHroot : Real.sqrt H ≤ Real.sqrt σ * r := by
    calc
      _ ≤ Real.sqrt (σ * r ^ 2) := (Real.sqrt_le_sqrt_iff (hH0.trans hH)).mpr hH
      _ = _ := by rw [Real.sqrt_mul hσ, Real.sqrt_sq hr.le]
  have hGroot : Real.sqrt G ≤ Real.sqrt σ * r := by
    calc
      _ ≤ Real.sqrt (σ * r ^ 2) := Real.sqrt_le_sqrt hG
      _ = _ := by rw [Real.sqrt_mul hσ, Real.sqrt_sq hr.le]
  have hnroot : Real.sqrt n ≤ n + 1 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hkroot : Real.sqrt k ≤ n + 1 := (Real.sqrt_le_sqrt hkn).trans hnroot
  have hR : R ≤ r ^ 2 * (σ + 3 * (n + 1) * ℓ * Real.sqrt σ) := by
    calc
      _ ≤ σ * r ^ 2 + (n + 1) * L * (Real.sqrt σ * r) +
          2 * (n + 1) * L * (Real.sqrt σ * r) := by dsimp only [R]; gcongr
      _ = _ := by dsimp only [L]; ring
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hc : |2 * (n - k)| ≤ 2 * n := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hEbound : E / (4 * a₀) / ρ ^ 2 ≤ σ / (2 * β ^ 2 * ℓ ^ 4) := by
    calc
      _ ≤ (σ * r ^ 4) / (4 * (L ^ 2 / 2)) / ρ ^ 2 := by gcongr
      _ = _ := by dsimp only [ρ, L]; field_simp; ring
  have hMrest : (τ / a₀ * (|2 * (n - k)| * τ + R)) / ρ ^ 2 ≤
      4 * n * β ^ 2 / η ^ 2 + 2 * σ / (η * ℓ ^ 2) +
        6 * (n + 1) * Real.sqrt σ / (η * ℓ) := by
    calc
      _ ≤ ((ρ ^ 2 / η) / (L ^ 2 / 2) *
          (2 * n * (ρ ^ 2 / η) + r ^ 2 * (σ + 3 * (n + 1) * ℓ * Real.sqrt σ))) /
          ρ ^ 2 := by gcongr
      _ = _ := by dsimp only [ρ, L]; field_simp; ring
  have hM : (E / (4 * a₀) + τ / a₀ * (|2 * (n - k)| * τ + R)) / ρ ^ 2 ≤ B := by
    rw [add_div]
    exact (add_le_add hEbound hMrest).trans_eq (by dsimp only [B]; ring)
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hHbound : (2 * H + 32 * k * G + (16 * n + 32 * k ^ 2) * τ) / (4 * a₀) ≤
      (1 + 16 * n) * σ / ℓ ^ 2 + (16 * n + 32 * n ^ 2) * β ^ 2 / (2 * η) := by
    calc
      _ ≤ (2 * (σ * r ^ 2) + 32 * n * (σ * r ^ 2) +
          (16 * n + 32 * n ^ 2) * (ρ ^ 2 / η)) / (4 * (L ^ 2 / 2)) := by gcongr
      _ = _ := by dsimp only [ρ, L]; field_simp; ring
  have hτnorm : τ / ρ ^ 2 ≤ 1 / η := by
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    simpa only [ρ, one_div, div_eq_mul_inv, mul_comm, mul_one] using hτcap
  calc
    _ = β * (τ / ρ ^ 2) + (β + 1) *
        ((E / (4 * a₀) + τ / a₀ * (|2 * (n - k)| * τ + R)) / ρ ^ 2) +
        (Real.pi / (η * β)) *
          ((2 * H + 32 * k * G + (16 * n + 32 * k ^ 2) * τ) / (4 * a₀)) := by
      change ρ⁻¹ ^ 2 * _ = _
      field_simp
      ring
    _ ≤ β * (1 / η) + 2 * B + (Real.pi / (η * β)) *
        ((1 + 16 * n) * σ / ℓ ^ 2 + (16 * n + 32 * n ^ 2) * β ^ 2 / (2 * η)) := by
      gcongr
      linarith
    _ = _ := by dsimp only [B]; ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual canonical radial potential, normalized by its actual anchor
mean, satisfies the explicit fourth extension budget from four actual error caps.
The original and integrating poles are independent. -/
theorem almostRadial_normalized_gradient_error_le_extension_budget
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
    let Eq := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
    let Z := fun t x => normGradSqFun (g t) (q t) x / (4 * a₀) - 1
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    a ≤ s → d < T → Icc s d ⊆ J.carrier → Ioo s U ⊆ J.regular →
    (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) →
    (ℓ * r) ^ 2 / 2 ≤ a₀ →
    A Hq ≤ σ * r ^ 2 → A G ≤ σ * r ^ 2 → A D ≤ σ * r ^ 2 → A Eq ≤ σ * r ^ 4 →
    IntegrableOn (fun t => ∫ x, |Z t x| ∂ν t) (Icc s d) ∧
      ρ⁻¹ ^ 2 * A (fun t x => |Z t x|) ≤
        β / η + 2 * (σ / (2 * β ^ 2 * ℓ ^ 4) + 4 * n * β ^ 2 / η ^ 2 +
          2 * σ / (η * ℓ ^ 2) + 6 * (n + 1) * Real.sqrt σ / (η * ℓ)) +
        Real.pi / (η * β) * ((1 + 16 * n) * σ / ℓ ^ 2 +
          (16 * n + 32 * n ^ 2) * β ^ 2 / (2 * η)) := by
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
  let Eq := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
  let Z := fun t x => normGradSqFun (g t) (q t) x / (4 * a₀) - 1
  let A := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  dsimp only
  intro has hdT hcarrier hflow hy hmean hH hG hD hE
  have hρ : 0 < ρ := mul_pos hβ (mul_pos hℓ hr)
  have hη1 : η < 1 := hη.2.trans_lt (by norm_num)
  have horder := splitting_time_order (T := U) hη.1 hη1 hρ
  have hsd : s < d := horder.1
  have hdU : d < U := horder.2
  have hband := splittingExtension_innerBand_spec (U := U) (ℓ := ℓ) (r := r)
    hη hβ hβsq (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  have hw : w ∈ Icc s d := hband.2.2.1
  have hlen : d - s ≤ ρ ^ 2 / η := by
    simpa only [s, d, ρ, div_eq_mul_inv, mul_comm] using hband.2.2.2
  have ha₀ : 0 < a₀ := (half_pos (sq_pos_of_pos (mul_pos hℓ hr))).trans_le hmean
  have hp := almostRadial_normalized_gradient_l1_le_splitting_errors
    (r := r) (p := p) (z := z) hS hK hg has hdT hdU hTb hUb hcarrier hflow hy hw hβ ha₀
  have hA (F : ℝ → M → ℝ) (hF : ∀ t x, 0 ≤ F t x) : 0 ≤ A F :=
    intervalIntegral.integral_nonneg hsd.le (fun t _ => integral_nonneg (hF t))
  have hH0 : 0 ≤ A Hq := hA Hq (fun t x => normSq0S_nonneg (g t) x 2 _)
  have hG0 : 0 ≤ A G := hA G (fun t x =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
  have hD0 : 0 ≤ A D := hA D (fun t x => abs_nonneg _)
  have hE0 : 0 ≤ A Eq := hA Eq (fun t x => abs_nonneg _)
  have he : U - s = ρ ^ 2 / η := by dsimp only [s, splittingStart]; ring
  rw [he] at hp
  have hb := normalized_budget_algebra (n := n) (k := (k : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by dsimp only [n]; exact_mod_cast hk)
    hη hβ hβsq hℓ hr (sub_nonneg.mpr hsd.le) hlen hmean
    hH0 hG0 hD0 hE0 hH hG hD hE
  exact ⟨hp.1, (mul_le_mul_of_nonneg_left hp.2 (sq_nonneg ρ⁻¹)).trans hb⟩

end RicciFlow.Bamler.Structure
