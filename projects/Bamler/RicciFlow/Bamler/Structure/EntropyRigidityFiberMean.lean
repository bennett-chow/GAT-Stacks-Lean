/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityFiberMass
import RicciFlow.Bamler.Structure.EntropyRigidityFiberPoincare
import RicciFlow.Analysis.Inequalities.FiberWeightSums

/-! # The actual entropy fiber average is greater than one half

This proves the quantitative claim `Cl_m_12` in arXiv:2009.03243v2.
The cutoff and error thresholds are chosen before all geometric data. The
Euclidean mean is the actual average of the original full-fiber weight sum.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal Topology

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- A positive dimension-dependent cutoff threshold and then a positive error
threshold depending only on dimension, moment bound, radius parameter and cutoff
force the actual full-fiber ball average above one half. The explicit large-radius
condition is `n * A ≤ Z`, with `Z > 0`; no geometric conclusion is supplied as input. -/
theorem exists_pos_entropyRigidityFiber_average_gt_half :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      ∀ (n : ℕ) (A Z α : ℝ), 0 < Z → (n : ℝ) * A ≤ Z →
      α ∈ Ioc (0 : ℝ) (a n) → ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ W : ℝ, W ≤ 0 →
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
      IsProbabilityMeasure ν → (∀ q, -A ≤ f q) →
      (∀ i, (∫ q, y i q ^ 2 ∂ν) ≤ A) →
      (∫ q, normGradSqFun g f q ∂ν) ≤ A →
      (∫ q, |f q - (∑ i, y i q ^ 2) / 4 - W| ∂ν) ≤ δ →
      (∫ q, ∑ i, ∑ j,
        |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
          (if i = j then 1 else 0)| ∂ν) ≤ δ →
      (∫ q, ∑ i, Real.sqrt (normSq0S g q 2 (hessTensorAt g (y i) q)) ∂ν) ≤ δ →
      let Y := fun q => WithLp.toLp 2 (fun i => y i q)
      let u := fun z => ∑ᶠ q : Y ⁻¹' {z}, entropyRigidityWeight g f y Z α q
      let B := Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * Real.sqrt Z)
      (1 / 2 : ℝ) < ⨍ z in B, u z ∂volume := by
  classical
  obtain ⟨C, hC, aP, haP, hPoincare⟩ :=
    exists_pos_entropyRigidityFiber_gradient_poincare_bounds.{u,v,w}
  obtain ⟨aM, haM, hMass⟩ := exists_pos_entropyRigidityFiber_mass_bounds.{u,v,w}
  let b := fun n => (1 / 2 : ℝ) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)
  let a := fun n => min (aM n) (min (aP n) (b n))
  have ha (n : ℕ) : 0 < a n := lt_min (haM n) (lt_min (haP n) (by dsimp [b]; positivity))
  refine ⟨a, ha, ?_⟩
  intro n A Z α hZ hZA hα
  let P := perelmanDensityPrefactor n 1
  let k := 2 * P * Real.exp A
  let l := 2 * Real.exp (Z + 2) / P
  let e := fun d : ℝ => d + d / Real.sqrt α
  let O := fun d : ℝ => DeGiorgi.CPoincVal n * (2 * Real.sqrt Z) *
    (2 * (C * (Real.exp (Z + 2) / P) * (Real.sqrt A * Real.sqrt d + 4 * d / α)))
  let F := fun d : ℝ => e d + k * (2 * (l * e d) + 2 * O d)
  have hP : 0 < P := prefactor_pos n zero_lt_one
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hCP : 0 ≤ DeGiorgi.CPoincVal n := by unfold DeGiorgi.CPoincVal; positivity
  have he0 (d : ℝ) (hd : 0 ≤ d) : 0 ≤ e d :=
    add_nonneg hd (div_nonneg hd (Real.sqrt_nonneg _))
  have hαpos : 0 < α := hα.1
  have hO0 (d : ℝ) (hd : 0 ≤ d) : 0 ≤ O d := by dsimp [O]; positivity
  have hF : Continuous F := by dsimp [F, e, O]; fun_prop
  have hF0 : F 0 = 0 := by simp [F, e, O]
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), F d < 1 / 4 :=
    hF.continuousAt.eventually (gt_mem_nhds (by rw [hF0]; norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let δ := r / 2
  have hδ : 0 < δ := div_pos hr (by norm_num)
  have hFδ : F δ < 1 / 4 := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    dsimp only [δ]
    linarith)
  refine ⟨δ, hδ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim g f hf y hy W hW μ ν hprob hflo hmom hA hdef hgram hH
  subst n
  let n := Module.finrank ℝ E
  have hαM : α ∈ Ioc (0 : ℝ) (aM n) :=
    ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have hαP : α ∈ Ioc (0 : ℝ) (aP n) :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hαb : α ∈ Ioc (0 : ℝ) (b n) :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hm := hMass E H M I g f hf y hy Z α W A δ hZ hαM hW hprob hflo hmom hdef hgram
  have hp := hPoincare E H M I g f hf y hy Z α W A δ hZ hαP hW hA hdef hH
  let wt := entropyRigidityWeight g f y Z α
  let v := fun q => wt q * (1 - wt q)
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt Z)
  let U := fun z => ∑ᶠ q : Y ⁻¹' {z}, wt q
  let V := fun z => ∑ᶠ q : Y ⁻¹' {z}, v q
  let m := ⨍ z in B, U z ∂volume
  change (1 / 2 : ℝ) < m
  by_contra hnot
  have hhalf : m ≤ 1 / 2 := le_of_not_gt hnot
  have hspec := entropyRigidityWeight_spec g hf y hy Z hα.1
  have hw : Continuous wt := hspec.1.continuous
  have hwc : HasCompactSupport wt := HasCompactSupport.of_compactSpace _
  have hv : Continuous v := hw.mul (continuous_const.sub hw)
  have hvc : HasCompactSupport v := HasCompactSupport.of_compactSpace _
  have hreg := entropyRigidityWeight_regular g hf y hy Z
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2)) hαb
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hY : Continuous Y := L.symm.continuous.comp (continuous_pi fun i => (hy i).continuous)
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport wt) :=
    fun q => (hreg q q.property).2
  have hlocv : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport v) :=
    fun q => (hreg q (tsupport_mul_subset_left q.property)).2
  have hUI : Integrable U volume :=
    (hw.finsum_fiber_of_isLocalDiffeomorphOn hwc hY hloc).integrable_of_hasCompactSupport
      (hwc.finsum_fiber hY)
  have hVI : Integrable V volume :=
    (hv.finsum_fiber_of_isLocalDiffeomorphOn hvc hY hlocv).integrable_of_hasCompactSupport
      (hvc.finsum_fiber hY)
  have hOI : IntegrableOn (fun z => |U z - m|) B volume :=
    (hUI.integrableOn.sub (integrableOn_const measure_ball_lt_top.ne)).abs
  have hinj (q : M) (hq : q ∈ tsupport wt) :
      ∃ D, IsOpen D ∧ q ∈ D ∧ InjOn Y D := by
    obtain ⟨Φ, hqΦ, hΦ⟩ := hloc ⟨q, hq⟩
    refine ⟨Φ.source, Φ.open_source, hqΦ, ?_⟩
    intro x hx z hz heq
    exact Φ.toOpenPartialHomeomorph.injOn hx hz ((hΦ hx).symm.trans (heq.trans (hΦ hz)))
  have hpoint (z : EuclideanSpace ℝ (Fin n)) : U z ≤ 2 * V z + 2 * |U z - m| :=
    Real.finsum_le_two_mul_mul_one_sub_add_abs
      (hwc.hasFiniteSupport_fiber_of_locally_injective hY hinj z)
      (fun q => hspec.2.1 q) hhalf
  have hi : (∫ z in B, U z ∂volume) ≤
      2 * (∫ z in B, V z ∂volume) + 2 * ∫ z in B, |U z - m| ∂volume := by
    calc
      _ ≤ ∫ z in B, (2 * V z + 2 * |U z - m|) ∂volume :=
        integral_mono hUI.integrableOn ((hVI.integrableOn.const_mul 2).add (hOI.const_mul 2))
          hpoint
      _ = _ := by
        rw [integral_add (hVI.integrableOn.const_mul 2) (hOI.const_mul 2),
          integral_const_mul, integral_const_mul]
  have hUbound : (∫ z in B, U z ∂volume) ≤ 2 * (l * e δ) + 2 * O δ :=
    hi.trans (add_le_add (mul_le_mul_of_nonneg_left hm.2 (by norm_num))
      (mul_le_mul_of_nonneg_left hp.2.2 (by norm_num)))
  have hall := hm.1.trans (mul_le_mul_of_nonneg_left hUbound hk)
  have hT0 : 0 ≤ k * (2 * (l * e δ) + 2 * O δ) :=
    mul_nonneg hk (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hl (he0 δ hδ.le)))
      (mul_nonneg (by norm_num) (hO0 δ hδ.le)))
  have hElow : e δ ≤ F δ := le_add_of_nonneg_right hT0
  have hTlow : k * (2 * (l * e δ) + 2 * O δ) ≤ F δ :=
    le_add_of_nonneg_left (he0 δ hδ.le)
  have hfrac : (n : ℝ) * A / (4 * Z) ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity : 0 < 4 * Z)).mpr (by linarith)
  change 1 - (n : ℝ) * A / (4 * Z) - δ - δ / Real.sqrt α ≤
    k * (2 * (l * e δ) + 2 * O δ) at hall
  dsimp only [e] at hElow
  linarith

end RicciFlow.Bamler.Structure
