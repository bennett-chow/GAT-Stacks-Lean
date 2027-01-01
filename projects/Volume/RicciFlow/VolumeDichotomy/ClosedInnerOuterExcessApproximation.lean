/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactGradientExcess

/-! # The same compact test approximates the heat data and the ordinary excess -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]

/-- For a bounded smooth seed of slope at most L, multiplying by an inner
cutoff adds at most its weighted gradient length to the excess integral. -/
theorem closedSlice_excess_after_inner_cutoff
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (v χ : M → ℝ)
    (sv : ContMDiff I 𝓘(ℝ) ∞ v) (sc : ContMDiff I 𝓘(ℝ) ∞ χ) (unit : ∀ x, χ x ∈ Icc 0 1)
    (L : ℝ) (slope : ∀ x, Real.sqrt (normGradSqFun g v x) ≤ L) :
    let u (x : M) := χ x * v x
    let shell (x : M) := |v x| * Real.sqrt (normGradSqFun g χ x)
    let excess (x : M) := max (Real.sqrt (normGradSqFun g u x) - L) 0
    Integrable shell μ → Integrable excess μ ∧ (∫ x, excess x ∂μ) ≤ ∫ x, shell x ∂μ := by
  intro u shell excess int
  have bound x : excess x ≤ shell x := by
    have tri := Riemannian.sqrt_inner_add_le g x
      (χ x • gradientFun g v x) (v x • gradientFun g χ x)
    rw [Riemannian.sqrt_inner_smul,Riemannian.sqrt_inner_smul,abs_of_nonneg (unit x).1] at tri
    have first := mul_le_of_le_one_left (Real.sqrt_nonneg (normGradSqFun g v x)) (unit x).2
    apply max_le _ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    apply sub_le_iff_le_add.mpr
    change Real.sqrt (g.inner x (gradientFun g (fun y => χ y * v y) x)
      (gradientFun g (fun y => χ y * v y) x)) ≤ _
    rw [gradientFun_mul g (sc.mdifferentiableAt (by simp)) (sv.mdifferentiableAt (by simp))]
    exact tri.trans ((add_le_add (first.trans (slope x)) (le_refl (shell x))).trans_eq
      (add_comm _ _))
  have ce : Continuous excess :=
    ((normGradSqFun_contMDiff g (sc.mul sv)).continuous.sqrt.sub continuous_const).max
      continuous_const
  have integrable := int.mono' ce.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ excess x)]
    exact bound x)
  exact ⟨integrable, integral_mono integrable int bound⟩

/-- Removing both cutoffs gives compact smooth bounded tests, slopes tending
to the required slope, and ordinary gradient excess tending to zero. Each
test agrees with the original seed wherever both cutoffs equal one. -/
theorem closedSlice_compact_approximations_of_vanishing_shell_cost
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (v : M → ℝ) (χ ψ : ℕ → M → ℝ)
    (sv : ContMDiff I 𝓘(ℝ) ∞ v) (sc : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (χ j))
    (sp : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (ψ j)) (cp : ∀ j, HasCompactSupport (ψ j))
    (uc : ∀ j x, χ j x ∈ Icc 0 1) (up : ∀ j x, ψ j x ∈ Icc 0 1)
    (L A : ℝ) (hA : 0 ≤ A) (bd : ∀ x, |v x| ≤ A)
    (slope : ∀ x, Real.sqrt (normGradSqFun g v x) ≤ L)
    (η : ℕ → ℝ) (pos : ∀ j, 0 ≤ η j) (small : Tendsto η atTop (𝓝 0))
    (grad : ∀ j x, χ j x ≠ 0 → ∀ z : TangentSpace I x,
      |mvfderiv I (ψ j) x z| ≤ η j * Real.sqrt (g.inner x z z)) :
    let shell j x := |v x| * Real.sqrt (normGradSqFun g (χ j) x)
    (∀ j, Integrable (shell j) μ) →
    Tendsto (fun j => ∫ x, shell j x ∂μ) atTop (𝓝 0) →
    let f j x := ψ j x * (χ j x * v x)
    let l j := L + A * η j
    (∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j) ∧ HasCompactSupport (f j) ∧ ∀ x, |f j x| ≤ A) ∧
      Tendsto l atTop (𝓝 L) ∧
      Tendsto (fun j => ∫ x, max (Real.sqrt (normGradSqFun g (f j) x) - l j) 0 ∂μ) atTop (𝓝 0) ∧
      ∀ x, (∀ᶠ j in atTop, χ j x = 1) → (∀ᶠ j in atTop, ψ j x = 1) →
        ∀ᶠ j in atTop, f j x = v x := by
  intro shell int decay f l
  let u j x := χ j x * v x
  have b j x : |u j x| ≤ A := by
    change |χ j x * v x| ≤ A
    rw [abs_mul,abs_of_nonneg (uc j x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (uc j x).2).trans (bd x)
  refine ⟨fun j => ⟨(sp j).mul ((sc j).mul sv),(cp j).mul_right,fun x => ?_⟩,?_,?_,?_⟩
  · change |ψ j x * (χ j x * v x)| ≤ A
    rw [abs_mul,abs_of_nonneg (up j x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (up j x).2).trans (b j x)
  · simpa [l] using (small.const_mul A).const_add L
  · apply squeeze_zero (fun j => integral_nonneg (fun _ => le_max_right _ _)) _ decay
    intro j
    have ic := closedSlice_excess_after_inner_cutoff g μ v (χ j) sv (sc j) (uc j) L slope (int j)
    have oc := closedSlice_gradient_excess_of_compact_cutoff g μ (u j) (ψ j) ((sc j).mul sv)
      (sp j) (up j) (cp j) L A (η j) hA (pos j) (b j)
      (fun x hx => grad j x (left_ne_zero_of_mul hx))
    exact (oc.2 ic.1).2.trans ic.2
  · intro x hc hp
    filter_upwards [hc,hp] with j hj hk
    simp only [f,hk,hj,one_mul]

end RicciFlow.VolumeDichotomy
