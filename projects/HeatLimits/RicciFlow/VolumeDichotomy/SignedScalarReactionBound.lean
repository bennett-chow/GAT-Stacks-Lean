/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarReaction
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceBounds

/-! # Uniform scalar reaction on the exterior bounded scalar band -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem abs_sub_le_of_remainder {a m r d : ℝ} (h : a = m + r) (hr : |r| ≤ d) :
    |a - m| ≤ d := by rwa [h, add_sub_cancel_left]

private theorem abs_sum_three {u : Fin 3 → ℝ} {B : ℝ} (hu : ∀ i, |u i| ≤ B) :
    |∑ i, u i| ≤ 3 * B := by
  calc
    _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, B := Finset.sum_le_sum fun i _ => hu i
    _ = _ := by simp [nsmul_eq_mul]

private theorem scalar_radial_error_bound {μ t : Fin 3 → ℝ} {r : Fin 3 → Fin 3 → ℝ}
    {n A B e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hμ : ∀ i, |μ i| ≤ A) (hn : |n| ≤ B * e) (ht : ∀ i, |t i| ≤ B * e)
    (hr : ∀ i j, |r i j| ≤ B * e) :
    let τ := ∑ i, μ i
    |-4 * τ * n - n ^ 2 + 2 * ∑ i, (t i) ^ 2 +
      2 * ∑ i, (τ - μ i) * r i i + ∑ i, ∑ j, (r i j) ^ 2| ≤
      (36 * A * B + 16 * B ^ 2) * e := by
  intro τ
  have hτ : |τ| ≤ 3 * A := abs_sum_three hμ
  have hsquare (u : ℝ) (hu : |u| ≤ B * e) : |u ^ 2| ≤ B ^ 2 * e := by
    rw [abs_pow]
    calc
      |u| ^ 2 ≤ (B * e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      _ ≤ B ^ 2 * e := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)] :
          e ^ 2 ≤ e) (sq_nonneg _)
  have hprod : |τ * n| ≤ (3 * A) * (B * e) := by
    rw [abs_mul]
    exact mul_le_mul hτ hn (abs_nonneg _) (by positivity)
  have hmix (i : Fin 3) : |(τ - μ i) * r i i| ≤ (4 * A) * (B * e) := by
    rw [abs_mul]
    have hsub := (abs_sub (τ) (μ i)).trans (add_le_add hτ (hμ i))
    exact mul_le_mul (by linarith : |τ - μ i| ≤ 4 * A) (hr i i) (abs_nonneg _) (by positivity)
  have hts := abs_sum_three fun i => hsquare (t i) (ht i)
  have hrs := abs_sum_three fun i => abs_sum_three fun j => hsquare (r i j) (hr i j)
  have hms := abs_sum_three hmix
  have hn2 := hsquare n hn
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hprod
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hn2
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp hts
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hrs
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hms
  apply abs_le.mpr
  constructor <;> linarith only [hp₁, hp₂, hn₁, hn₂, ht₁, ht₂, hr₁, hr₂, hm₁, hm₂]

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar row of (signed-eigen) with one threshold and constant for every
center and every adapted principal frame on the exterior band. The labeling puts
the distinguished eigenvalue in slot zero. The lower eigenvalues can coincide. -/
theorem original_signed_scalar_reaction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      b 0 = potentialUnitNormal g f x → ∀ μ : Fin 3 → ℝ,
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ →
      let w := μ 0
      let l := μ 1 + μ 2
      let c := μ 2 - μ 1
      |calibrationOperator g f (halfScalarWeight g) x - (-2 * w * l - (l ^ 2 - c ^ 2) / 2)| ≤
        C * signedBandError (f x) := by
  obtain ⟨F₁, A, hF₁, hA, hcurv⟩ :=
    original_curvature_jet_bound_on_scalar_band_of_zero_avr hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₂, B, _, hB, hrad⟩ :=
    original_radial_bounds_on_scalar_band_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₁ F₂, 36*A*B + 16*B^2, hF₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro x hx hs b ho hb μ hdiag w l c
  have hx₁ := (le_max_left _ _).trans hx
  have hx₂ := (le_max_right _ _).trans hx
  have unit (i : Fin 4) : g.inner x (b i) (b i) = 1 := by simpa using ho i i
  have rad := hrad x hx₂ hs
  have ric (i : Fin 4) : |ricciTensor g x (b 0) (b i)| ≤ B * signedBandError (f x) := by
    rw [hb]
    exact (rad (b i) (b i) (b i) (unit i) (unit i) (unit i)).2
  have rm (i j : Fin 3) :
      |metricRm04 g x ![b 0, b i.succ, b j.succ, b 0]| ≤ B * signedBandError (f x) := by
    simpa only [← hb] using (rad (b 0) (b i.succ) (b j.succ)
      (unit 0) (unit i.succ) (unit j.succ)).1
  have mu (i : Fin 3) : |μ i| ≤ A := by
    have hh := congrArg (fun U : Matrix (Fin 3) (Fin 3) ℝ => U i i) hdiag
    simp only [Matrix.diagonal_apply_eq] at hh
    rw [← hh]
    have hj := hcurv x hx₁ hs
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    apply (metricRm04_unit_component_abs_le g x _ ?_).trans hj
    intro j
    fin_cases j <;> apply unit
  have hf : 11 ≤ f x := hF₁.trans hx₁
  have he : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he' : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1 + f x))).mpr
    exact (Real.one_le_sqrt).mpr (by linarith)
  let n := ricciTensor g x (b 0) (b 0)
  let t := fun i : Fin 3 => ricciTensor g x (b 0) (b i.succ)
  let r := fun i j : Fin 3 => metricRm04 g x ![b 0, b i.succ, b j.succ, b 0]
  let τ := ∑ i, μ i
  let R := -4 * τ * n - n^2 + 2 * ∑ i, (t i)^2 +
    2 * ∑ i, (τ - μ i) * r i i + ∑ i, ∑ j, (r i j)^2
  have heq : calibrationOperator g f (halfScalarWeight g) x =
      ((∑ i, (μ i)^2) - τ^2) + R := halfScalarWeight_principal_reaction hn x b ho μ hdiag
  have hp : ((∑ i, (μ i)^2) - τ^2) = -2*w*l - (l^2-c^2)/2 :=
    principal_scalar_reaction_in_signed_variables μ
  have hbound : |R| ≤ (36*A*B + 16*B^2) * signedBandError (f x) :=
    scalar_radial_error_bound (μ := μ) (t := t) (r := r) (n := n)
      hA.le he he' mu (ric 0) (fun i => ric i.succ) rm
  exact abs_sub_le_of_remainder (heq.trans (congrArg (fun y : ℝ => y + R) hp)) hbound

end RicciFlow.VolumeDichotomy
