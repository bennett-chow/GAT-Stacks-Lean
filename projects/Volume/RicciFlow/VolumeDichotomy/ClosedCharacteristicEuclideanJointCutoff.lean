/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhase
import Mathlib.Analysis.Calculus.MeanValue

/-! # Actual joint convolution cutoff on a finite spacetime coordinate patch

The input is the raw radius phase, with its joint local modulus. McShane
extension and Euclidean convolution construct one jointly smooth cutoff.
No time derivative of a separately chosen spatial cutoff is assumed.
-/
noncomputable section
open Set Filter DifferentialGeometry
open scoped ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Local coordinate convolution approximates the same raw radius phase
with its joint Lipschitz scale unchanged. This is the input for global
noncompact partition gluing; no cutoff has been assumed. -/
theorem exists_smooth_joint_radius_phase_approximation
    (R : A → ℝ≥0∞) (r : ℝ) (U : Set A) (L : ℝ≥0)
    (phase : LipschitzOnWith L (fun x => characteristicRadiusPhase r (R x)) U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : A → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith L G ∧
      ∀ x ∈ U, |G x - characteristicRadiusPhase r (R x)| < ε := by
  obtain ⟨F, lipF, agree⟩ := phase.extend_real
  obtain ⟨G, smoothG, lipG, converge⟩ := lipF.exists_contDiff_lipschitz_tendstoUniformly
  obtain ⟨n, close⟩ := ((Metric.tendstoUniformly_iff.mp converge) ε hε).exists
  refine ⟨G n, smoothG n, lipG n, ?_⟩
  intro x hx
  have eq : characteristicRadiusPhase r (R x) = F x := agree hx
  rw [eq]
  simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using close x

/-- A joint Lipschitz modulus of the actual raw radius phase constructs a
single joint smooth cutoff on the coordinate patch, with exact plateaus and
all-direction derivative control. The phase may take infinite radius inputs. -/
theorem exists_joint_radius_cutoff_on_euclidean_patch
    (R : A → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (U : Set A) (L : ℝ≥0)
    (phase : LipschitzOnWith L (fun x => characteristicRadiusPhase r (R x)) U) :
    ∃ η : A → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ U, R x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x ∈ U, ENNReal.ofReal (2 * r) ≤ R x → η x = 1) ∧
      ∀ x (v : A), |fderiv ℝ η x v| ≤
        (Closing.splittingTrajectorySpatialCutoffConstant * L) * ‖v‖ := by
  let D := Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 < D := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  have hd := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).2
  let C : ℝ≥0 := ⟨Closing.splittingTrajectorySpatialCutoffConstant,
    Closing.splittingTrajectorySpatialCutoffConstant_pos.le⟩
  let ψ : ℝ → ℝ := fun z => 1 - Real.smoothCutoff (1 / 4) (3 / 4) z
  have smoothψ : ContDiff ℝ ∞ ψ := contDiff_const.sub (Real.contDiff_smoothCutoff _ _)
  have lipψ : LipschitzWith C ψ := by
    apply lipschitzWith_of_nnnorm_deriv_le (smoothψ.differentiable (by simp))
    intro z
    apply NNReal.coe_le_coe.mp
    change |deriv ψ z| ≤ (C : ℝ)
    have derivative : deriv ψ z = -deriv (Real.smoothCutoff (1 / 4) (3 / 4)) z := by
      have eq : ψ = (fun _ : ℝ => (1 : ℝ)) - Real.smoothCutoff (1 / 4) (3 / 4) := rfl
      rw [eq]
      simpa only [zero_sub] using ((hasDerivAt_const z (1 : ℝ)).sub
        ((Real.contDiff_smoothCutoff _ _).differentiable (by simp) z).hasDerivAt).deriv
    rw [derivative, abs_neg]
    have bound := hd (1 / 4) (3 / 4) (by norm_num) z
    change |deriv (Real.smoothCutoff (1 / 4) (3 / 4)) z| ≤ D / ((3 / 4) - (1 / 4)) at bound
    change |deriv (Real.smoothCutoff (1 / 4) (3 / 4)) z| ≤ 10 * D
    have two := bound.trans_eq (show D / ((3 / 4) - (1 / 4)) = 2 * D by ring)
    linarith
  obtain ⟨G, smoothG, lipG, error⟩ :=
    exists_smooth_joint_radius_phase_approximation R r U L phase (ε := 1 / 8) (by norm_num)
  let η : A → ℝ := ψ ∘ G
  have smooth : ContDiff ℝ ∞ η := smoothψ.comp smoothG
  have lip : LipschitzWith (C * L) η := lipψ.comp lipG
  refine ⟨η, smooth, ?_, ?_, ?_, ?_⟩
  · intro x
    have range := Real.smoothCutoff_mem_Icc (1 / 4) (3 / 4) (G x)
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (G x) ∈ Icc 0 1
    constructor <;> linarith [range.1, range.2]
  · intro x hx small
    have low := characteristicRadiusPhase_nonpos_of_radius_le hr small
    have near := (abs_lt.mp (error x hx)).2
    have left : G x ≤ 1 / 4 := by linarith
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (G x) = 0
    rw [Real.smoothCutoff_eq_one (by norm_num) left, sub_self]
  · intro x hx large
    have high := characteristicRadiusPhase_eq_one_of_radius_ge hr large
    have near := (abs_lt.mp (error x hx)).1
    have right : 3 / 4 ≤ G x := by linarith
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (G x) = 1
    rw [Real.smoothCutoff_eq_zero (by norm_num) right, sub_zero]
  · intro x v
    calc
      _ = ‖fderiv ℝ η x v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η x‖ * ‖v‖ := (fderiv ℝ η x).le_opNorm v
      _ ≤ (C * L : ℝ≥0) * ‖v‖ := mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _)
      _ = _ := by rfl

/-- Uniform temporal and spatial moduli of the same raw radius phase
construct one genuinely joint smooth cutoff on a product coordinate patch.
The two constants precede every point and the smoothing choice. -/
theorem exists_joint_radius_cutoff_on_product_patch
    (R : ℝ × A → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (J : Set ℝ) (U : Set A)
    (Lt Lx : ℝ≥0)
    (time : ∀ x ∈ U, LipschitzOnWith Lt (fun t => characteristicRadiusPhase r (R (t, x))) J)
    (space : ∀ t ∈ J, LipschitzOnWith Lx (fun x => characteristicRadiusPhase r (R (t, x))) U) :
    ∃ η : ℝ × A → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x ∈ J ×ˢ U, R x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x ∈ J ×ˢ U, ENNReal.ofReal (2 * r) ≤ R x → η x = 1) ∧
      ∀ x (v : ℝ × A), |fderiv ℝ η x v| ≤
        (Closing.splittingTrajectorySpatialCutoffConstant * (Lt + Lx : ℝ≥0)) * ‖v‖ := by
  let f (t : J) (x : U) := characteristicRadiusPhase r (R (t.val, x.val))
  have ht : ∀ x : U, LipschitzWith Lt (fun t : J => f t x) := by
    intro x s t
    exact time x.val x.property s.property t.property
  have hx : ∀ t : J, LipschitzWith Lx (f t) := by
    intro t x y
    exact space t.val t.property x.property y.property
  have joint := LipschitzWith.uncurry ht hx
  apply exists_joint_radius_cutoff_on_euclidean_patch R hr (J ×ˢ U) (Lt + Lx)
  intro p hp q hq
  exact joint (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)

end RicciFlow.VolumeDichotomy
