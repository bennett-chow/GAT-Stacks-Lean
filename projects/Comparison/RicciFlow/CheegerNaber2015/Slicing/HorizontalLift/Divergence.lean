/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Derivative

/-!
# Divergence and weight transport of the horizontal lift

Harmonicity cancels each coefficient times the divergence of the corresponding
gradient. The remaining terms are controlled by bounded derivatives of the
smooth cutoff inverse and by the actual component Hessians.
-/

noncomputable section

open Bundle Manifold Set Finset
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem divergence_finset {ι : Type*} (g : SmoothRiemannianMetric I M)
    (Y : ι → (x : M) → TangentSpace I x) (x : M) (s : Finset ι)
    (hY : ∀ a, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => TotalSpace.mk' E y (Y a y)) x) :
    divergence (LeviCivita g) (∑ a ∈ s, Y a) x = ∑ a ∈ s, divergence (LeviCivita g) (Y a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact divergence_zero _ _
  | insert a s ha ih =>
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y => TotalSpace.mk' E y ((∑ i ∈ s, Y i) y)) x := by
      simp only [Finset.sum_apply]
      exact MDifferentiableAt.sum_section (fun i _ => hY i)
    rw [sum_insert ha, sum_insert ha, divergence_add _ inferInstance (hY a) hsum, ih]

/-- The divergence reduces to the sum of the genuinely varying coefficient
derivatives, under harmonicity of the components at the point in question. -/
theorem divergence_field_eq (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {x : M} (hx : x ∈ U)
    (hh : ∀ a, laplacian (LeviCivita g) g (u a) x = 0) :
    divergence (LeviCivita g) (field g u hθ v) x =
      ∑ a, mvfderiv I (component g u hθ v a) x (gradFun g (u a) x) := by
  let Y := fun a : Fin k => component g u hθ v a • gradFun g (u a)
  have hc a := (contMDiffOn_component g u hθ hθ1 v a hU hu).contMDiffAt (hU.mem_nhds hx)
    |>.mdifferentiableAt (by simp)
  have hg a := (contMDiffOn_gradFun_section g hU (hu a)).contMDiffAt (hU.mem_nhds hx)
    |>.mdifferentiableAt (by simp)
  have hY : field g u hθ v = ∑ a, Y a := by
    funext y
    simp only [Y, field, Finset.sum_apply]
    rfl
  rw [hY, divergence_finset g Y x univ (fun a => (hc a).smul_section (hg a))]
  apply sum_congr rfl
  intro a _
  rw [show divergence (LeviCivita g) (Y a) x = _ from
    divergence_smul (LeviCivita g) inferInstance (hc a) (hg a)]
  have hz : divergence (LeviCivita g) (gradFun g (u a)) x = 0 := hh a
  rw [hz, mul_zero, zero_add]

/-- The common transport-cost constant depends only on the target rank and
matrix tolerance. The choice takes place in finite-dimensional coefficient space. -/
def transportConstant (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) : ℝ :=
  (k + 1) * (8 * (exists_profile_derivative_bound k hθ (by linarith)).choose)

theorem transportConstant_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) :
    0 < transportConstant k hθ hθh := by
  have hD := (exists_profile_derivative_bound k hθ (by linarith)).choose_spec.1
  unfold transportConstant
  positivity

/-- A single rank- and tolerance-dependent constant bounds both the actual
divergence and the change of the good weight along unit target translations. -/
theorem transport_cost_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {x : M} (hx : x ∈ U)
    (hh : ∀ a, laplacian (LeviCivita g) g (u a) x = 0)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (v : Target k) (hv : ‖v‖ ≤ 1) :
    |mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
      |divergence (LeviCivita g) (field g u hθ v) x| ≤
        transportConstant k hθ hθh * hessianSum g u x := by
  have hθ1 : θ < 1 := by linarith
  let D := (exists_profile_derivative_bound k hθ hθ1).choose
  obtain ⟨hD, hprof⟩ := (exists_profile_derivative_bound k hθ hθ1).choose_spec
  change 0 < D at hD
  let H := hessianSum g u x
  have hH : 0 ≤ H := hessianSum_nonneg g u x
  have hC (a : Fin k) :
      |mvfderiv I (component g u hθ v a) x (gradFun g (u a) x)| ≤ 8 * D * H := by
    apply (abs_mfderiv_component_le g u hU hu hθ hθ1 hD.le hx (hprof _).1 hG v a _).trans
    calc
      _ ≤ D * ((4 * H) * 2) * 1 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG a) (by positivity)) hD.le)
          hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdiv : |divergence (LeviCivita g) (field g u hθ v) x| ≤ k * (8 * D * H) := by
    rw [divergence_field_eq g u hU hu hθ hθ1 v hx hh]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin k, 8 * D * H := sum_le_sum (fun a _ => hC a)
      _ = _ := by simp [nsmul_eq_mul]
  have hspeed := speed_field_le g u hθ hθh v x
  have hX : Real.sqrt (g.inner x (field g u hθ v x) (field g u hθ v x)) ≤ 2 := by
    apply hspeed.trans
    calc
      _ ≤ (1 + 2 * θ) * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ _ := by linarith
  have hq := (abs_mfderiv_goodWeight_le g u hU hu hθ hD.le hx (hprof _).2 hG
    (field g u hθ v x)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * H by positivity)) hD.le)
  exact (add_le_add hq hdiv).trans_eq (by dsimp [H, D, transportConstant]; ring)

end DifferentialGeometry.HorizontalLift
