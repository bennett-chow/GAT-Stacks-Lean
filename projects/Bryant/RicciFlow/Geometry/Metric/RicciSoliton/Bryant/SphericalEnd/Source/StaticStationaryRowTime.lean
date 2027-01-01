/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat

/-! # Propagating a uniform initial time estimate by the stationary heat semigroup -/
open Set Filter MeasureTheory ProbabilityTheory Real Bamler MetricFlow
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {M : Type*} [TopologicalSpace M] {F : MetricFlow.{u} (Iio (0 : ℝ))}
  (e : SliceCoordinates M F) {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  {sm : (M → ℝ) → Prop} {L : (M → ℝ) → M → ℝ}

private theorem row_repr (s t : Iio (0 : ℝ)) (hst : s ≤ t) (φ : M → ℝ) (x : M) :
    kernelEvolutionIn e s φ t x = ∫ z, φ ((e s).symm z) ∂F.kernel s t hst (e t x) := by
  unfold kernelEvolutionIn
  rw [dite_eq_left (show (t : ℝ) ∈ Iio 0 ∧ (s : ℝ) ≤ t from ⟨t.property, hst⟩)]

/-- Stationarity and composition give the same uniform Lipschitz bound at every pair of
positive elapsed times as the sup-norm bound measured from the initial test. -/
theorem lipschitz_row_time_of_initial_bound
    (he : IsGeometricPresentation e d sm (fun _ => L)) {φ : M → ℝ} (hφ : sm φ)
    (hcont : ∀ ψ, sm ψ → Continuous ψ) (hK : HasCompactSupport φ) (hn : ∀ z, 0 ≤ φ z)
    (C : ℝ≥0) (hC : ∀ (s t : Iio (0 : ℝ)), s < t → ∀ x,
      |kernelEvolutionIn e s φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - s))
    (s : Iio (0 : ℝ)) (x : M) :
    LipschitzOnWith C (fun r => kernelEvolutionIn e s φ r x) (Ioo (s : ℝ) 0) := by
  have hslab (a b : Iio (0 : ℝ)) : Icc (a : ℝ) b ⊆ Iio 0 := fun _ hz => hz.2.trans_lt b.property
  have H (r v : ℝ) (hr : r ∈ Ioo (s : ℝ) 0) (hv : v ∈ Ioo (s : ℝ) 0) (hrv : r < v) :
      |kernelEvolutionIn e s φ v x - kernelEvolutionIn e s φ r x| ≤ (C : ℝ) * (v - r) := by
    let b : Iio (0 : ℝ) := ⟨(s : ℝ) + (v - r), by exact mem_Iio.mpr (by linarith [hr.1,hv.2])⟩
    let R : Iio (0 : ℝ) := ⟨r, hr.2⟩
    let V : Iio (0 : ℝ) := ⟨v, hv.2⟩
    have hsb : s < b := by change (s : ℝ) < s + (v - r); linarith
    have hbv : b < V := by change (s : ℝ) + (v - r) < v; linarith [hr.1]
    have hdiff : (b : ℝ) - s = v - r := by dsimp [b]; ring
    have heq := he.kernelEvolution_eq_of_sub_eq s R b V hr.1 hbv (hslab s R) (hslab b V)
      (by dsimp [b, R, V]; ring) hφ hK hn x
    let ν := F.kernel b V hbv.le (e V x)
    let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (F.kernel b V hbv.le _))
    let ψ := fun y : F.Slice b => φ ((e b).symm y)
    let W := fun y : F.Slice b => kernelEvolutionIn e s φ b ((e b).symm y)
    have hrep : kernelEvolutionIn e s φ V x = ∫ y, W y ∂ν := by
      rw [row_repr e s V (hsb.le.trans hbv.le), ← F.kernel_comp s b V hsb.le hbv.le]
      have hi := ((hcont _ hφ).comp (e s).symm.continuous).integrable_of_hasCompactSupport
        (hK.comp_homeomorph (e s).symm) (μ := (F.kernel s b hsb.le ∘ₖ F.kernel b V hbv.le) (e V x))
      have hc := Kernel.integral_comp hi
      simp only [Function.comp_apply] at hc
      rw [hc]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp only [W, row_repr e s b hsb.le, Homeomorph.apply_symm_apply]
    have hψ : Integrable ψ ν :=
      ((hcont _ hφ).comp (e b).symm.continuous).integrable_of_hasCompactSupport
        (hK.comp_homeomorph (e b).symm)
    have hW : Continuous W := (hcont _ (((he.solves s b hsb (hslab s b) φ hφ hK hn).2.2 b
      ⟨hsb, le_rfl⟩).1)).comp (e b).symm.continuous
    have hbound (y : F.Slice b) : ‖W y - ψ y‖ ≤ (C : ℝ) * (v - r) := by
      simpa only [hdiff, Real.norm_eq_abs, W, ψ] using hC s b hsb ((e b).symm y)
    have hsub : Integrable (W - ψ) ν := Integrable.of_bound
      ((hW.sub ((hcont _ hφ).comp (e b).symm.continuous)).stronglyMeasurable.aestronglyMeasurable)
      _ (Eventually.of_forall hbound)
    have hWi : Integrable W ν := by simpa using hsub.add hψ
    change |kernelEvolutionIn e s φ V x - kernelEvolutionIn e s φ R x| ≤ _
    rw [hrep, heq, row_repr e b V hbv.le]
    change |(∫ y, W y ∂ν) - ∫ y, ψ y ∂ν| ≤ _
    rw [← integral_sub hWi hψ]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hbound)
  apply LipschitzOnWith.of_dist_le_mul
  intro r hr v hv
  rcases lt_trichotomy r v with h | rfl | h
  · rw [dist_comm, dist_comm r v, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
    exact H r v hr hv h
  · simp
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
  exact H v r hv hr h

end
end BryantBlueprint.SphericalEnd
