/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.H01Poincare

/-! Actual zero-Dirichlet solutions for L2 scalar forcing on bounded open domains. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

/-- One domain constant controls existence and gradient energy for every
uniformly elliptic coefficient field and every actual L2 scalar forcing.
The equation is -div(A grad u)=f and zero trace is H01 membership; no
smoothness of the domain boundary or continuous boundary values are asserted. -/
theorem exists_uniform_l2_dirichlet_bound {Ω : Set E}
    (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : EllipticCoeff d Ω) (f : E → ℝ)
      (hf : MemLp f 2 (volume.restrict Ω)),
      ∃ u : E → ℝ,
        IsWeakSolution (d := d) ⟨Ω, hΩ, hΩbdd, A, fun v => ∫ x in Ω, f x * v x⟩ u ∧
        (∀ hu : MemW1pWitness 2 u Ω,
          ‖gradLpOfWitness hu‖ ≤ A.lam⁻¹ * C * ‖hf.toLp f‖) ∧
        ∀ v : E → ℝ,
          IsWeakSolution (d := d) ⟨Ω, hΩ, hΩbdd, A, fun w => ∫ x in Ω, f x * w x⟩ v →
            u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨C, hC, hP⟩ := exists_poincare_bound_for_memH01 hd hΩ hΩbdd
  refine ⟨C, hC, ?_⟩
  intro A f hf
  let rhs := fun v : E → ℝ => ∫ x in Ω, f x * v x
  have hbound (v : E → ℝ) (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
      |rhs v| ≤ (C * ‖hf.toLp f‖) * ‖gradLpOfWitness hv‖ := by
    have heq : ⟪hf.toLp f, hv.memLp.toLp v⟫_ℝ = rhs v := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hv.memLp] with x hx hy
      rw [hx, hy]
      exact real_inner_comm _ _ |>.trans (by rfl)
    have hh := abs_real_inner_le_norm (hf.toLp f) (hv.memLp.toLp v)
    rw [heq] at hh
    have hp := mul_le_mul_of_nonneg_left (hP hv0 hv) (norm_nonneg (hf.toLp f))
    convert hh.trans hp using 1
    ring
  have hbounded : ∃ D, 0 ≤ D ∧ ∀ v : E → ℝ, MemH01 v Ω →
      ∀ hv : MemW1pWitness 2 v Ω,
        |rhs v| ≤ D * (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
    refine ⟨C * ‖hf.toLp f‖, mul_nonneg hC (norm_nonneg _), ?_⟩
    intro v hv0 hv
    rw [← norm_gradLpOfWitness_eq]
    exact hbound v hv0 hv
  obtain ⟨u, hu⟩ := weakProblem_exists hd hΩ hΩbdd A rhs
    (by
      intro v w hv hw
      dsimp only [rhs]
      simp_rw [mul_add]
      exact integral_add (hf.integrable_mul (MemW01p.memW1p hv).1)
        (hf.integrable_mul (MemW01p.memW1p hw).1))
    (by
      intro c v _
      dsimp only [rhs]
      simp_rw [← mul_assoc, mul_comm (f _) c, mul_assoc]
      exact integral_const_mul c _)
    hbounded
  refine ⟨u, hu, ?_, fun _ hv => weakProblem_unique hd hu hv⟩
  intro hwu
  have he := weakSolution_stability A hu.1 hwu (rhs := rhs)
    (C_F := C * ‖hf.toLp f‖) (mul_nonneg hC (norm_nonneg _))
    (fun v hv0 hv => by rw [← norm_gradLpOfWitness_eq]; exact hbound v hv0 hv)
    (hu.2 hwu u hu.1 hwu)
  rw [← norm_gradLpOfWitness_eq] at he
  simpa only [mul_assoc] using he
end DeGiorgi
