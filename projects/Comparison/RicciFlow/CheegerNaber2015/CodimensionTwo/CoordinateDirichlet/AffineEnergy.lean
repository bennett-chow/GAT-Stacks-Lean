import DifferentialGeometry.Analysis.Elliptic.Euclidean.Dirichlet.SmoothSolution
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.ClassicalDivergence

/-! Perturbative Dirichlet energy for the harmonic replacement of affine coordinates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ContDiff
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- A constant flux has zero divergence on every zero-trace Sobolev test. -/
theorem divergenceRHSOfField_const_eq_zero {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (v : Euc d) {w : Euc d → ℝ} (hw : MemH01 w Ω)
    (H : MemW1pWitness 2 w Ω) : divergenceRHSOfField (fun _ => v) H = 0 := by
  have hdiv : HasWeakDiv (0 : Euc d → ℝ) (fun _ => v) Ω := by
    change HasWeakDiv (fun _ : Euc d => (0 : ℝ)) (fun _ => v) Ω
    simpa
      using hasWeakDiv_of_contDiffOn (F := fun _ => v) hΩ (fun _ => contDiffOn_const)
  have he := weakProblemRHSOfField_eq_integral hΩ (memLp_const v)
    (MemLp.zero : MemLp (0 : Euc d → ℝ) 2 (volume.restrict Ω)) hdiv hw
  rwa [weakProblemRHSOfField_eq_of_memH01 hΩ hw H, show (∫ x in Ω, (0 : Euc d → ℝ) x * w x) = 0
    by simp] at he

/-- The energy error in replacing an affine function is controlled by the difference between
its true elliptic flux and its Euclidean constant flux, with no coefficient derivatives. -/
theorem affine_dirichlet_energy_le_flux_error {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (A : EllipticCoeff d Ω) {w ℓ : Euc d → ℝ}
    (hw : MemH01 w Ω) (H : MemW1pWitness 2 w Ω) (hℓ : MemW1pWitness 2 ℓ Ω)
    (v : Euc d) (hgrad : hℓ.weakGrad =ᵐ[volume.restrict Ω] fun _ => v)
    (hh : IsHomogeneousWeakSolution A (fun x => w x + ℓ x)) :
    (∫ x in Ω, ‖H.weakGrad x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      A.lam⁻¹ * (∫ x in Ω, ‖matMulE (A.a x) v - v‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  let G (x : Euc d) := matMulE (A.a x) v
  let F (x : Euc d) := G x - v
  have hG : MemLp G 2 (volume.restrict Ω) := A.memLp_matMulE (memLp_const v)
  have hF : MemLp F 2 (volume.restrict Ω) := hG.sub (memLp_const v)
  have h₀ := hh.2 (H.add hℓ) w hw H
  rw [bilinFormOfCoeff_add_left] at h₀
  have hGc := integrable_divergenceRHSIntegrandOfField hG H
  have hvc := integrable_divergenceRHSIntegrandOfField (memLp_const v) H
  change Integrable (fun x => ⟪G x, H.weakGrad x⟫) (volume.restrict Ω) at hGc
  change Integrable (fun x => ⟪v, H.weakGrad x⟫) (volume.restrict Ω) at hvc
  have hGc' : bilinFormOfCoeff A hℓ H = ∫ x in Ω, ⟪G x, H.weakGrad x⟫ := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    change ⟪matMulE (A.a x) (hℓ.weakGrad x), H.weakGrad x⟫ = _
    rw [hx]
  have hv := divergenceRHSOfField_const_eq_zero hΩ v hw H
  have hc : (∫ x in Ω, ⟪v, H.weakGrad x⟫) = 0 := neg_eq_zero.mp hv
  have hR : bilinFormOfCoeff A H H = weakProblemRHSOfField (Ω := Ω) F w := by
    rw [weakProblemRHSOfField_eq_of_memH01 hΩ hw H]
    change _ = -(∫ x in Ω, ⟪G x - v, H.weakGrad x⟫)
    simp_rw [inner_sub_left]
    rw [integral_sub hGc hvc, hc, sub_zero, ← hGc']
    linarith only [h₀]
  exact weakSolution_stability A hw H (by positivity) (weakProblemRHSOfField_bound hΩ hF) hR

end DeGiorgi
