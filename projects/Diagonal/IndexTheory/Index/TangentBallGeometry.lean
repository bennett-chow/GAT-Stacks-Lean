import IndexTheory.Index.C2Carleman
import IndexTheory.Index.SeparatedCutoffError
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.TangentBallGeometry
open Set Filter MeasureTheory CarlemanBallWeight ExponentialPrincipal
open scoped ContDiff Topology InnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

def symmetricGram (G : E → Fin d → Fin d → ℝ) (x : E) (i j : Fin d) : ℝ :=
  (G x i j+G x j i)/2

theorem symmetricGram_symm (G : E → Fin d → Fin d → ℝ) (x : E) (i j : Fin d) :
    symmetricGram G x i j=symmetricGram G x j i := by
  unfold symmetricGram
  rw [add_comm]

theorem symmetricGram_eq {Ω : Set E} (G : E → Fin d → Fin d → ℝ)
    (hs : ∀ x ∈ Ω, ∀ i j, G x i j=G x j i) {x : E} (hx : x ∈ Ω) (i j : Fin d) :
    symmetricGram G x i j=G x i j := by
  unfold symmetricGram
  rw [← hs x hx i j]
  ring

theorem symmetricGram_smooth {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) Ω) :
    ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => symmetricGram G y i j) x := by
  intro x hx i j
  exact (((hG i j x hx).contDiffAt (hΩ.mem_nhds hx)).add
    ((hG j i x hx).contDiffAt (hΩ.mem_nhds hx))).div_const 2

/-- Symmetrizing away from the coefficient domain does not change the
original scalar-principal equation at any point of that domain. -/
theorem principal_symmetricGram {Ω : Set E} (G : E → Fin d → Fin d → ℝ)
    (hs : ∀ x ∈ Ω, ∀ i j, G x i j=G x j i) (w : E → F) {x : E} (hx : x ∈ Ω) :
    ScalarPrincipalCutoff.principal (symmetricGram G) dirs w x =
      ScalarPrincipalCutoff.principal G dirs w x := by
  simp only [ScalarPrincipalCutoff.principal,symmetricGram_eq G hs hx]

/-- The genuine curved tangent weight has positive energy at the tangent
point for the supplied uniformly elliptic scalar principal form. -/
theorem base_energy_pos (G : E → Fin d → Fin d → ℝ) {z p : E} (hpz : p ≠ z)
    (ell : ℝ) (hell : 0 < ell)
    (he : ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G p i j*ξ i*ξ j) :
    0 < energy G dirs (base z p) p := by
  let ξ : E := (-2:ℝ) • (p-z)
  have hξ : ξ ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpz)
  have hdf (i : Fin d) : fderiv ℝ (base z p) p (dirs i) = ξ i := by
    rw [base_fderiv]
    simp only [sub_self,inner_zero_left,mul_zero,sub_zero,ξ,
      EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,
      PiLp.smul_apply,smul_eq_mul]
  have heq : (∑ i, ∑ j, G p i j*ξ i*ξ j) = energy G dirs (base z p) p := by
    simp only [energy,hdf]
  exact (mul_pos hell (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le ((he ξ).trans_eq heq)

/-- Construct a compact proof ball, a strictly interior smooth cutoff and
an inner closed ball with a genuine strict base-weight gap. Coefficient
ellipticity yields the positive weight energy; no Carleman/vanishing
premise or zero-neighborhood conclusion is inserted. -/
theorem exists_tangent_weight_data {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    {z p : E} (hp : p ∈ Ω) (hpz : p ≠ z)
    (ell : ℝ) (hell : 0 < ell)
    (hEll : ∀ x ∈ Ω, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j) :
    ∃ R m δ : ℝ, ∃ χ : E → ℝ,
      0 < R ∧ 0 < m ∧ 0 < δ ∧ δ ≤ R/8 ∧
      Metric.closedBall p R ⊆ Ω ∧
      (∀ x ∈ Metric.closedBall p R, m ≤ energy G dirs (base z p) x) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball p R ∧
      EqOn χ (fun _ => 1) (Metric.ball p (R/4)) ∧
      (∀ x ∈ Metric.closedBall p δ, -(R/4)^2/2 < base z p x) ∧
      ∀ w : E → F, EqOn w 0 (Metric.ball z (dist p z)) →
        ∀ x ∈ Function.support (SeparatedCutoffError.density G dirs χ w),
          base z p x ≤ -(R/4)^2 := by
  obtain ⟨R,m,L,hR,hm,_,hRΩ,henergy,_⟩ :=
    exists_positive_energy_ball hΩ G dirs hG (base z p) (base_smooth z p) hp
      (base_energy_pos G hpz ell hell (hEll p hp))
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩ := exists_cutoff p hR
  have hr : 0 < R/4 := by linarith
  obtain ⟨δ,hδ,hδr,hgap⟩ := exists_inner_weight_gap z p hr
  refine ⟨R,m,δ,χ,hR,hm,hδ,by linarith,hRΩ,henergy,hχ,hχc,hχs,hχone,hgap,?_⟩
  intro w hw
  exact SeparatedCutoffError.density_weight_separation G dirs χ w z p (R/4) hr hw hχone

end IndexTheory.Index.TangentBallGeometry
#lint- only unusedArguments simpNF synTaut
