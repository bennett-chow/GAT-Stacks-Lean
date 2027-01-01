import IndexTheory.Geometry.SphereHarmonic
import IndexTheory.Analysis.CotZeta
import IndexTheory.Geometry.EtaEvenSmallTimeUnconditional3

/-!
# The eta invariant of a round space form `S³/Γ` is its cotangent defect

For a finite group `Γ` of unit quaternions acting on the round three-sphere by `x ↦ x γ⁻¹`, the
canonical spectrum of the even odd signature operator `B` of `S³/Γ` has multiplicities
`(1/|Γ|) Σ_γ tr(γ^* | E_μ(S³))`; these traces are computed from the harmonic polynomial model of
the eigenspaces and the `SU(2)` character. The eta series becomes `(1/|Γ|) Σ_γ etaTerm γ s`, an
entire function whose value at `0` is `(1/|Γ|) Σ_{γ ≠ 1} cot² (θ_γ / 2)`. Hence
`η_even(S³/Γ) = cotangentDefect` (`etaEven_eq_cotangentDefect`); in particular
`η_even(S³/D*_{8n}) = (8n² + 1)/(12n)` and `η_even(S³/2I) = 361/180`.
-/


/-! ## The spectrum of `B` on the round `S³` with `Γ`-traces -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SpaceFormEta

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact6 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic Quaternion

/-! ### Arithmetic of the eigenvalues -/

/-- The irrational eigenvalues `√((n+1)(n+3))` of `B` on `S³`. -/
def sqrtEig (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 3))

theorem sqrtEig_sq (n : ℕ) : sqrtEig n ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 3) :=
  Real.sq_sqrt (by positivity)

theorem sqrtEig_bounds (n : ℕ) : ((n : ℝ) + 1 < sqrtEig n) ∧ (sqrtEig n < (n : ℝ) + 2) := by
  have h := sqrtEig_sq n
  have h0 : 0 ≤ sqrtEig n := Real.sqrt_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> nlinarith

theorem sqrtEig_ne_nat (n k : ℕ) : sqrtEig n ≠ k := by
  intro h
  obtain ⟨h1, h2⟩ := sqrtEig_bounds n
  rw [h] at h1 h2
  have e1 : n + 1 < k := by exact_mod_cast h1
  have e2 : k < n + 2 := by exact_mod_cast h2
  omega

theorem sq_ne_mul_add_two (m j : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ 2 ≠ (j : ℝ) * (j + 2) := by
  intro h
  have h' : m ^ 2 = j * (j + 2) := by exact_mod_cast h
  rcases le_or_gt (j + 1) m with hj | hj <;> nlinarith

/-- The eigenvalues of the frame form of `B` in harmonic degree `j`. -/
def InSpec (j : ℕ) (μ : ℝ) : Prop :=
  if j = 0 then μ = 2 ∨ μ = 0 else μ = j + 2 ∨ μ = -j ∨ μ ^ 2 = j * (j + 2)

theorem inSpec_A {n j : ℕ} (h : InSpec j ((n : ℝ) + 2)) : j = n := by
  unfold InSpec at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs at h with hj
  · subst hj
    rcases h with h | h
    · have : (n : ℝ) = 0 := by linarith
      exact_mod_cast this.symm
    · linarith
  · have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases h with h | h | h
    · have : (n : ℝ) = j := by linarith
      exact_mod_cast this.symm
    · linarith
    · exact absurd (by push_cast; linarith [h] : ((n + 2 : ℕ) : ℝ) ^ 2 = (j : ℝ) * (j + 2))
        (sq_ne_mul_add_two (n + 2) j (by omega))

theorem inSpec_B {n j : ℕ} (h : InSpec j (-((n : ℝ) + 1))) : j = n + 1 := by
  unfold InSpec at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs at h with hj
  · rcases h with h | h <;> linarith
  · have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases h with h | h | h
    · linarith
    · have : (j : ℝ) = n + 1 := by linarith
      exact_mod_cast this
    · exact absurd (by push_cast; linarith [h] : ((n + 1 : ℕ) : ℝ) ^ 2 = (j : ℝ) * (j + 2))
        (sq_ne_mul_add_two (n + 1) j (by omega))

theorem inSpec_P {n j : ℕ} (h : InSpec j (sqrtEig n)) : j = n + 1 := by
  unfold InSpec at h
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs at h with hj
  · rcases h with h | h
    · exact absurd (by exact_mod_cast h) (sqrtEig_ne_nat n 2)
    · linarith
  · have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases h with h | h | h
    · exact absurd (by exact_mod_cast h) (sqrtEig_ne_nat n (j + 2))
    · linarith
    · rw [sqrtEig_sq] at h
      have h2 : ((n + 2 : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
      have h3 : (n + 2) ^ 2 = (j + 1) ^ 2 := by exact_mod_cast h2
      have h4 := (Nat.pow_left_injective two_ne_zero) h3
      omega

theorem inSpec_N {n j : ℕ} (h : InSpec j (-sqrtEig n)) : j = n + 1 := by
  unfold InSpec at h
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs at h with hj
  · rcases h with h | h <;> linarith
  · have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases h with h | h | h
    · linarith
    · exact absurd (by linarith : sqrtEig n = (j : ℕ)) (sqrtEig_ne_nat n j)
    · rw [neg_sq, sqrtEig_sq] at h
      have h2 : ((n + 2 : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
      have h3 : (n + 2) ^ 2 = (j + 1) ^ 2 := by exact_mod_cast h2
      have h4 := (Nat.pow_left_injective two_ne_zero) h3
      omega

theorem inSpec_Z {j : ℕ} (h : InSpec j 0) : j = 0 := by
  unfold InSpec at h
  split_ifs at h with hj
  · exact hj
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    rcases h with h | h | h
    · linarith
    · linarith
    · nlinarith

/-! ### Vanishing of the frame eigenspaces outside the spectrum -/

theorem trace_liftW_id_restrict (j : ℕ) (μ : ℝ) :
    LinearMap.trace ℝ _ ((liftW (LinearMap.id :
        Module.End ℝ (Fischer.harmonic (σ := Fin 4) j))).restrict
      (mapsTo_ker_sub_smul (frameB (frameOp j)) _ (liftW_frameB _ (fun _ _ => rfl)) μ)) =
      finrank ℝ (LinearMap.ker (frameBSub j μ)) := by
  have h : (liftW (LinearMap.id : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j))).restrict
      (mapsTo_ker_sub_smul (frameB (frameOp j)) _ (liftW_frameB _ (fun _ _ => rfl)) μ) =
      LinearMap.id := by
    ext w : 2
    obtain ⟨⟨F, G⟩, hw⟩ := w
    simp [liftW_apply]
    rfl
  rw [h]
  have : Module.Free ℝ (LinearMap.ker (frameBSub j μ)) :=
    Module.Free.of_divisionRing ℝ (LinearMap.ker (frameBSub j μ))
  exact LinearMap.trace_id ℝ (LinearMap.ker (frameBSub j μ))

/-- Outside the frame spectrum the frame eigenspace is zero. -/
theorem ker_frameBSub_eq_bot {j : ℕ} {μ : ℝ} (h : ¬ InSpec j μ) :
    LinearMap.ker (frameBSub j μ) = ⊥ := by
  have ht := trace_ker_frameB_harmonic_any j LinearMap.id (fun _ _ => rfl) μ
  rw [trace_liftW_id_restrict] at ht
  unfold InSpec at h
  have h0 : finrank ℝ (LinearMap.ker (frameBSub j μ)) = 0 := by
    have : (finrank ℝ (LinearMap.ker (frameBSub j μ)) : ℝ) = 0 := by
      rw [ht]
      split_ifs at h ⊢ <;> simp_all
    exact_mod_cast this
  exact Submodule.finrank_eq_zero.mp h0

end SpaceFormEta

end IndexTheory

end

/-! ## Traces of the deck transformations on the eigenspaces of `B` on `S³` -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SpaceFormEta

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance qspFact7 : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic Quaternion

section Deck

variable {Γ : Type*} [Group Γ] [Fintype Γ] (ι : Γ →* unitary ℍ) (hι : Function.Injective ι)

omit [Fintype Γ] in
theorem normSq_iota (γ : Γ) : normSq (ι γ : ℍ) = 1 := normSq_eq_one_of_mem_unitary (ι γ).2

/-- `P ↦ P(x * star (ι γ))` on harmonic polynomials of degree `j`. -/
abbrev subH (γ : Γ) (j : ℕ) : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j) :=
  Fischer.substHarm (rightConjMulMatrix (ι γ : ℍ))
    (SU2Character.rightConjMulMatrix_transpose_mul (normSq_iota ι γ)) j

include hι in
/-- **Trace transfer.** If the eigenvalue `μ` occurs in the frame form only in degree `j₀`, the
trace of the deck transformation `ρ(γ)^*` on the `μ`-eigenspace of `B` on `S³` is its trace on
the frame eigenspace in `H_{j₀} × H_{j₀}³`. -/
theorem trace_sphereEigenPull_eq (γ : Γ) (μ : ℝ) (j₀ : ℕ)
    (h : ∀ j ≠ j₀, LinearMap.ker (frameBSub j μ) = ⊥) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ)
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ μ) =
      LinearMap.trace ℝ _ ((liftW (subH ι γ j₀)).restrict
        (mapsTo_ker_sub_smul (frameB (frameOp j₀)) _
          (liftW_frameB _ (substHarm_frameOp (normSq_iota ι γ) j₀)) μ)) := by
  have hmap := sphereEvenEigenspace_eq_map j₀ h
  let f : LinearMap.ker (frameBSub j₀ μ) →ₗ[ℝ] sphereEvenEigenspace μ :=
    ((bridge j₀).comp (LinearMap.ker (frameBSub j₀ μ)).subtype).codRestrict _
      (fun k => bridge_mem_eigenspace j₀ μ k.2)
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (bridge_injective j₀ (congrArg Subtype.val hab))
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    rw [hmap] at hu
    obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.mp hu
    exact ⟨⟨k, hk⟩, rfl⟩
  refine trace_eq_of_intertwine (M := LinearMap.ker (frameBSub j₀ μ))
    (N := sphereEvenEigenspace μ) (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩) _ _ fun m => ?_
  apply Subtype.ext
  exact evenPullback_bridge j₀ (ι γ) m

include hι in
theorem trace_sphereEigenPull_eq_zero (γ : Γ) (μ : ℝ)
    (h : ∀ j, LinearMap.ker (frameBSub j μ) = ⊥) :
    LinearMap.trace ℝ (sphereEvenEigenspace μ)
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ μ) = 0 := by
  have hbot := sphereEvenEigenspace_eq_bot h
  have : Subsingleton (sphereEvenEigenspace μ) := Submodule.subsingleton_iff_eq_bot.mpr hbot
  rw [show sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
      (quaternionRightAction_comp_free ι hι) γ μ = 0 from
    LinearMap.ext fun _ => Subsingleton.elim _ _]
  exact (LinearMap.trace ℝ (sphereEvenEigenspace μ)).map_zero

/-- The `SU(2)` character value `U_j(Re u)`. -/
abbrev chU (c : ℝ) (j : ℕ) : ℝ := (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval c

omit [Fintype Γ] in
theorem trace_subH (γ : Γ) (j : ℕ) :
    LinearMap.trace ℝ _ (subH ι γ j) = ((j : ℝ) + 1) * chU (ι γ : ℍ).re j :=
  SU2Character.trace_harm_rightConj (normSq_iota ι γ) j

include hι in
theorem trace_eig_A (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace ((n : ℝ) + 2))
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ ((n : ℝ) + 2)) =
      ((n : ℝ) + 3) * chU (ι γ : ℍ).re n := by
  rw [trace_sphereEigenPull_eq ι hι γ _ n
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_A hs)),
    trace_ker_frameB_harmonic_any _ (subH ι γ _) (substHarm_frameOp (normSq_iota ι γ) _),
    trace_subH]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : n ≠ 0 := hn.ne'
    rw [ite_eq_right (hn0), ite_eq_left (rfl)]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

include hι in
theorem trace_eig_B (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-((n : ℝ) + 1)))
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ (-((n : ℝ) + 1))) =
      (n : ℝ) * chU (ι γ : ℍ).re (n + 1) := by
  rw [trace_sphereEigenPull_eq ι hι γ _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_B hs)),
    trace_ker_frameB_harmonic_any _ (subH ι γ _) (substHarm_frameOp (normSq_iota ι γ) _),
    trace_subH]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right ((Nat.succ_ne_zero n)),
      ite_eq_right ((by push_cast; linarith)),
      ite_eq_left ((by push_cast; ring))]
  have : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

include hι in
theorem trace_eig_P (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (sqrtEig n))
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ (sqrtEig n)) =
      ((n : ℝ) + 2) * chU (ι γ : ℍ).re (n + 1) := by
  rw [trace_sphereEigenPull_eq ι hι γ _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_P hs)),
    trace_ker_frameB_harmonic_any _ (subH ι γ _) (substHarm_frameOp (normSq_iota ι γ) _),
    trace_subH]
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right ((Nat.succ_ne_zero n)),
      ite_eq_right ((by push_cast; linarith)),
    ite_eq_right ((by push_cast; linarith)),
    ite_eq_left ((by rw [sqrtEig_sq]; push_cast; ring))]
  push_cast
  ring

include hι in
theorem trace_eig_N (γ : Γ) (n : ℕ) :
    LinearMap.trace ℝ (sphereEvenEigenspace (-sqrtEig n))
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ (-sqrtEig n)) =
      ((n : ℝ) + 2) * chU (ι γ : ℍ).re (n + 1) := by
  rw [trace_sphereEigenPull_eq ι hι γ _ (n + 1)
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_N hs)),
    trace_ker_frameB_harmonic_any _ (subH ι γ _) (substHarm_frameOp (normSq_iota ι γ) _),
    trace_subH]
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ite_eq_right ((Nat.succ_ne_zero n)),
      ite_eq_right ((by push_cast; linarith)),
    ite_eq_right ((by push_cast; linarith)),
    ite_eq_left ((by rw [neg_sq, sqrtEig_sq]; push_cast; ring))]
  push_cast
  ring

include hι in
theorem trace_eig_Z (γ : Γ) :
    LinearMap.trace ℝ (sphereEvenEigenspace 0)
        (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
          (quaternionRightAction_comp_free ι hι) γ 0) = 1 := by
  rw [trace_sphereEigenPull_eq ι hι γ _ 0
      (fun j hj => ker_frameBSub_eq_bot fun hs => hj (inSpec_Z hs)),
    trace_ker_frameB_harmonic_any _ (subH ι γ _) (substHarm_frameOp (normSq_iota ι γ) _),
    trace_subH]
  simp [chU, Polynomial.Chebyshev.U_zero]

end Deck

end SpaceFormEta

end IndexTheory

end

/-! ## The eta series of a round space form `S³/Γ` -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SpaceFormEta

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic Quaternion
open SpectralEta CotZeta

/-- The eta weight `sign μ / |μ|^s`. -/
def wt (s : ℂ) (μ : ℝ) : ℂ := (SignType.sign μ : ℂ) / ((|μ| : ℝ) : ℂ) ^ s

theorem wt_zero (s : ℂ) : wt s 0 = 0 := by simp [wt]

theorem wt_neg (s : ℂ) (μ : ℝ) : wt s (-μ) = -wt s μ := by
  rw [wt, wt, Left.sign_neg, SignType.coe_neg, abs_neg, neg_div]

theorem wt_of_pos {s : ℂ} {μ : ℝ} (h : 0 < μ) : wt s μ = 1 / (μ : ℂ) ^ s := by
  simp [wt, sign_pos h, abs_of_pos h]

theorem norm_wt_of_pos {s : ℂ} {μ : ℝ} (h : 0 < μ) : ‖wt s μ‖ = μ ^ (-s.re) := by
  rw [wt_of_pos h, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos h,
    Real.rpow_neg h.le, one_div]

theorem norm_wt (s : ℂ) (μ : ℝ) : ‖wt s μ‖ = if μ = 0 then 0 else |μ| ^ (-s.re) := by
  split_ifs with h
  · rw [h, wt_zero, norm_zero]
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [show μ = -(-μ) by ring, wt_neg, norm_neg, norm_wt_of_pos (by linarith), abs_neg,
        abs_of_pos (by linarith)]
    · rw [norm_wt_of_pos h', abs_of_pos h']

/-- Summability of the eta series above a spectral gap. -/
theorem summable_wt {ι' : Type*} (lam : ι' → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ)) {s : ℂ}
    (hs : σ ≤ s.re) : Summable fun i => wt s (lam i) := by
  refine Summable.of_norm_bounded (hσ.mul_left (c ^ (σ - s.re))) fun i => ?_
  rw [norm_wt]
  split_ifs with h
  · have : 0 ≤ |lam i| ^ (-σ) := Real.rpow_nonneg (abs_nonneg _) _
    have : 0 ≤ c ^ (σ - s.re) := Real.rpow_nonneg hc.le _
    positivity
  · have hl : c ≤ |lam i| := (hgap i).resolve_left h
    have hpos : 0 < |lam i| := hc.trans_le hl
    have e : |lam i| ^ (-s.re) = |lam i| ^ (-σ) * |lam i| ^ (σ - s.re) := by
      rw [← Real.rpow_add hpos]
      ring_nf
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc hl (by linarith))
      (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Regrouping the eta series by eigenvalue.** -/
theorem hasSum_spectralEta_fiber {ι' : Type*} (lam : ι' → ℝ) (s : ℂ)
    (hsum : Summable fun i => wt s (lam i)) :
    HasSum (fun μ : ℝ => (Nat.card {i | lam i = μ} : ℂ) * wt s μ) (spectralEta lam s) := by
  have h := hsum.hasSum.tsum_fiberwise lam
  have he : spectralEta lam s = ∑' i, wt s (lam i) := rfl
  rw [he]
  refine h.congr_fun fun μ => ?_
  rw [tsum_congr (fun b : lam ⁻¹' {μ} => by rw [show lam b = μ from b.2]), tsum_const,
    nsmul_eq_mul]
  rfl

/-- Countability of an index set with finite sublevels. -/
theorem countable_of_finite_sublevels' {ι' : Type*} (lam : ι' → ℝ)
    (h : ∀ L : ℝ, {i | |lam i| ≤ L}.Finite) : Countable ι' := by
  have hu : (Set.univ : Set ι') ⊆ ⋃ n : ℕ, {i | |lam i| ≤ n} := fun i _ => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|lam i|)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have : (Set.univ : Set ι').Countable :=
    (Set.countable_iUnion fun n : ℕ => (h n).countable).mono hu
  exact Set.countable_univ_iff.mp this

/-! ### Chebyshev bounds and the twisted coefficients -/

theorem abs_chU_le {c : ℝ} (hc : |c| ≤ 1) (n : ℕ) : |chU c n| ≤ n + 1 := by
  set w : ℂ := ⟨c, Real.sqrt (1 - c ^ 2)⟩ with hw
  set z : ℂ := ⟨c, -Real.sqrt (1 - c ^ 2)⟩ with hz
  have hc2 : c ^ 2 ≤ 1 := by
    have := sq_abs c
    nlinarith [abs_nonneg c]
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hwz : w * z = 1 := by
    apply Complex.ext
    · simp only [hw, hz, Complex.mul_re, Complex.one_re]
      linear_combination hsq
    · simp only [hw, hz, Complex.mul_im, Complex.one_im]
      ring
  have hsum : w + z = Complex.ofRealHom (2 * c) := by
    apply Complex.ext
    · simp only [hw, hz, Complex.add_re, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
      ring
    · simp [hw, hz]
  have hS := SU2Character.pairSum_eq_chebyshev w z hwz c Complex.ofRealHom hsum n
  have hnw : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [hw]
    rw [hsq]
    simp
  have hnz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [hz, neg_sq]
    rw [hsq]
    simp
  have hb : ‖SU2Character.pairSum w z n‖ ≤ n + 1 := by
    unfold SU2Character.pairSum
    refine (norm_sum_le _ _).trans ?_
    have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖w ^ p.1 * z ^ p.2‖ = 1 := by
      intro p _
      rw [norm_mul, norm_pow, norm_pow, hnw, hnz, one_pow, one_pow, one_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.Nat.card_antidiagonal]
    simp
  rw [hS, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- The combined Dirichlet coefficient of the `γ`-term of the eta series. -/
def dCoef (c : ℝ) (m : ℕ) : ℝ :=
  (if 2 ≤ m then ((m : ℝ) + 1) * chU c (m - 2) else 0) -
    (if 1 ≤ m then ((m : ℝ) - 1) * chU c m else 0)

theorem dCoef_eq_trig {θ : ℝ} (hs : Real.sin θ ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    dCoef (Real.cos θ) m =
      -2 * m * Real.cos (m * θ) + 2 * Real.cot θ * Real.sin (m * θ) := by
  have hU : ∀ k : ℕ, chU (Real.cos θ) k * Real.sin θ = Real.sin (((k : ℝ) + 1) * θ) := by
    intro k
    simp
  apply mul_right_cancel₀ hs
  unfold dCoef
  rw [Real.cot_eq_cos_div_sin]
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [ite_eq_right ((by omega : ¬ (2 ≤ 1))),
      ite_eq_left (le_rfl)]
    simp only [Nat.cast_one, sub_self, zero_mul, one_mul]
    field_simp
    ring
  · rw [ite_eq_left (h2),
      ite_eq_left (hm), sub_mul, mul_assoc, mul_assoc, hU, hU]
    have e : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
      rw [Nat.cast_sub h2]
      push_cast
      ring
    rw [e]
    have s1 : Real.sin (((m : ℝ) - 1) * θ) =
        Real.sin (m * θ) * Real.cos θ - Real.cos (m * θ) * Real.sin θ := by
      rw [sub_mul, one_mul, Real.sin_sub]
    have s2 : Real.sin (((m : ℝ) + 1) * θ) =
        Real.sin (m * θ) * Real.cos θ + Real.cos (m * θ) * Real.sin θ := by
      rw [add_mul, one_mul, Real.sin_add]
    rw [s1, s2]
    field_simp
    ring

theorem dCoef_one (m : ℕ) : dCoef 1 m = 0 := by
  unfold dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]
    push_cast
    rw [Nat.cast_sub h2]
    push_cast
    ring
  · omega
  · rw [Polynomial.Chebyshev.U_eval_one]
    have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

theorem dCoef_neg_one (m : ℕ) : dCoef (-1) m = 0 := by
  unfold dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_neg_one, Polynomial.Chebyshev.U_eval_neg_one]
    have e : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by
      rw [Nat.cast_sub h2]
      push_cast
      ring
    have h2' : (2 : ℤ).negOnePow = 1 := by simpa using Int.negOnePow_two_mul 1
    rw [e, Int.negOnePow_sub, h2', mul_one]
    push_cast
    ring
  · omega
  · have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

end SpaceFormEta

end IndexTheory

end

/-! ## Assembly: `η_even(S³/Γ)` equals the cotangent defect -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SpaceFormEta

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic Quaternion
open SpectralEta CotZeta

/-! ### Elementary bounds -/

theorem summable_shift_rpow {a t : ℝ} (ha : 0 < a) (ht : 1 < t) :
    Summable fun n : ℕ => ((n : ℝ) + a) ^ (-t) := by
  have h := (Real.summable_one_div_nat_add_rpow a t).mpr ht
  refine h.congr fun n => ?_
  rw [abs_of_pos (by positivity), Real.rpow_neg (by positivity), one_div]

theorem abs_re_le_one {u : ℍ} (hu : normSq u = 1) : |u.re| ≤ 1 := by
  rw [normSq_def'] at hu
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]

theorem cot_sq_half (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    Real.cot (θ / 2) ^ 2 = (1 + Real.cos θ) / (1 - Real.cos θ) := by
  have hθ : θ = 2 * (θ / 2) := by ring
  rw [hθ, Real.cos_two_mul, Real.cot_eq_cos_div_sin]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have hd : 1 - (2 * Real.cos (θ / 2) ^ 2 - 1) = 2 * Real.sin (θ / 2) ^ 2 := by
    linear_combination (-2) * hsc
  rw [show 2 * (θ / 2) / 2 = θ / 2 by ring, hd]
  field_simp
  ring

/-! ### The `γ`-terms of the eta series -/

section Terms

variable {Γ : Type*} [Group Γ] [Fintype Γ] (ι : Γ →* unitary ℍ)

/-- The terms with eigenvalue `n + 2`. -/
def tA (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((((n : ℝ) + 3) * chU (ι γ : ℍ).re n : ℝ) : ℂ) * wt s ((n : ℝ) + 2)

/-- The terms with eigenvalue `-(n + 1)`. -/
def tB (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((((n : ℝ)) * chU (ι γ : ℍ).re (n + 1) : ℝ) : ℂ) * wt s (-((n : ℝ) + 1))

/-- The terms with eigenvalue `√((n+1)(n+3))`. -/
def tP (γ : Γ) (s : ℂ) (n : ℕ) : ℂ :=
  ((((n : ℝ) + 2) * chU (ι γ : ℍ).re (n + 1) : ℝ) : ℂ) * wt s (sqrtEig n)

omit [Fintype Γ] in
theorem norm_tA_le (γ : Γ) (s : ℂ) (n : ℕ) :
    ‖tA ι γ s n‖ ≤ ((n : ℝ) + 2) ^ (-(s.re - 2)) := by
  have hc := abs_re_le_one (normSq_iota ι γ)
  have hU := abs_chU_le hc n
  have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [tA, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wt_of_pos hp, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
  have e : ((n : ℝ) + 2) ^ (-(s.re - 2)) = ((n : ℝ) + 2) ^ (2 : ℝ) * ((n : ℝ) + 2) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [e, Real.rpow_two]
  have h1 : ((n : ℝ) + 3) * |chU (ι γ : ℍ).re n| ≤ ((n : ℝ) + 2) ^ 2 := by
    have : 0 ≤ |chU (ι γ : ℍ).re n| := abs_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

omit [Fintype Γ] in
theorem norm_tB_le (γ : Γ) (s : ℂ) (n : ℕ) :
    ‖tB ι γ s n‖ ≤ ((n : ℝ) + 1) ^ (-(s.re - 2)) := by
  have hc := abs_re_le_one (normSq_iota ι γ)
  have hU := abs_chU_le hc (n + 1)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [tB, norm_mul, Complex.norm_real, Real.norm_eq_abs, wt_neg, norm_neg, norm_wt_of_pos hp,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have e : ((n : ℝ) + 1) ^ (-(s.re - 2)) = ((n : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [e, Real.rpow_two]
  have h1 : (n : ℝ) * |chU (ι γ : ℍ).re (n + 1)| ≤ ((n : ℝ) + 1) ^ 2 := by
    have : 0 ≤ |chU (ι γ : ℍ).re (n + 1)| := abs_nonneg _
    push_cast at hU
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)

omit [Fintype Γ] in
theorem norm_tP_le (γ : Γ) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖tP ι γ s n‖ ≤ 4 * ((n : ℝ) + 1) ^ (-(s.re - 2)) := by
  have hc := abs_re_le_one (normSq_iota ι γ)
  have hU := abs_chU_le hc (n + 1)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨b1, b2⟩ := sqrtEig_bounds n
  have hq : 0 < sqrtEig n := by linarith
  rw [tP, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wt_of_pos hq, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have e : ((n : ℝ) + 1) ^ (-(s.re - 2)) = ((n : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (-s.re) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [e, Real.rpow_two]
  have h1 : ((n : ℝ) + 2) * |chU (ι γ : ℍ).re (n + 1)| ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
    have : 0 ≤ |chU (ι γ : ℍ).re (n + 1)| := abs_nonneg _
    push_cast at hU
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : sqrtEig n ^ (-s.re) ≤ ((n : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hp b1.le (by linarith)
  calc ((n : ℝ) + 2) * |chU (ι γ : ℍ).re (n + 1)| * sqrtEig n ^ (-s.re)
      ≤ (4 * ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ (-s.re) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hq.le _) (by positivity)
    _ = 4 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (-s.re)) := by ring

omit [Fintype Γ] in
theorem summable_tA (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (tA ι γ s) :=
  Summable.of_norm_bounded (summable_shift_rpow two_pos (by linarith)) (norm_tA_le ι γ s)

omit [Fintype Γ] in
theorem summable_tB (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (tB ι γ s) :=
  Summable.of_norm_bounded (summable_shift_rpow one_pos (by linarith)) (norm_tB_le ι γ s)

omit [Fintype Γ] in
theorem summable_tP (γ : Γ) {s : ℂ} (hs : 3 < s.re) : Summable (tP ι γ s) :=
  Summable.of_norm_bounded ((summable_shift_rpow one_pos (by linarith)).mul_left 4)
    (norm_tP_le ι γ (by linarith))

/-- The `γ`-term of the twisted eta function: `etaTwist` at the half rotation angle, or `0`
for `γ = ±1`. -/
def etaTerm (γ : Γ) (s : ℂ) : ℂ :=
  if (ι γ : ℍ).re ∈ Ioo (-1 : ℝ) 1 then
    etaTwist (Real.arccos (ι γ : ℍ).re / (2 * Real.pi)) s else 0

omit [Fintype Γ] in
theorem differentiable_etaTerm (γ : Γ) : Differentiable ℂ (etaTerm ι γ) := by
  unfold etaTerm
  split_ifs with h
  · apply differentiable_etaTwist
    have h1 := Real.arccos_pos.mpr h.2
    have h2 := Real.arccos_lt_pi.mpr h.1
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith [Real.pi_pos]
  · exact differentiable_const 0

omit [Fintype Γ] in
/-- **The `γ`-term identity:** `Σ_n (n+3) U_n(c) (n+2)^{-s} - Σ_n n U_{n+1}(c) (n+1)^{-s}` is the
twisted eta function for `Re s > 3`. -/
theorem tsum_tA_add_tsum_tB (γ : Γ) {s : ℂ} (hs : 3 < s.re) :
    ∑' n, tA ι γ s n + ∑' n, tB ι γ s n = etaTerm ι γ s := by
  set c := (ι γ : ℍ).re with hc
  -- the combined Dirichlet series
  have hA := (summable_tA ι γ hs).hasSum
  have hB := (summable_tB ι γ hs).hasSum
  let fA : ℕ → ℂ := fun m => if 2 ≤ m then tA ι γ s (m - 2) else 0
  let fB : ℕ → ℂ := fun m => if 1 ≤ m then tB ι γ s (m - 1) else 0
  have hfA : HasSum fA (∑' n, tA ι γ s n) := by
    rw [← hasSum_nat_add_iff' 2]
    have e : ∑ i ∈ Finset.range 2, fA i = 0 := by simp [fA, Finset.sum_range_succ]
    rw [e, sub_zero]
    convert hA using 1
    funext n
    simp [fA]
  have hfB : HasSum fB (∑' n, tB ι γ s n) := by
    rw [← hasSum_nat_add_iff' 1]
    have e : ∑ i ∈ Finset.range 1, fB i = 0 := by simp [fB]
    rw [e, sub_zero]
    convert hB using 1
    funext n
    simp [fB]
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hcoef : ∀ m : ℕ, fA m + fB m = ((dCoef c m : ℝ) : ℂ) / (m : ℂ) ^ s := by
    intro m
    rcases Nat.lt_or_ge m 1 with h0 | h1
    · have : m = 0 := by omega
      subst this
      simp [fA, fB, dCoef, Complex.zero_cpow hs0]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      subst this
      simp [fA, fB, tB, dCoef]
    · have hm2 : ((m - 2 : ℕ) : ℝ) + 2 = m := by
        rw [Nat.cast_sub h2]
        ring
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        ring
      have hmpos : (0 : ℝ) < m := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast h2
        linarith
      simp only [fA, fB, ite_eq_left h2, ite_eq_left h1, tA, tB, dCoef]
      rw [hm2, hm1, wt_neg, wt_of_pos hmpos, show m - 1 + 1 = m by omega]
      have e3 : ((m - 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 1 := by linarith
      have e4 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by linarith
      rw [e3, e4]
      push_cast
      ring
  have hD : HasSum (fun m : ℕ => ((dCoef c m : ℝ) : ℂ) / (m : ℂ) ^ s)
      (∑' n, tA ι γ s n + ∑' n, tB ι γ s n) := by
    convert hfA.add hfB using 1
    funext m
    exact (hcoef m).symm
  unfold etaTerm
  split_ifs with hmem
  · set θ := Real.arccos c with hθ
    have hth1 : 0 < θ := Real.arccos_pos.mpr hmem.2
    have hth2 : θ < Real.pi := Real.arccos_lt_pi.mpr hmem.1
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hth1 hth2).ne'
    have hcos : Real.cos θ = c := Real.cos_arccos hmem.1.le hmem.2.le
    have hE := hasSum_etaTwist (θ / (2 * Real.pi)) (s := s) (by linarith)
    refine hD.unique (hE.congr_fun fun m => ?_)
    have h2a : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Complex.zero_cpow hs0]
    · rw [← hcos, dCoef_eq_trig hsin m hm, h2a]
      simp only [mul_comm θ (m : ℝ)]
      push_cast
      ring
  · have hc1 : |c| ≤ 1 := abs_re_le_one (normSq_iota ι γ)
    have hcases : c = 1 ∨ c = -1 := by
      rcases abs_le.mp hc1 with ⟨h1, h2⟩
      by_contra hne
      push Not at hne
      exact hmem ⟨lt_of_le_of_ne h1 (Ne.symm hne.2), lt_of_le_of_ne h2 hne.1⟩
    have hz : ∀ m, dCoef c m = 0 := by
      rcases hcases with h | h
      · intro m
        rw [h]
        exact dCoef_one m
      · intro m
        rw [h]
        exact dCoef_neg_one m
    refine hD.unique ?_
    simp [hz]

omit [Fintype Γ] in
theorem etaTerm_zero (γ : Γ) :
    etaTerm ι γ 0 = ((if (ι γ : ℍ).re ∈ Ioo (-1 : ℝ) 1 then
      (1 + (ι γ : ℍ).re) / (1 - (ι γ : ℍ).re) else 0 : ℝ) : ℂ) := by
  unfold etaTerm
  split_ifs with hmem
  · set θ := Real.arccos (ι γ : ℍ).re with hθ
    have hth1 : 0 < θ := Real.arccos_pos.mpr hmem.2
    have hth2 : θ < Real.pi := Real.arccos_lt_pi.mpr hmem.1
    have ha : θ / (2 * Real.pi) ∈ Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · positivity
      · rw [div_lt_iff₀ (by positivity)]
        linarith
    rw [etaTwist_zero ha]
    have e : Real.pi * (θ / (2 * Real.pi)) = θ / 2 := by
      field_simp
    rw [e, cot_sq_half θ, Real.cos_arccos hmem.1.le hmem.2.le]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · simp

end Terms

end SpaceFormEta

end IndexTheory

end

/-! ## The eta invariant of `S³/Γ` -/

noncomputable section

open Set Metric Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion

namespace IndexTheory

namespace SpaceFormEta

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

open MvPolynomial HarmonicFrame SphericalCotangentDefect FrameAlgebra SphereHarmonic Quaternion
open SpectralEta CotZeta

/-- Every frame eigenvalue is `0`, `n + 2`, `-(n + 1)` or `±√((n+1)(n+3))`. -/
theorem inSpec_cases {j : ℕ} {μ : ℝ} (h : InSpec j μ) :
    μ = 0 ∨ (∃ n : ℕ, μ = (n : ℝ) + 2) ∨ (∃ n : ℕ, μ = -((n : ℝ) + 1)) ∨
      (∃ n : ℕ, μ = sqrtEig n) ∨ (∃ n : ℕ, μ = -sqrtEig n) := by
  unfold InSpec at h
  split_ifs at h with hj
  · rcases h with h | h
    · exact Or.inr (Or.inl ⟨0, by rw [h]; norm_num⟩)
    · exact Or.inl h
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨k + 1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, by rw [h]; push_cast; ring⟩))
    · have hs : μ ^ 2 = sqrtEig k ^ 2 := by
        rw [h, sqrtEig_sq]
        push_cast
        ring
      have h0 : 0 ≤ sqrtEig k := Real.sqrt_nonneg _
      rcases le_or_gt 0 μ with hμ | hμ
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, (pow_left_inj₀ hμ h0 two_ne_zero).mp hs⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ?_⟩)))
        have : -μ = sqrtEig k :=
          (pow_left_inj₀ (by linarith) h0 two_ne_zero).mp (by rw [neg_sq]; exact hs)
        linarith

section Final

variable {Γ : Type*} [Group Γ] [Fintype Γ] (ι : Γ →* unitary ℍ) (hι : Function.Injective ι)

/-- The round space form `S³/Γ` for the action `x ↦ x (ι γ)⁻¹`. -/
abbrev quotQ := orthogonalSphereQuotientManifold (quaternionRightAction.comp ι)
  (det_quaternionRightAction_comp ι) (quaternionRightAction_comp_free ι hι)

/-- The descended round metric on `S³/Γ`. -/
abbrev metricQ := orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp ι)
  (det_quaternionRightAction_comp ι) (quaternionRightAction_comp_free ι hι)

/-- The quotient orientation of `S³/Γ`. -/
abbrev orientQ := (quotQ ι hι).orientation

/-- The weighted multiplicity function `μ ↦ mult(μ) · sign μ / |μ|^s` of the spectrum of `B` on
`S³/Γ`. -/
def multWt (s : ℂ) (μ : ℝ) : ℂ :=
  (Nat.card {i | evenSigEigenvalue (metricQ ι hι) (orientQ ι hι) i = μ} : ℂ) * wt s μ

include hι in
theorem multWt_eq (s : ℂ) (μ : ℝ) :
    multWt ι hι s μ = ((Fintype.card Γ : ℝ)⁻¹ * ∑ γ, LinearMap.trace ℝ (sphereEvenEigenspace μ)
      (sphereEigenPull (quaternionRightAction.comp ι) (det_quaternionRightAction_comp ι)
        (quaternionRightAction_comp_free ι hι) γ μ) : ℝ) * wt s μ := by
  unfold multWt
  rw [← card_evenSigEigenvalue_orthogonalSphereQuotient_eq_average]
  push_cast
  rfl

include hι in
theorem multWt_A (s : ℂ) (n : ℕ) :
    multWt ι hι s ((n : ℝ) + 2) = ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, tA ι γ s n := by
  rw [multWt_eq]
  simp only [trace_eig_A ι hι, tA]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

include hι in
theorem multWt_B (s : ℂ) (n : ℕ) :
    multWt ι hι s (-((n : ℝ) + 1)) = ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, tB ι γ s n := by
  rw [multWt_eq]
  simp only [trace_eig_B ι hι, tB]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

include hι in
theorem multWt_P (s : ℂ) (n : ℕ) :
    multWt ι hι s (sqrtEig n) = ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, tP ι γ s n := by
  rw [multWt_eq]
  simp only [trace_eig_P ι hι, tP]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

include hι in
theorem multWt_N (s : ℂ) (n : ℕ) :
    multWt ι hι s (-sqrtEig n) = -(((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, tP ι γ s n) := by
  rw [multWt_eq]
  simp only [trace_eig_N ι hι, tP, wt_neg]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

include hι in
theorem multWt_eq_zero (s : ℂ) {μ : ℝ}
    (h : ¬ (μ = 0 ∨ (∃ n : ℕ, μ = (n : ℝ) + 2) ∨ (∃ n : ℕ, μ = -((n : ℝ) + 1)) ∨
      (∃ n : ℕ, μ = sqrtEig n) ∨ (∃ n : ℕ, μ = -sqrtEig n))) : multWt ι hι s μ = 0 := by
  rw [multWt_eq]
  have hker : ∀ j, LinearMap.ker (frameBSub j μ) = ⊥ := fun j =>
    ker_frameBSub_eq_bot fun hs => h (inSpec_cases hs)
  simp only [trace_sphereEigenPull_eq_zero ι hι _ μ hker, Finset.sum_const_zero, mul_zero,
    Complex.ofReal_zero, zero_mul]

theorem range_A_disjoint_B :
    Disjoint (range fun n : ℕ => (n : ℝ) + 2) (range fun n : ℕ => -((n : ℝ) + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
  have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

theorem range_AB_disjoint_P :
    Disjoint ((range fun n : ℕ => (n : ℝ) + 2) ∪ range fun n : ℕ => -((n : ℝ) + 1))
      (range sqrtEig) := by
  rw [Set.disjoint_left]
  rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩) ⟨m, hm⟩
  · exact sqrtEig_ne_nat m (n + 2) (by rw [hm]; push_cast; ring)
  · have := (sqrtEig_bounds m).1
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith

theorem range_ABP_disjoint_N :
    Disjoint (((range fun n : ℕ => (n : ℝ) + 2) ∪ range fun n : ℕ => -((n : ℝ) + 1)) ∪
      range sqrtEig) (range fun n : ℕ => -sqrtEig n) := by
  rw [Set.disjoint_left]
  rintro _ ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩) ⟨m, hm⟩
  · have := (sqrtEig_bounds m).1
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  · exact sqrtEig_ne_nat m (n + 1) (by push_cast; linarith)
  · have := (sqrtEig_bounds m).1
    have := (sqrtEig_bounds n).1
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith

theorem hasSum_range_of_injective {g : ℕ → ℝ} (hg : Function.Injective g) {F : ℝ → ℂ} {a : ℂ}
    (h : HasSum (fun n => F (g n)) a) : HasSum (F ∘ (↑) : range g → ℂ) a :=
  (Equiv.ofInjective g hg).hasSum_iff.mp h

include hι in
/-- **The eta series of `S³/Γ`.** For `Re s` large, the eta Dirichlet series of the canonical
spectrum of `B` on `S³/Γ` is `(1/|Γ|) Σ_γ etaTerm γ s`. -/
theorem spectralEta_sphereQuotient {s : ℂ} (hs : 3 < s.re)
    (hsum : Summable fun i => wt s (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι) i)) :
    spectralEta (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) s =
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaTerm ι γ s := by
  have hF := hasSum_spectralEta_fiber (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) s hsum
  have hFm : HasSum (multWt ι hι s)
      (spectralEta (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) s) := hF
  -- the four families
  have hTA : HasSum (fun n : ℕ => multWt ι hι s ((n : ℝ) + 2))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, tA ι γ s n) := by
    simp only [multWt_A ι hι]
    exact (hasSum_sum fun γ _ => (summable_tA ι γ hs).hasSum).mul_left _
  have hTB : HasSum (fun n : ℕ => multWt ι hι s (-((n : ℝ) + 1)))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, tB ι γ s n) := by
    simp only [multWt_B ι hι]
    exact (hasSum_sum fun γ _ => (summable_tB ι γ hs).hasSum).mul_left _
  have hTP : HasSum (fun n : ℕ => multWt ι hι s (sqrtEig n))
      (((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, tP ι γ s n) := by
    simp only [multWt_P ι hι]
    exact (hasSum_sum fun γ _ => (summable_tP ι γ hs).hasSum).mul_left _
  have hTN : HasSum (fun n : ℕ => multWt ι hι s (-sqrtEig n))
      (-(((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, ∑' n, tP ι γ s n)) := by
    simp only [multWt_N ι hι]
    exact hTP.neg.congr_fun fun n => by rw [multWt_P ι hι]
  have iA : Function.Injective fun n : ℕ => (n : ℝ) + 2 := fun a b h => by
    simpa using h
  have iB : Function.Injective fun n : ℕ => -((n : ℝ) + 1) := fun a b h => by
    simpa using h
  have iP : Function.Injective sqrtEig := fun a b h => by
    have h2 : sqrtEig a ^ 2 = sqrtEig b ^ 2 := by rw [h]
    rw [sqrtEig_sq, sqrtEig_sq] at h2
    have h3 : ((a + 2 : ℕ) : ℝ) ^ 2 = ((b + 2 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
    have h4 : (a + 2) ^ 2 = (b + 2) ^ 2 := by exact_mod_cast h3
    have := (Nat.pow_left_injective two_ne_zero) h4
    omega
  have iN : Function.Injective fun n : ℕ => -sqrtEig n := fun a b h => iP (by simpa using h)
  have hU := (((hasSum_range_of_injective iA hTA).add_disjoint range_A_disjoint_B
      (hasSum_range_of_injective iB hTB)).add_disjoint range_AB_disjoint_P
      (hasSum_range_of_injective iP hTP)).add_disjoint range_ABP_disjoint_N
      (hasSum_range_of_injective iN hTN)
  have hsupp : Function.support (multWt ι hι s) ⊆
      (((range fun n : ℕ => (n : ℝ) + 2) ∪ range fun n : ℕ => -((n : ℝ) + 1)) ∪
        range sqrtEig) ∪ range fun n : ℕ => -sqrtEig n := by
    intro μ hμ
    by_contra hnot
    apply hμ
    rcases eq_or_ne μ 0 with h0 | h0
    · rw [h0, multWt, wt_zero, mul_zero]
    · refine multWt_eq_zero ι hι s fun hc => hnot ?_
      rcases hc with h | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact absurd h h0
      · exact Or.inl (Or.inl (Or.inl ⟨n, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
      · exact Or.inl (Or.inr ⟨n, rfl⟩)
      · exact Or.inr ⟨n, rfl⟩
  have hall := (hasSum_subtype_iff_of_support_subset hsupp).mp hU
  rw [hFm.unique hall, add_neg_cancel_right, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact tsum_tA_add_tsum_tB ι γ hs


include hι in
/-- The cotangent defect as a sum of the values `etaTerm γ 0`. -/
theorem sum_etaTerm_zero [DecidableEq Γ] :
    ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaTerm ι γ 0 =
      (cotangentDefect (quaternionRightAction.comp ι) : ℂ) := by
  rw [cotangentDefect_quaternionRightAction ι hι]
  simp only [etaTerm_zero]
  push_cast
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Γ))]
  have h1 : (ι 1 : ℍ).re ∉ Ioo (-1 : ℝ) 1 := by
    rw [map_one]
    simp
  rw [ite_eq_right h1, Complex.ofReal_zero, zero_add]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : (ι γ : ℍ) ≠ 1 := fun h => Finset.ne_of_mem_erase hγ (hι (by
    apply Subtype.ext
    rw [h, map_one]
    rfl))
  have hre1 : (ι γ : ℍ).re ≠ 1 := re_ne_one_of_normSq_eq_one (normSq_iota ι γ) hne
  have hc := abs_re_le_one (normSq_iota ι γ)
  split_ifs with hmem
  · push_cast
    rfl
  · have hm1 : (ι γ : ℍ).re = -1 := by
      rcases abs_le.mp hc with ⟨h1, h2⟩
      by_contra hne'
      exact hmem ⟨lt_of_le_of_ne h1 (Ne.symm hne'), lt_of_le_of_ne h2 hre1⟩
    rw [hm1]
    push_cast
    ring

include hι in
/-- **`η_even(S³/Γ)` is the cotangent defect** (given the small-time bound of the signed heat
trace of `B` on `S³/Γ`, proved unconditionally in
`IndexTheory.Geometry.EtaEvenSmallTimeUnconditional3` as
`signedHeatTrace_evenSigEigenvalue_isBigO`). For a finite group `Γ` of unit quaternions acting
by `x ↦ x γ⁻¹` on the round three-sphere, the even eta invariant of `S³/Γ` (descended round metric,
quotient orientation) is `(1/|Γ|) Σ_{γ ≠ 1} cot² (θ_γ / 2) = cotangentDefect`. -/
theorem etaEven_eq_cotDefect_of_bigO [DecidableEq Γ]
    (hb : signedHeatTrace (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ ((1 : ℝ) / 2))) :
    etaEven (metricQ ι hι) (orientQ ι hι) =
      (cotangentDefect (quaternionRightAction.comp ι) : ℂ) := by
  obtain ⟨-, -, hfin, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ :=
    evenSigEigenvalue_spec (metricQ ι hι) (orientQ ι hι)
  have : Countable (evenSigIdx (metricQ ι hι) (orientQ ι hι)) :=
    countable_of_finite_sublevels' _ hfin
  have hb' : signedHeatTrace (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) =O[𝓝[>] 0]
      (· ^ (-(-1 / 2 : ℝ))) := by
    have e : (fun t : ℝ => t ^ (-(-1 / 2 : ℝ))) = fun t : ℝ => t ^ ((1 : ℝ) / 2) := by
      funext t
      norm_num
    rw [e]
    exact hb
  have hG : DifferentiableOn ℂ (fun s => ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaTerm ι γ s)
      {s | 2 * (-1 / 2 : ℝ) - 1 < s.re} :=
    ((differentiable_const _).mul (Differentiable.fun_sum fun γ _ =>
      differentiable_etaTerm ι γ)).differentiableOn
  have hGeq : ∀ s : ℂ, max σ 3 < s.re →
      ((Fintype.card Γ : ℝ)⁻¹ : ℂ) * ∑ γ, etaTerm ι γ s =
        spectralEta (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) s := by
    intro s hs
    have h1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h3 : 3 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    exact (spectralEta_sphereQuotient ι hι h3 (summable_wt _ hc hgap hσ h1.le)).symm
  have hE := eq_spectralEtaZero_of_differentiableOn
    (evenSigEigenvalue (metricQ ι hι) (orientQ ι hι)) hc hgap hσ hb'
    (by norm_num) hG hGeq
  rw [etaEven, ← hE]
  exact sum_etaTerm_zero ι hι

end Final

end SpaceFormEta

end IndexTheory

end

/-! ## The CFSZ values as eta invariants -/

noncomputable section

open Filter
open scoped Topology Quaternion

namespace IndexTheory

namespace SpaceFormEta

open SphericalCotangentDefect SpectralEta

/-- **Binary dihedral space forms.** For the binary dihedral group of order `8n` acting by
`x ↦ x γ⁻¹`, `η_even(S³/D*_{8n}) = (8n² + 1)/(12n)` (given the small-time bound of the signed heat
trace, `signedHeatTrace_evenSigEigenvalue_isBigO`). -/
theorem etaEven_dihedral_of_bigO (n : ℕ) [NeZero n]
    (hb : signedHeatTrace (evenSigEigenvalue
        (metricQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n)))
        (orientQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n)))) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ ((1 : ℝ) / 2))) :
    etaEven (metricQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n)))
        (orientQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n))) =
      (((8 * (n : ℝ) ^ 2 + 1) / (12 * n) : ℝ) : ℂ) := by
  rw [etaEven_eq_cotDefect_of_bigO _ _ hb, cotangentDefect_binaryDihedral_order_eight_mul]

/-- **The Poincaré homology sphere.** For the binary icosahedral group acting by `x ↦ x γ⁻¹`,
`η_even(S³/2I) = 361/180` (given the small-time bound of the signed heat trace). -/
theorem etaEven_icosahedral_of_bigO [Fintype binaryIcosahedralGroup]
    [DecidableEq binaryIcosahedralGroup]
    (hb : signedHeatTrace (evenSigEigenvalue
        (metricQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _))
        (orientQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _))) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ ((1 : ℝ) / 2))) :
    etaEven (metricQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _))
        (orientQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _)) =
      ((361 / 180 : ℝ) : ℂ) := by
  rw [etaEven_eq_cotDefect_of_bigO _ _ hb, cotangentDefect_binaryIcosahedral]

end SpaceFormEta

end IndexTheory

end

noncomputable section

namespace IndexTheory

namespace SpaceFormEta

open SphericalCotangentDefect
open scoped Quaternion

/-- **Q01: `η_even(S³/Γ)` is the cotangent defect**, unconditionally. -/
theorem etaEven_eq_cotangentDefect {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (ι : Γ →* unitary ℍ) (hι : Function.Injective ι) :
    etaEven (metricQ ι hι) (orientQ ι hι) = (cotangentDefect (quaternionRightAction.comp ι) : ℂ) :=
  etaEven_eq_cotDefect_of_bigO ι hι (signedHeatTrace_evenSigEigenvalue_isBigO _ _)

theorem etaEven_dihedral (n : ℕ) [NeZero n] :
    etaEven (metricQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n)))
        (orientQ (binaryDihedralRep (2 * n)) (binaryDihedralRep_injective (2 * n))) =
      (((8 * (n : ℝ) ^ 2 + 1) / (12 * n) : ℝ) : ℂ) :=
  etaEven_dihedral_of_bigO n (signedHeatTrace_evenSigEigenvalue_isBigO _ _)

theorem etaEven_icosahedral [Fintype binaryIcosahedralGroup]
    [DecidableEq binaryIcosahedralGroup] :
    etaEven (metricQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _))
        (orientQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _)) =
      ((361 / 180 : ℝ) : ℂ) :=
  etaEven_icosahedral_of_bigO (signedHeatTrace_evenSigEigenvalue_isBigO _ _)

/-- The space form of the binary dihedral group is `binaryDihedralSphereQuotient`. -/
theorem quotQ_binaryDihedral (m : ℕ) [NeZero m] :
    quotQ (binaryDihedralRep m) (binaryDihedralRep_injective m) =
      binaryDihedralSphereQuotient m := rfl

theorem orientQ_binaryDihedral (m : ℕ) [NeZero m] :
    orientQ (binaryDihedralRep m) (binaryDihedralRep_injective m) =
      (binaryDihedralSphereQuotient m).orientation := rfl

/-- The space form of the binary icosahedral group is `binaryIcosahedralSphereQuotient`. -/
theorem quotQ_binaryIcosahedral :
    quotQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _) =
      binaryIcosahedralSphereQuotient := rfl

theorem orientQ_binaryIcosahedral :
    orientQ binaryIcosahedralGroup.subtype (Subgroup.subtype_injective _) =
      binaryIcosahedralSphereQuotient.orientation := rfl

end SpaceFormEta

end IndexTheory

end
