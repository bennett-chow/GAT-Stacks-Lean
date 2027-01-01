import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Scaled

/-! Transfer first-jet estimates from original harmonic body coordinates into a marked shell. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p o : M} {Q : RoundSphereQuotient V 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- In a source body chart the derivative of the Cartesian model parameter change is onto.
In body units its inverse differential has norm at most twice the reciprocal neck scale. -/
theorem exists_scaled_cartesian_parameter {a r ε : ℝ} (ha : 0 < a) (hr : 0 < r)
    (H : IsMarkedC1RoundShellApproximation Q (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g)
      p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64) {φ : OpenPartialHomeomorph V M} (hφ : IsChart g o r φ)
    {x z : V} (hx : x ∈ ball 0 r) (hz : z ∈ openCartesianAnnulus (1 / 2) 2)
    (hp : φ x = e (roundShellCover Q z)) :
    ∃ F : V → V, F x = z ∧ ContDiffAt ℝ ∞ F x ∧
      (e ∘ roundShellCover Q) ∘ F =ᶠ[𝓝 x] φ ∧
      ∀ v, ∃ w, fderiv ℝ F x w = v ∧ ‖w‖ ≤ 2 / a * ‖v‖ := by
  let G := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  let s := a*r
  let ψ := precomposeSimilarity φ a⁻¹ (inv_pos.mpr ha) 0
  have hψ : IsChart G o s ψ := by
    have h := hφ.similarity a⁻¹ (inv_pos.mpr ha) 0 (s := s) (mul_pos ha hr)
      (by dsimp [s]; field_simp; exact le_rfl) (by
        intro z hz
        rw [mem_ball_zero_iff,add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        rw [mem_ball_zero_iff] at hz
        calc
          _ < a⁻¹*s := mul_lt_mul_of_pos_left hz (inv_pos.mpr ha)
          _ = _ := by dsimp [s]; field_simp)
    simpa only [inv_inv,hφ.center] using h
  let D (y : V) := a • y
  have hDs : ContDiff ℝ ∞ D := by dsimp [D]; fun_prop
  have hD (y : V) : fderiv ℝ D y = a • ContinuousLinearMap.id ℝ V :=
    ((hasFDerivAt_id y).const_smul a).fderiv
  have hDx : D x ∈ ball (0 : V) s := by
    rw [mem_ball_zero_iff]
    change ‖a • x‖ < a*r
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ha
  have he (y : V) : ψ (D y) = φ y := by
    change φ (a⁻¹ • (a • y) + 0) = φ y
    rw [inv_smul_smul₀ ha.ne',add_zero]
  obtain ⟨L,hL,hLs,hg,hB,hsur,_⟩ :=
    exists_cartesian_parameters_on_body_chart H hε hψ hDx hz ((he x).trans hp)
  refine ⟨L ∘ D,hL,hLs.comp x hDs.contDiffAt,?_,fun v => ?_⟩
  · exact (hg.comp_tendsto hDs.continuous.continuousAt).trans
      (Filter.Eventually.of_forall he)
  · obtain ⟨w,hw⟩ := hsur v
    refine ⟨a⁻¹ • w,?_,?_⟩
    · rw [fderiv_comp x (hLs.differentiableAt (by simp)) (hDs.differentiable (by simp) x),hD]
      change fderiv ℝ L (D x) (a • (a⁻¹ • w)) = v
      rwa [smul_inv_smul₀ ha.ne']
    · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      have hb := (hB w).2
      rw [hw] at hb
      calc
        _ ≤ a⁻¹ * (2*‖v‖) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)
        _ = _ := by ring

/-- Values and differentials of a scalar error computed on a shell are controlled by the
actual error in any overlapping harmonic body chart. -/
theorem shell_scalar_derivative_le_of_body_error {a r ε : ℝ} (ha : 0 < a) (hr : 0 < r)
    (H : IsMarkedC1RoundShellApproximation Q (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g)
      p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64) {φ : OpenPartialHomeomorph V M} (hφ : IsChart g o r φ)
    {x z : V} (hx : x ∈ ball 0 r) (hz : z ∈ openCartesianAnnulus (1 / 2) 2)
    (hp : φ x = e (roundShellCover Q z)) (f : M → ℝ)
    (hdf : DifferentiableAt ℝ (f ∘ e ∘ roundShellCover Q) z) :
    ‖fderiv ℝ (f ∘ e ∘ roundShellCover Q) z‖ ≤ (2/a) * ‖fderiv ℝ (f ∘ φ) x‖ := by
  obtain ⟨F,hxF,hFs,hg,hB⟩ := exists_scaled_cartesian_parameter ha hr H hε hφ hx hz hp
  let q := f ∘ e ∘ roundShellCover Q
  have he : q ∘ F =ᶠ[𝓝 x] f ∘ φ := hg.fun_comp f
  have hq : DifferentiableAt ℝ q (F x) := hxF.symm ▸ hdf
  have hD := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hq (hFs.differentiableAt (by simp)),hxF] at hD
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨w,hw,hsmall⟩ := hB v
  have hv := DFunLike.congr_fun hD w
  change fderiv ℝ q z (fderiv ℝ F x w) = fderiv ℝ (f ∘ φ) x w at hv
  rw [hw] at hv
  calc
    _ = ‖fderiv ℝ (f ∘ φ) x w‖ := congrArg norm hv
    _ ≤ ‖fderiv ℝ (f ∘ φ) x‖ * ‖w‖ := (fderiv ℝ (f ∘ φ) x).le_opNorm w
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)).trans_eq (by ring)

end DifferentialGeometry.FourManifold
