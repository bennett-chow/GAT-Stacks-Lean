import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Jets
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.Invariant

/-! Original angular scalar observations in finite ranges of neck-to-body scale ratios. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle PoissonHessian
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- On an original body harmonic chart of radius r, the angular observation has uniform
invariant gradient and Hessian for all neck-to-body ratios in the positive compact interval. -/
theorem exists_scaled_shell_observation_bounds (Q : RoundSphereQuotient V 3)
    {u : positiveRadius × Q.Q → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u)
    (hs : support u ⊆ roundShell Q 1 (15 / 8)) {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀)
    (a₁ m : ℝ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric (𝓡 4) M) (p o : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (a : ℝ) (ha : 0 < a),
      a₀ ≤ a → a ≤ a₁ → let G := scaleMetric (a^2) (sq_pos_of_pos ha) g
      ∀ {ε : ℝ}, IsMarkedC1RoundShellApproximation Q G p (1 / 2) 2 ε e → ε ≤ 1 / 64 →
      ∀ {L : ℝ} {φ : OpenPartialHomeomorph V M}, IsEllipticChart g m L o r φ → ∀ x ∈ ball (0:V) r,
      let f := shellObservation e u
      ‖f (φ x)‖ ≤ A ∧ Real.sqrt (normGradSqFun g f (φ x)) ≤ B ∧
        Real.sqrt (normSq0S g (φ x) 2 (hessTensorAt g f (φ x))) ≤ C := by
  obtain ⟨A,B,C,hA,hB,hC,I⟩ := exists_shell_observation_jet_bounds Q hu hs (mul_pos ha₀ hr)
  let b := max a₁ 0
  let bound := (4:ℝ)^2 * coordinateInverseBound 4 m *
    ((4:ℝ)^2 * ((C*b^2) * modelBasisBound 4^2) + chartHessianDrift 4 m r * (B*b))
  have hb : 0 ≤ b := le_max_right ..
  refine ⟨A,max 0 (B*b/m),max 0 bound,hA,le_max_left ..,le_max_left ..,?_⟩
  intro M _ _ _ _ _ g p o e a ha hl hh G ε H hε L φ hφ x hx f
  let s := a*r
  let ψ := precomposeSimilarity φ a⁻¹ (inv_pos.mpr ha) 0
  have hψ : IsChart G o s ψ := by
    have h := hφ.chart.similarity a⁻¹ (inv_pos.mpr ha) 0 (s := s) (mul_pos ha hr)
      (by dsimp [s]; field_simp; exact le_rfl) (by
        intro z hz
        rw [mem_ball_zero_iff,add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        rw [mem_ball_zero_iff] at hz
        calc
          _ < a⁻¹*s := mul_lt_mul_of_pos_left hz (inv_pos.mpr ha)
          _ = _ := by dsimp [s]; field_simp)
    simpa only [inv_inv,hφ.chart.center] using h
  let D (z : V) := a • z
  let Λ := a • ContinuousLinearMap.id ℝ V
  have hD (z : V) : fderiv ℝ D z = Λ := ((hasFDerivAt_id z).const_smul a).fderiv
  have hDx : D x ∈ ball (0 : V) s := by
    rw [mem_ball_zero_iff]
    change ‖a • x‖ < a*r
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ha
  let v := f ∘ ψ
  have one (z : V) : v (D z) = f (φ z) := by
    change f (φ (a⁻¹ • (a • z) + 0)) = _
    rw [inv_smul_smul₀ ha.ne',add_zero]
  have hbounds := I M G p o e H hε ψ s (by dsimp [s]; gcongr) hψ (D x) hDx
  obtain ⟨h₀,h₁,h₂⟩ := hbounds
  have hsub : roundShell Q 1 (15/8) ⊆ roundShell Q (1/2) 2 :=
    fun _ h => ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans h.1,h.2.trans (by norm_num)⟩
  have hf := (shellObservation_smooth e hu (isCompact_roundShell Q zero_lt_one) hs
    (hsub.trans H.source)).1
  have htest := (hψ.contDiffOn_scalar_comp hf.contMDiffOn).contDiffAt (isOpen_ball.mem_nhds hDx)
  have hg : f ∘ φ =ᶠ[𝓝 x] v ∘ D := Eventually.of_forall fun z => (one z).symm
  have hsm : ContDiffAt ℝ 2 D x := (contDiff_id.const_smul a).contDiffAt
  have hL : ‖fderiv ℝ D x‖ ≤ b := by
    rw [hD]
    calc
      _ ≤ a*1 := by simp [Λ,norm_smul,Real.norm_of_nonneg ha.le]
      _ ≤ _ := (mul_one a).le.trans (hh.trans (le_max_left ..))
  have hLL : ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ 0 := by
    rw [show fderiv ℝ D = fun _ => Λ from funext hD,fderiv_const_apply,norm_zero]
  obtain ⟨h1,h2⟩ :=
    scalar_jet_bounds_of_coordinate_germ hsm (htest.of_le (by simp)) hg hL hLL h₁ h₂
  rw [mul_zero,zero_add] at h2
  have h := intrinsic_body_mark_jet_bounds hφ hf hx h1 h2
  exact ⟨(one x) ▸ h₀,h.1.trans (le_max_right ..),h.2.trans (le_max_right ..)⟩

end DifferentialGeometry.FourManifold
