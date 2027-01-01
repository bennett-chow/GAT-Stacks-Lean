import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.OriginalJets
import RicciFlow.CheegerNaber2015.HarmonicRadius.Similarity

/-! Compare a normalized neck to an original body at any uniformly comparable scale. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The chart radius is measured in body units while the round neck and its scalar are
defined in neck units. The two-sided bounds on their scale ratio give uniform estimates
and a positive transverse slope for the actual body coordinates. -/
theorem exists_scaled_clipped_chart_jet_bounds {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀) (a₁ : ℝ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (Q : RoundSphereQuotient V 3) (g : SmoothRiemannianMetric (𝓡 4) M) (p o : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (a : ℝ) (ha : 0 < a),
      a₀ ≤ a → a ≤ a₁ → let G := scaleMetric (a^2) (sq_pos_of_pos ha) g
      ∀ {ε : ℝ}, IsMarkedC1RoundShellApproximation Q G p (1 / 2) 2 ε e → ε ≤ 1 / 64 →
      ∀ (u : M → ℝ), IsBoundaryRadius Q G p e u → ∀ φ : OpenPartialHomeomorph V M,
      IsChart g o r φ → ∀ x ∈ ball (0 : V) r,
      ‖u (φ x)‖ ≤ A ∧ ‖fderiv ℝ (u ∘ φ) x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (u ∘ φ)) x‖ ≤ C ∧
      (u (φ x) ∈ Ioo (11 / 8 : ℝ) (13 / 8) → ∃ v : V, ‖v‖ ≤ 1 ∧
        a₀ / 2 ≤ fderiv ℝ (u ∘ φ) x v) := by
  obtain ⟨A,B,C,hA,hB,hC,I⟩ := exists_original_clipped_chart_jet_bounds (a₀*r) (mul_pos ha₀ hr)
  let b := max a₁ 0
  have hb : 0 ≤ b := le_max_right .. 
  refine ⟨A,B*b,C*b^2,hA,by positivity,by positivity,?_⟩
  intro M _ _ _ _ _ _ Q g p o e a ha hlow hupp G ε H hε u R φ hφ x hx
  let s := a*r
  let ψ := precomposeSimilarity φ a⁻¹ (inv_pos.mpr ha) 0
  have hψ : IsChart G o s ψ := by
    have hh := hφ.similarity a⁻¹ (inv_pos.mpr ha) 0 (s := s) (mul_pos ha hr)
      (by dsimp [s]; field_simp; exact le_rfl) (by
        intro z hz
        rw [mem_ball_zero_iff,add_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        rw [mem_ball_zero_iff] at hz
        calc
          _ < a⁻¹*s := mul_lt_mul_of_pos_left hz (inv_pos.mpr ha)
          _ = _ := by dsimp [s]; field_simp)
    simpa only [inv_inv,hφ.center] using hh
  let D (z : V) := a • z
  let L := a • ContinuousLinearMap.id ℝ V
  have hD (z : V) : fderiv ℝ D z = L := ((hasFDerivAt_id z).const_smul a).fderiv
  have hDx : D x ∈ ball (0 : V) s := by
    rw [mem_ball_zero_iff]
    change ‖a • x‖ < a*r
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ha
  let v := u ∘ ψ
  have one (z : V) : v (D z) = u (φ z) := by
    change u (φ (a⁻¹ • (a • z) + 0)) = _
    rw [inv_smul_smul₀ ha.ne',add_zero]
  have hbounds := I M Q G p o e H hε u R ψ s (by dsimp [s]; gcongr) hψ (D x) hDx
  obtain ⟨h₀,h₁,h₂,htr⟩ := hbounds
  have htest := (hψ.contDiffOn_scalar_comp R.smooth.contMDiffOn).contDiffAt
    (isOpen_ball.mem_nhds hDx)
  have hg : u ∘ φ =ᶠ[𝓝 x] v ∘ D := Eventually.of_forall fun z => (one z).symm
  have hsm : ContDiffAt ℝ 2 D x := (contDiff_id.const_smul a).contDiffAt
  have hL : ‖fderiv ℝ D x‖ ≤ b := by
    rw [hD]
    calc
      _ ≤ a*1 := by simp [L,norm_smul,Real.norm_of_nonneg ha.le]
      _ ≤ _ := (mul_one a).le.trans (hupp.trans (le_max_left ..))
  have hLL : ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ 0 := by
    rw [show fderiv ℝ D = fun _ => L from funext hD,fderiv_const_apply,norm_zero]
  obtain ⟨h1,h2⟩ :=
    scalar_jet_bounds_of_coordinate_germ hsm (htest.of_le (by simp)) hg hL hLL h₁ h₂
  refine ⟨(one x) ▸ h₀,h1,by simpa only [mul_zero,zero_add] using h2,fun he => ?_⟩
  obtain ⟨w,hw,hw'⟩ := htr (by change v (D x) ∈ _; rw [one]; exact he)
  refine ⟨w,hw,?_⟩
  rw [hg.fderiv_eq,fderiv_comp x (htest.differentiableAt (by simp))
    (hsm.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,hD]
  change a₀ / 2 ≤ fderiv ℝ v (D x) (a • w)
  change fderiv ℝ v (D x) w = 1/2 at hw'
  rw [map_smul,hw',smul_eq_mul]
  linarith

end DifferentialGeometry.FourManifold
