import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Germ

/-! Uniform first and second body-coordinate bounds for smooth angular markings. -/
noncomputable section
open Set Filter Function Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

theorem exists_model_observation_jet_bounds (Q : RoundSphereQuotient V 3)
    {u : positiveRadius × Q.Q → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u) :
    let v := u ∘ roundShellCover Q
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ x ∈ coordinateCollar 4 1 (15 / 8),
      ‖v x‖ ≤ A ∧ ‖fderiv ℝ v x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C := by
  intro v
  let U := openCartesianAnnulus (1/2) 2
  let S := coordinateCollar 4 1 (15/8)
  have hS : S ⊆ (U : Set V) := fun _ h => ⟨(by norm_num : (1/2:ℝ) < 1).trans_le h.1,
    h.2.trans_lt (by norm_num)⟩
  have hv : ContDiffOn ℝ ∞ v U := (hu.comp_contMDiffOn ((roundShellCover_smooth Q).mono
    (fun _ h => norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans h.1)))).contDiffOn
  have hv' : ContDiffOn ℝ ∞ (fderiv ℝ v) U := hv.fderiv_of_isOpen U.isOpen (by simp)
  have hv'' : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ v)) U := hv'.fderiv_of_isOpen U.isOpen (by simp)
  have hc := isCompact_coordinateCollar (n := 4) 1 (15/8)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (hv.continuousOn.mono hS)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hv'.continuousOn.mono hS)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hv''.continuousOn.mono hS)
  exact ⟨max A 0,max B 0,max C 0,le_max_right ..,le_max_right ..,le_max_right ..,
    fun z hz => ⟨(hA z hz).trans (le_max_left ..),(hB z hz).trans (le_max_left ..),
      (hC z hz).trans (le_max_left ..)⟩⟩

/-- The observation is controlled on all body charts, including those intersecting
only the edge of its support or missing the neck entirely. -/
theorem exists_shell_observation_jet_bounds (Q : RoundSphereQuotient V 3)
    {u : positiveRadius × Q.Q → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u)
    (hs : support u ⊆ roundShell Q 1 (15 / 8)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (p o : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) {ε : ℝ},
      IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e → ε ≤ 1 / 64 →
      ∀ (φ : OpenPartialHomeomorph V M) (r : ℝ), r₀ ≤ r → IsChart g o r φ → ∀ x ∈ ball (0 : V) r,
      let f := shellObservation e u ∘ φ
      ‖f x‖ ≤ A ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  obtain ⟨A,B,C,hA,hB,hC,K⟩ := exists_model_observation_jet_bounds Q hu
  let D := 54 * max (64 * ((1/1000:ℝ)/r₀)) (1/64)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨A,B*2,B*D+C*2^2,hA,by positivity,by positivity,?_⟩
  intro M _ _ _ _ g p o e ε H hε φ r hr hφ x hx f
  rcases shellObservation_chart_germ H hε hu hs hφ hx with he | ⟨F,hFx,hsm,he,hL,hDD⟩
  · have he' : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := he
    have hfst : fderiv ℝ f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he'.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq,fderiv_const_apply]
    have h₂ := hfst.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at h₂
    rw [he'.self_of_nhds,hfst.self_of_nhds,h₂,norm_zero,norm_zero,norm_zero]
    exact ⟨hA,by positivity,by positivity⟩
  · have hDb : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ D := hDD.trans (by dsimp [D]; gcongr)
    have hπ := (roundShellCover_smooth Q).contMDiffAt (puncturedFourSpace.isOpen.mem_nhds
      (show F x ∈ puncturedFourSpace from norm_pos_iff.mp (zero_lt_one.trans_le hFx.1)))
    have hS : ContDiffAt ℝ 2 (u ∘ roundShellCover Q) (F x) :=
      (contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt.comp _ hπ)).of_le (by simp)
    have hK := K (F x) hFx
    have h := scalar_jet_bounds_of_coordinate_germ (hsm.of_le (by simp)) hS he hL hDb hK.2.1 hK.2.2
    have hval : f x = (u ∘ roundShellCover Q) (F x) := he.self_of_nhds
    exact ⟨hval.symm ▸ hK.1,h⟩

end DifferentialGeometry.FourManifold
