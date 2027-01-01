import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.OriginalEnd
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.Invariant

/-! Derivative controls and labelled quotient slices of the compact body cut. -/
noncomputable section
open Set Filter Function Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {J : Type*} [Fintype J]

omit [Fintype J] in
theorem separated_body_ends_of_regions (h : J → MarkedBodyEnd g)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) :
    SeparatedBodyEnds (fun i => (h i).face) := fun i j hij =>
  (hs hij).mono (h i).support_face (h j).support_face

/-- The actual zero set of a simultaneous cut has pointwise unique prescribed angular
quotient slices. The formula also applies to the empty family. -/
theorem joint_body_cut_zero_iff_unique_original_slice (h : J → MarkedBodyEnd g)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) (x : M) :
    jointBodyCut (fun j => (h j).face) x = 0 ↔ ∃! j, x ∈ range (fun z : (h j).Q.Q =>
      (h j).embedding (⟨(h j).level,show 0 < (h j).level by linarith [(h j).level_mem.1]⟩,z)) := by
  rw [(separated_body_ends_of_regions h hs).zero_iff_existsUnique]
  apply existsUnique_congr
  intro j
  exact Set.ext_iff.mp (h j).zero_face x

/-- The constants in the combined body-chart estimates do not grow with the number
of excised children. Their radial support regions are disjoint in the original manifold. -/
theorem exists_joint_original_chart_jet_bounds {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀) (a₁ : ℝ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (K : Type) [Fintype K] (h : K → MarkedBodyEnd g), (∀ j, a₀ ≤ (h j).scale) →
      (∀ j, (h j).scale ≤ a₁) → (Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) →
      let f := jointBodyCut (fun j => (h j).face)
      ∀ (o : M) (φ : OpenPartialHomeomorph V M), IsChart g o r φ → ∀ x ∈ ball (0 : V) r,
      ‖f (φ x)‖ ≤ A ∧ ‖fderiv ℝ (f ∘ φ) x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) x‖ ≤ C ∧
      (|f (φ x)| ≤ 3 / 32 → ∃ w : V, ‖w‖ ≤ 1 ∧ a₀ / 2 ≤ fderiv ℝ (f ∘ φ) x w) := by
  obtain ⟨a,b,c,ha,hb,hc,I⟩ := exists_scaled_clipped_chart_jet_bounds hr ha₀ a₁
  refine ⟨max 1 (6*(a+2)),6*b,6*c,(by positivity),(by positivity),(by positivity),?_⟩
  intro N _ _ _ _ _ _ g K _ h hlo hup hs f o φ hφ x hx
  have hp := (hφ.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).continuousAt
  rcases (separated_body_ends_of_regions h hs).germ (φ x) with he | ⟨j,he,_⟩
  · have he' : f ∘ φ =ᶠ[𝓝 x] fun _ => (-1:ℝ) := he.comp_tendsto hp
    have hj : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he'.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq,fderiv_const_apply]
    have h₂ := hj.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at h₂
    have hval : f (φ x) = -1 := he'.self_of_nhds
    rw [hval,hj.self_of_nhds,h₂]
    norm_num
    exact ⟨hb,hc⟩
  · let S := h j
    have H := I N S.Q g S.center o S.embedding S.scale S.scale_pos (hlo j) (hup j)
      S.shell S.error_le S.radius S.clipped φ hφ x hx
    have hface := bodyFaceCut_jet_bounds S.side S.level_mem (S.radius ∘ φ) x (half_pos ha₀).le
      H.1 H.2.1 H.2.2.1 H.2.2.2
    have he' : f ∘ φ =ᶠ[𝓝 x] S.face ∘ φ := he.comp_tendsto hp
    have hval : f (φ x) = S.face (φ x) := he'.self_of_nhds
    have hj : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x] fderiv ℝ (S.face ∘ φ) :=
      he'.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq (𝕜 := ℝ)
    rw [hval,he'.fderiv_eq,hj.fderiv_eq]
    exact ⟨hface.1.trans (le_max_right ..),hface.2.1,hface.2.2.1,hface.2.2.2⟩

end DifferentialGeometry.FourManifold
