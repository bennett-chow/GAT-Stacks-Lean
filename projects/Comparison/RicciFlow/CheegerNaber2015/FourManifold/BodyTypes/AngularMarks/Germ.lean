import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Test
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.ScalarJets

/-! The true angular observations in arbitrary harmonic body parameters. -/
noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {p o : M} {Q : RoundSphereQuotient V 3}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

private theorem subband : roundShell Q 1 (15/8) ⊆ roundShell Q (1/2) 2 :=
  fun _ h => ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans h.1,h.2.trans (by norm_num)⟩

theorem shellObservation_chart_germ {ε r : ℝ}
    (H : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64)
    {u : positiveRadius × Q.Q → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u)
    (hs : support u ⊆ roundShell Q 1 (15 / 8)) {φ : OpenPartialHomeomorph V M}
    (hφ : IsChart g o r φ) {x : V} (hx : x ∈ ball 0 r) :
    (shellObservation e u ∘ φ =ᶠ[𝓝 x] fun _ => 0) ∨
      ∃ F : V → V, F x ∈ coordinateCollar 4 1 (15 / 8) ∧ ContDiffAt ℝ ∞ F x ∧
        shellObservation e u ∘ φ =ᶠ[𝓝 x] (u ∘ roundShellCover Q) ∘ F ∧
        ‖fderiv ℝ F x‖ ≤ 2 ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤
          54 * max (64 * ((1 / 1000 : ℝ) / r)) (1 / 64) := by
  have hsm := shellObservation_smooth e hu (isCompact_roundShell Q zero_lt_one) hs
    (subband.trans H.source)
  by_cases he : φ x ∈ e '' roundShell Q 1 (15/8)
  swap
  · left
    have hnot := mt (fun hz => hsm.2 hz) he
    exact (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((hφ.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).continuousAt)
  right
  obtain ⟨y,hy,hey⟩ := he
  obtain ⟨w,hw⟩ := Q.proj_surjective y.2
  let z := y.1.val • w.val
  have hn : ‖z‖ = y.1.val := by
    simp only [z,norm_smul,Real.norm_of_nonneg y.1.property.le,norm_eq_of_mem_sphere w,mul_one]
  have hz : z ∈ coordinateCollar 4 1 (15/8) := by
    change ‖z‖ ∈ Icc 1 (15/8:ℝ)
    rw [hn]; exact hy
  have hzu : z ∈ openCartesianAnnulus (1/2) 2 :=
    ⟨(by norm_num : (1/2:ℝ) < 1).trans_le hz.1,hz.2.trans_lt (by norm_num)⟩
  have hπ : roundShellCover Q z = y := by
    rw [roundShellCover_smul_of_direction Q y.1 w,hw]
  have hp : φ x = e (roundShellCover Q z) := hπ.symm ▸ hey.symm
  obtain ⟨F,hF,hG,heq,hL,_,hD⟩ := exists_cartesian_parameters_on_body_chart H hε hφ hx hzu hp
  refine ⟨F,hF.symm ▸ hz,hG,?_,ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun v => (hL v).1),hD⟩
  have hm : F x ∈ openCartesianAnnulus (1/2) 2 := hF.symm ▸ hzu
  filter_upwards [heq,hG.continuousAt.preimage_mem_nhds
    ((openCartesianAnnulus (1/2) 2).isOpen.mem_nhds hm)] with y h₁ h₂
  have hnorm := roundShellCover_radius Q (F y)
    (norm_pos_iff.mp ((by norm_num : 0 < (1/2:ℝ)).trans h₂.1))
  have hrad : roundShellCover Q (F y) ∈ roundShell Q (1/2) 2 := by
    change (roundShellCover Q (F y)).1.val ∈ Icc _ _
    rw [hnorm]; exact ⟨h₂.1.le,h₂.2.le⟩
  change shellObservation e u (φ y) = u (roundShellCover Q (F y))
  change e (roundShellCover Q (F y)) = φ y at h₁
  rw [← h₁,shellObservation_model e u (H.source hrad)]

end DifferentialGeometry.FourManifold
