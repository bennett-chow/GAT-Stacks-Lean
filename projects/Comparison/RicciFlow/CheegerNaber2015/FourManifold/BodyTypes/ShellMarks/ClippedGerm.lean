import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.Overlap
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.ScalarJets

/-! Recover the actual clipped radial observable in every original body chart. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {Q : RoundSphereQuotient V 3} {p : M} {g : SmoothRiemannianMetric (𝓡 4) M}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

theorem IsBoundaryRadius.chart_germ {u : M → ℝ} (R : IsBoundaryRadius Q g p e u)
    {ε r : ℝ} (H : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64)
    {o : M} {φ : OpenPartialHomeomorph V M} (hφ : IsChart g o r φ) {x : V} (hx : x ∈ ball 0 r) :
    (∃ c ∈ ({5 / 4, 7 / 4} : Set ℝ), u ∘ φ =ᶠ[𝓝 x] fun _ => c) ∨
      ∃ F : V → V, F x ∈ openCartesianAnnulus (1 / 2) 2 ∧ ContDiffAt ℝ ∞ F x ∧
        u ∘ φ =ᶠ[𝓝 x] (fun z : V => collarRadiusProfile ‖z‖) ∘ F ∧
        (∀ v, ‖fderiv ℝ F x v‖ ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * ‖fderiv ℝ F x v‖) ∧
        Surjective (fderiv ℝ F x) ∧
        ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54 * max (64 * ((1 / 1000 : ℝ) / r)) (1 / 64) := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let t (z : V) := dist (φ z) p
  have ht : ContinuousAt t x := (hφ.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).continuousAt.dist
    continuousAt_const
  by_cases hlo : t x < 9/8
  · left
    refine ⟨5/4,by simp,?_⟩
    filter_upwards [ht.preimage_mem_nhds (Iio_mem_nhds hlo)] with y hy using R.inside (φ y) hy.le
  by_cases hup : 15/8 < t x
  · left
    refine ⟨7/4,by simp,?_⟩
    filter_upwards [ht.preimage_mem_nhds (Ioi_mem_nhds hup)] with y hy using R.outside (φ y) hy.le
  right
  let m := e.symm (φ x)
  obtain ⟨hm,_,_⟩ := R.original (φ x) ⟨le_of_not_gt hlo,le_of_not_gt hup⟩
  have hcap := (H.capture (φ x) (by change 1/2 ≤ t x; linarith)
    (by change t x ≤ 2; linarith)).2
  change |m.1.val - t x| < ε at hcap
  obtain ⟨v,hv⟩ := Q.proj_surjective m.2
  let z := m.1.val • v.val
  have hnorm : ‖z‖ = m.1.val := by
    rw [show z = m.1.val • v.val from rfl,norm_smul,Real.norm_of_nonneg m.1.property.le,
      norm_eq_of_mem_sphere v,mul_one]
  have hz : z ∈ openCartesianAnnulus (1/2) 2 := by
    change 1/2 < ‖z‖ ∧ ‖z‖ < 2
    rw [hnorm]
    constructor <;> linarith [(abs_lt.mp hcap).1,(abs_lt.mp hcap).2]
  have hp : φ x = e (roundShellCover Q z) := by
    rw [roundShellCover_smul_of_direction Q m.1 v,hv]
    exact (e.right_inv hm).symm
  obtain ⟨F,hF,hsm,heq,hL,hs,hD⟩ := exists_cartesian_parameters_on_body_chart H hε hφ hx hz hp
  have hFx : F x ∈ openCartesianAnnulus (1/2) 2 := hF.symm ▸ hz
  refine ⟨F,hFx,hsm,?_,hL,hs,hD⟩
  filter_upwards [heq,hsm.continuousAt.preimage_mem_nhds
    ((openCartesianAnnulus (1/2) 2).isOpen.mem_nhds hFx)] with y hy hy'
  have hn := roundShellCover_radius Q (F y)
    (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans hy'.1))
  have hrad : roundShellCover Q (F y) ∈ roundShell Q (1/2) 2 := by
    change 1/2 ≤ (roundShellCover Q (F y)).1.val ∧ (roundShellCover Q (F y)).1.val ≤ 2
    rw [hn]
    exact ⟨hy'.1.le,hy'.2.le⟩
  change u (φ y) = collarRadiusProfile ‖F y‖
  change e (roundShellCover Q (F y)) = φ y at hy
  rw [← hy,R.model _ hrad,hn]

end DifferentialGeometry.FourManifold
