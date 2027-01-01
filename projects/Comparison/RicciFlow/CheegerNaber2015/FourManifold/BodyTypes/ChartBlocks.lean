import RicciFlow.CheegerNaber2015.RegularConvergence.Transplant
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

/-! A finite harmonic atlas realizes its body neighborhood by genuine smooth coordinate blocks. -/
noncomputable section
open Set Metric Manifold Function Filter Topology
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
variable {n : ℕ}
local notation "E" => Coordinates n
variable {J M : Type*} [Fintype J] [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {x : J → M} {r : ℝ}
    {φ : J → OpenPartialHomeomorph (Coordinates n) M}

/-- The scalar bump and its weighted coordinate vector record both chart membership
and genuine inverse coordinates. The blocks vanish outside the individual chart images. -/
def bodyChartMap (φ : J → OpenPartialHomeomorph E M) (r : ℝ) (b : ContDiffBump (0 : E))
    (y : M) (j : J) : E × ℝ := transplant (φ j) r (fun z => (b z • z,b z)) y

theorem bodyChartMap_smooth (h : ∀ j, IsChart g (x j) r (φ j)) (b : ContDiffBump (0 : E))
    (hb : b.rOut < r) :
    ContMDiff (𝓡 n) 𝓘(ℝ,J → E × ℝ) ∞ (bodyChartMap φ r b) := by
  apply contMDiff_pi_space.mpr
  intro j
  have hs : support (fun z : E => (b z • z,b z)) ⊆ closedBall 0 b.rOut := by
    intro z hz
    by_contra hn
    have he := b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hn)).le
    exact hz (by simp [he])
  exact ((h j).transplant_smooth_compact (b.contDiff.smul contDiff_id |>.prodMk b.contDiff)
    (isCompact_closedBall 0 _) (closedBall_subset_ball hb) hs).1

omit [Fintype J] [T2Space M] in
theorem bodyChartMap_coord (h : ∀ j, IsChart g (x j) r (φ j)) (b : ContDiffBump (0 : E))
    (hb : b.rOut < r) {j : J} {z : E} (hz : z ∈ closedBall 0 b.rIn) :
    bodyChartMap φ r b (φ j z) j = (z,1) := by
  have he := (h j).transplant_comp (fun w => (b w • w,b w))
    (closedBall_subset_ball (b.rIn_lt_rOut.trans hb) hz)
  change transplant _ _ _ _ = _
  simpa only [Function.comp_apply,b.one_of_mem_closedBall hz,one_smul] using he

omit [Fintype J] [T2Space M] in
theorem bodyChartMap_injOn (h : ∀ j, IsChart g (x j) r (φ j)) (b : ContDiffBump (0 : E))
    (hb : b.rOut < r) : InjOn (bodyChartMap φ r b) (⋃ j, φ j '' closedBall 0 b.rIn) := by
  intro y hy w _ he
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
  have hcoord : bodyChartMap φ r b w j = (z,1) :=
    (congrFun he j).symm.trans (bodyChartMap_coord h b hb hz)
  by_cases hw : w ∈ φ j '' ball 0 r
  · obtain ⟨v,hv,rfl⟩ := hw
    have hi := (h j).transplant_comp (fun a => (b a • a,b a)) hv
    change bodyChartMap φ r b (φ j v) j = (b v • v, b v) at hi
    rw [hi] at hcoord
    have h₁ := congrArg Prod.snd hcoord
    have h₂ := congrArg Prod.fst hcoord
    change b v = 1 at h₁
    change b v • v = z at h₂
    rw [h₁,one_smul] at h₂
    exact congrArg (φ j) h₂.symm
  · change (φ j '' ball 0 r).indicator _ w = _ at hcoord
    rw [indicator_of_notMem hw] at hcoord
    have hh := congrArg Prod.snd hcoord
    norm_num at hh

theorem bodyChartMap_injective_mfderiv (h : ∀ j, IsChart g (x j) r (φ j))
    (b : ContDiffBump (0 : E)) (hb : b.rOut < r) {y : M}
    (hy : y ∈ ⋃ j, φ j '' ball 0 b.rIn) :
    Injective (mfderiv (𝓡 n) 𝓘(ℝ,J → E × ℝ) (bodyChartMap φ r b) y) := by
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
  let F := bodyChartMap φ r b
  let π : (J → E × ℝ) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) j)
  let W := φ j '' ball 0 b.rIn
  have hs : ball (0 : E) b.rIn ⊆ (φ j).source :=
    (ball_subset_ball (b.rIn_lt_rOut.trans hb).le).trans (h j).source_subset
  have ho : IsOpen W := (φ j).isOpen_image_of_subset_source isOpen_ball hs
  have hW : W ∈ 𝓝 (φ j z) := ho.mem_nhds (mem_image_of_mem _ hz)
  have he : (φ j).symm =ᶠ[𝓝 (φ j z)] π ∘ F := by
    filter_upwards [hW] with u hu
    obtain ⟨v,hv,rfl⟩ := hu
    rw [(φ j).left_inv (hs hv)]
    change v = (bodyChartMap φ r b (φ j v) j).1
    rw [bodyChartMap_coord h b hb (ball_subset_closedBall hv)]
  have hF := (bodyChartMap_smooth h b hb).mdifferentiableAt (x := φ j z) (by simp)
  have hπ := (π.contMDiff (n := ∞)).mdifferentiableAt (x := F (φ j z)) (by simp)
  have hder := he.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
  rw [mfderiv_comp _ hπ hF] at hder
  have htarget : φ j z ∈ φ j '' ball 0 r :=
    mem_image_of_mem _ (ball_subset_ball (b.rIn_lt_rOut.trans hb).le hz)
  have hinv : Injective (mfderiv (𝓡 n) (𝓡 n) (φ j).symm (φ j z)) := by
    have hm : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (φ j).symm (φ j z) :=
      ⟨(h j).coordinateDiffeomorph.symm,htarget,fun _ _ => rfl⟩
    exact (hm.isInvertible_mfderiv (by simp)).injective
  intro v w hv
  apply hinv
  rw [hder]
  simp only [ContinuousLinearMap.comp_apply]
  change mfderiv (𝓡 n) 𝓘(ℝ,J → E × ℝ) F (φ j z) v = _ at hv
  rw [hv]

end DifferentialGeometry.FourManifold
