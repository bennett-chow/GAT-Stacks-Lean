import RicciFlow.VolumeDichotomy.SynchronousFrame
import RicciFlow.VolumeDichotomy.ShrinkerPullback

/-! Actual adapted frames from regular potential normals and prescribed
orthonormal tangent data. The Hodge coefficients at the center are unchanged.
No curvature derivative or spectral projection derivative is assumed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Sectional Hodge coefficients of actual tangent vectors at one point. -/
def pointwiseHorizontalHodgeMatrix (g : SmoothRiemannianMetric I M) (x : M)
    (b : Fin 3 → TangentSpace I x) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  metricRm04 g x ![b (horizontalHodgePair i).1, b (horizontalHodgePair i).2,
    b (horizontalHodgePair j).2, b (horizontalHodgePair j).1]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth frame data constructed from a prescribed potential-normal frame.
The frame is orthonormal on its whole open neighborhood and synchronous in
all tangent directions at the center. -/
structure PotentialSynchronousFrameAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (b : Fin 3 → TangentSpace I x) where
  normal : SmoothTangentField (I := I) (M := M)
  horizontal : Fin 3 → SmoothTangentField (I := I) (M := M)
  neighborhood : Set M
  isOpen_neighborhood : IsOpen neighborhood
  center_mem : x ∈ neighborhood
  normal_germ : (fun y => normal y) =ᶠ[𝓝 x] potentialUnitNormal g f
  orthonormal_on : ∀ y ∈ neighborhood, HorizontalOrthonormalFrameAt g normal horizontal y
  horizontal_center : ∀ i, horizontal i x = b i
  synchronous : ∀ (w : TangentSpace I x) (i : Fin 3),
    metricCov g (fun y => horizontal i y) x w =
      (-g.inner x (horizontal i x) (metricCov g (fun y => normal y) x w)) • normal x

namespace PotentialSynchronousFrameAt
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {x : M}
  {b : Fin 3 → TangentSpace I x}

/-- The actual normal followed by the constructed horizontal frame. -/
def frame (F : PotentialSynchronousFrameAt g f x b) :
    Fin 4 → SmoothTangentField (I := I) (M := M) := Fin.cons F.normal F.horizontal

omit [T2Space M] in
theorem synchronous_along (F : PotentialSynchronousFrameAt g f x b)
    (X : SmoothTangentField (I := I) (M := M)) :
    SynchronousHorizontalAlongAt g X F.normal F.horizontal x := F.synchronous (X x)

omit [T2Space M] in
theorem normal_center (F : PotentialSynchronousFrameAt g f x b) :
    F.normal x = potentialUnitNormal g f x := F.normal_germ.self_of_nhds

omit [T2Space M] in
theorem orthonormal_germ (F : PotentialSynchronousFrameAt g f x b) :
    ∀ᶠ y in 𝓝 x, HorizontalOrthonormalFrameAt g F.normal F.horizontal y :=
  Filter.eventually_of_mem (F.isOpen_neighborhood.mem_nhds F.center_mem) F.orthonormal_on

theorem hodge_center (F : PotentialSynchronousFrameAt g f x b) :
    horizontalHodgeSectionalMatrix g F.horizontal x = pointwiseHorizontalHodgeMatrix g x b := by
  ext i j
  simp only [horizontalHodgeSectionalMatrix, pointwiseHorizontalHodgeMatrix, F.horizontal_center]

omit [T2Space M] in
/-- Smooth representative derivatives are the actual normal derivatives. -/
theorem normal_covDerivative [I.Boundaryless]
    (F : PotentialSynchronousFrameAt g f x b) (hregular : 0 < normGradSqFun g f x) :
    metricCov g (fun y => F.normal y) x = metricCov g (potentialUnitNormal g f) x := by
  apply (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    F.normal.mdifferentiableAt
    ((potentialUnitNormal_contMDiffAt g f.contMDiff x hregular).mdifferentiableAt (by simp))
    (by simp) F.normal_germ

end PotentialSynchronousFrameAt

/-- Regularity of the actual potential is the only normal-field input. -/
theorem exists_potentialSynchronousFrameAt [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hregular : 0 < normGradSqFun g f x) (b : Fin 3 → TangentSpace I x)
    (hbnormal : ∀ i, g.inner x (b i) (potentialUnitNormal g f x) = 0)
    (hbON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    Nonempty (PotentialSynchronousFrameAt g f x b) := by
  obtain ⟨v, hv⟩ := potentialUnitNormal_exists_smooth_representative g f x hregular
  have hpos : ∀ᶠ y in 𝓝 x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hregular)
  have hvunit : ∀ᶠ y in 𝓝 x, g.inner y (v y) (v y) = 1 := by
    filter_upwards [hv, hpos] with y hy hp
    rw [hy]
    exact potentialUnitNormal_unit g f y hp
  have hvx : v x = potentialUnitNormal g f x := hv.self_of_nhds
  have hbv (i) : g.inner x (b i) (v x) = 0 := by
    rw [hvx]
    exact hbnormal i
  obtain ⟨U, hU, hxU, Y, hON, hY, hsync⟩ :=
    exists_synchronous_horizontal_frame g v x hvunit b hbv hbON
  exact ⟨⟨v, Y, U, hU, hxU, hv, hON, hY, hsync⟩⟩

/-- Sequence selection preserves the actual four-basis at every center.
All neighborhood, normal-germ and synchronous data are retained in `F n`. -/
theorem exists_potentialSynchronousFrame_sequence [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (f : ℕ → C^∞⟮I, M; ℝ⟯) (x : ℕ → M)
    (hregular : ∀ n, 0 < normGradSqFun (g n) (f n) (x n))
    (b : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hbON : ∀ n i j, (g n).inner (x n) (b n i) (b n j) = if i = j then 1 else 0)
    (hbnormal : ∀ n, b n 0 = potentialUnitNormal (g n) (f n) (x n)) :
    ∃ F : ∀ n, PotentialSynchronousFrameAt (g n) (f n) (x n) (fun i => b n i.succ),
      ∀ n i, (F n).frame i (x n) = b n i := by
  classical
  have hF (n) : Nonempty (PotentialSynchronousFrameAt (g n) (f n) (x n)
      (fun i => b n i.succ)) := by
    apply exists_potentialSynchronousFrameAt (g n) (f n) (x n) (hregular n)
    · intro i
      rw [← hbnormal n]
      simpa using hbON n i.succ 0
    · intro i j
      simpa using hbON n i.succ j.succ
  let F := fun n => Classical.choice (hF n)
  refine ⟨F, ?_⟩
  intro n i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [PotentialSynchronousFrameAt.frame, Fin.cons_zero] using
      (F n).normal_center.trans (hbnormal n).symm
  · exact (F n).horizontal_center j

/-- Eventual potential-normal data admit frames at every index without
reindexing. At exceptional indices the prescribed ambient ON basis is extended
by metric-normal sections, so all synchronous identities still hold. -/
theorem exists_eventually_potential_frame_sequence [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (f : ℕ → C^∞⟮I, M; ℝ⟯) (x : ℕ → M)
    (hregular : ∀ᶠ n in atTop, 0 < normGradSqFun (g n) (f n) (x n))
    (b : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hbON : ∀ n i j, (g n).inner (x n) (b n i) (b n j) = if i = j then 1 else 0)
    (hbnormal : ∀ᶠ n in atTop, b n 0 = potentialUnitNormal (g n) (f n) (x n)) :
    ∃ (v : ℕ → SmoothTangentField (I := I) (M := M))
      (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)),
      (∀ n, ∀ᶠ y in 𝓝 (x n), HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y) ∧
      (∀ n i, (Fin.cons (v n) (Y n) :
        Fin 4 → SmoothTangentField (I := I) (M := M)) i (x n) = b n i) ∧
      (∀ n (w : TangentSpace I (x n)) i,
        metricCov (g n) (fun y => Y n i y) (x n) w =
          (-(g n).inner (x n) (Y n i (x n))
            (metricCov (g n) (fun y => v n y) (x n) w)) • v n (x n)) ∧
      (∀ᶠ n in atTop, (fun y => v n y) =ᶠ[𝓝 (x n)] potentialUnitNormal (g n) (f n)) ∧
      ∀ n, horizontalHodgeSectionalMatrix (g n) (Y n) (x n) =
        pointwiseHorizontalHodgeMatrix (g n) (x n) (fun i => b n i.succ) := by
  classical
  let P (n : ℕ) := 0 < normGradSqFun (g n) (f n) (x n) ∧
    b n 0 = potentialUnitNormal (g n) (f n) (x n)
  have hP : ∀ᶠ n in atTop, P n := hregular.and hbnormal
  have hchoice (n : ℕ) :
      ∃ (v : SmoothTangentField (I := I) (M := M))
        (Y : Fin 3 → SmoothTangentField (I := I) (M := M)),
        (∀ᶠ y in 𝓝 (x n), HorizontalOrthonormalFrameAt (g n) v Y y) ∧
        (∀ i, (Fin.cons v Y : Fin 4 → SmoothTangentField (I := I) (M := M))
          i (x n) = b n i) ∧
        (∀ (w : TangentSpace I (x n)) i,
          metricCov (g n) (fun y => Y i y) (x n) w =
            (-(g n).inner (x n) (Y i (x n))
              (metricCov (g n) (fun y => v y) (x n) w)) • v (x n)) ∧
        (P n → (fun y => v y) =ᶠ[𝓝 (x n)] potentialUnitNormal (g n) (f n)) ∧
        horizontalHodgeSectionalMatrix (g n) Y (x n) =
          pointwiseHorizontalHodgeMatrix (g n) (x n) (fun i => b n i.succ) := by
    by_cases hp : P n
    · obtain ⟨F⟩ := exists_potentialSynchronousFrameAt (g n) (f n) (x n) hp.1
        (fun i => b n i.succ)
        (fun i => by rw [← hp.2]; simpa using hbON n i.succ 0)
        (fun i j => by simpa using hbON n i.succ j.succ)
      refine ⟨F.normal, F.horizontal, F.orthonormal_germ, ?_, F.synchronous,
        fun _ => F.normal_germ, F.hodge_center⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using F.normal_center.trans hp.2.symm
      · exact F.horizontal_center j
    · obtain ⟨U, hU, hxU, e, heON, hevalue, heD⟩ :=
        exists_metric_orthonormal_normal_sections (g n) (x n) (b n) (hbON n)
      refine ⟨e 0, (fun i => e i.succ), ?_, ?_, ?_, fun h => (hp h).elim, ?_⟩
      · filter_upwards [hU.mem_nhds hxU] with y hy
        refine ⟨?_, ?_, ?_⟩
        · simpa using heON y hy 0 0
        · intro i
          simpa using heON y hy i.succ 0
        · intro i j
          simpa using heON y hy i.succ j.succ
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hevalue 0
        · exact hevalue j.succ
      · intro w i
        rw [heD i.succ, heD 0]
        simp
      · ext i j
        simp only [horizontalHodgeSectionalMatrix, pointwiseHorizontalHodgeMatrix, hevalue]
  choose v Y hON hcenter hsync hnormal hhodge using hchoice
  exact ⟨v, Y, hON, hcenter, hsync, hP.mono (fun n hn => hnormal n hn), hhodge⟩

end RicciFlow.VolumeDichotomy
