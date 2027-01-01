import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Shells

/-! The matched original collars identify both the joint zero set and its retained side. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M N : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [TopologicalSpace N] [ChartedSpace V N]
    [IsManifold (𝓡 4) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
    {g : SmoothRiemannianMetric (𝓡 4) M} {g' : SmoothRiemannianMetric (𝓡 4) N}
    {J : Type} [Fintype J]

/-- Matching the two-sided band preserves the retained side locally. -/
theorem central_joint_germ_of_matched_collars (h : J → MarkedBodyEnd g) (k : J → MarkedBodyEnd g')
    (hl : ∀ j, (h j).level = 3 / 2) (hl' : ∀ j, (k j).level = 3 / 2)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (hs' : Pairwise fun i j => Disjoint (k i).endRegion (k j).endRegion)
    (hside : ∀ j, (h j).side = (k j).side) (D : (j : J) → (h j).Q.Q → (k j).Q.Q) (T : M → N)
    (hT : ∀ j q, q ∈ roundShell (h j).Q (383 / 256) (385 / 256) →
      T ((h j).embedding q) = (k j).embedding (q.1, D j q.2))
    (x : M) (hx : jointBodyCut (fun k => (h k).face) x = 0) :
    jointBodyCut (fun j => (h j).face) =ᶠ[𝓝 x] jointBodyCut (fun j => (k j).face) ∘ T := by
  obtain ⟨j,⟨z,hz⟩,_⟩ := (joint_body_cut_zero_iff_unique_original_slice h hs x).mp hx
  let e := (h j).embedding
  let q : positiveRadius × (h j).Q.Q := (⟨3/2,by change 0 < (3/2:ℝ); norm_num⟩,z)
  have he : e q = x := by
    convert hz using 2
    exact Prod.ext (Subtype.ext (hl j).symm) rfl
  have hq : q ∈ e.source := (h j).shell.source ⟨by norm_num [q],by norm_num [q]⟩
  have htarget := he ▸ e.map_source hq
  have hr : (e.symm x).1.val = 3/2 := by
    rw [← he]; exact congrArg (fun t : positiveRadius × (h j).Q.Q => t.1.val) (e.left_inv hq)
  have hc := continuous_subtype_val.continuousAt.comp (continuous_fst.continuousAt.comp
    (e.contMDiffOn_invFun.continuousOn.continuousAt (e.open_target.mem_nhds htarget)))
  have hm := hc.preimage_mem_nhds (Ioo_mem_nhds
    (by rw [hr]; norm_num : (383/256:ℝ) < (e.symm x).1.val)
    (by rw [hr]; norm_num : (e.symm x).1.val < 385/256))
  filter_upwards [e.open_target.mem_nhds htarget,hm] with y hy hy'
  let q' := e.symm y
  have hmiddle : q' ∈ roundShell (h j).Q (383/256) (385/256) := ⟨hy'.1.le,hy'.2.le⟩
  have hbig : q' ∈ roundShell (h j).Q (95/64) (97/64) :=
    ⟨by linarith [hmiddle.1],by linarith [hmiddle.2]⟩
  have key := hT j q' hmiddle
  have he' : (h j).embedding q' = y := e.right_inv hy
  change jointBodyCut _ y = jointBodyCut _ (T y)
  rw [← he',key,central_joint_radial_value h hl hs j q' hbig,
    central_joint_radial_value k hl' hs' j (q'.1,D j q'.2) hbig,hside]

/-- Every target zero is already the image of a matched original zero. Injectivity of the common
body comparison therefore rules out any additional zero elsewhere in its domain. -/
theorem joint_zero_iff_of_matched_collars (h : J → MarkedBodyEnd g) (k : J → MarkedBodyEnd g')
    (hl : ∀ j, (h j).level = 3 / 2) (hl' : ∀ j, (k j).level = 3 / 2)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (hs' : Pairwise fun i j => Disjoint (k i).endRegion (k j).endRegion)
    (D : (j : J) → (h j).Q.Q ≃ (k j).Q.Q) (T : M → N) {U : Set M} (hU : ∀ j,
      (h j).embedding '' roundShell (h j).Q (95 / 64) (97 / 64) ⊆ U)
    (hinj : InjOn T U)
    (hT : ∀ j q, q ∈ roundShell (h j).Q (383 / 256) (385 / 256) →
      T ((h j).embedding q) = (k j).embedding (q.1, D j q.2)) :
    ∀ x ∈ U, jointBodyCut (fun j => (h j).face) x = 0 ↔
      jointBodyCut (fun j => (k j).face) (T x) = 0 := by
  let t : positiveRadius := ⟨3/2,by change 0 < (3/2:ℝ); norm_num⟩
  have mid {P : RoundSphereQuotient V 3} (z : P.Q) : (t,z) ∈ roundShell P (383/256) (385/256) :=
    ⟨by norm_num [t],by norm_num [t]⟩
  have big {P : RoundSphereQuotient V 3} (z : P.Q) : (t,z) ∈ roundShell P (95/64) (97/64) :=
    ⟨by norm_num [t],by norm_num [t]⟩
  have val₁ (j : J) (z : (h j).Q.Q) : jointBodyCut (fun j => (h j).face) ((h j).embedding (t,z)) =
      0 := by rw [central_joint_radial_value h hl hs j _ (big z)]; simp [t,bodyFaceCut]
  have val₂ (j : J) (z : (k j).Q.Q) : jointBodyCut (fun j => (k j).face) ((k j).embedding (t,z)) =
      0 := by rw [central_joint_radial_value k hl' hs' j _ (big z)]; simp [t,bodyFaceCut]
  intro x hx
  constructor
  · intro he
    obtain ⟨j,⟨z,hz⟩,_⟩ := (joint_body_cut_zero_iff_unique_original_slice h hs _).mp he
    have hj : (h j).embedding (t,z) = x := by
      convert hz using 2
      exact Prod.ext (Subtype.ext (hl j).symm) rfl
    rw [← hj,hT j _ (mid z)]
    exact val₂ _ _
  · intro he
    obtain ⟨j,⟨z,hz⟩,_⟩ := (joint_body_cut_zero_iff_unique_original_slice k hs' _).mp he
    have hj : (k j).embedding (t,z) = T x := by
      convert hz using 2
      exact Prod.ext (Subtype.ext (hl' j).symm) rfl
    let w := (D j).symm z
    have hw : T ((h j).embedding (t,w)) = T x := by
      rw [hT j _ (mid w)]
      exact (congrArg (fun u => (k j).embedding (t,u)) ((D j).apply_symm_apply z)).trans hj
    exact hinj (hU _ (mem_image_of_mem _ (big w))) hx hw ▸ val₁ j w

end DifferentialGeometry.FourManifold
