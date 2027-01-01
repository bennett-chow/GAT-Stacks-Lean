import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Radial
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Sign

/-! Disjoint shells and connected radial segments in the native joint cut. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 4) M}
  {J : Type} [Fintype J]

theorem central_shell_subset_endRegion (h : MarkedBodyEnd g) (hlevel : h.level = 3 / 2)
    {a b : ℝ} (ha : 95 / 64 ≤ a) (hb : b ≤ 97 / 64) :
    h.embedding '' roundShell h.Q a b ⊆ h.endRegion := by
  rintro _ ⟨q,hq,rfl⟩
  apply h.support_face
  apply subset_tsupport
  change bodyFaceCut h.side h.level (h.radius (h.embedding q))+1 ≠ 0
  rw [hlevel,h.clipped.model q ⟨by linarith [hq.1],by linarith [hq.2]⟩,
    collarRadiusProfile_middle ⟨by linarith [hq.1],by linarith [hq.2]⟩]
  intro he
  have hh := abs_central_face h.side q.1.val
  rw [show bodyFaceCut h.side (3/2) q.1.val = -1 by linarith] at hh
  have hd : |q.1.val-3/2| ≤ 1/64 := abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩
  norm_num at hh
  linarith

theorem abs_joint_cut_le_on_correction_support (h : J → MarkedBodyEnd g)
    (hlevel : ∀ j, (h j).level = 3 / 2)
    (hsep : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) (j : J) :
    ∀ x ∈ (h j).embedding '' roundShell (h j).Q (191 / 128) (193 / 128),
      |jointBodyCut (fun k => (h k).face) x| ≤ 1 / 32 := by
  rintro _ ⟨q,hq,rfl⟩
  rw [central_joint_radial_value h hlevel hsep j q ⟨by linarith [hq.1],by linarith [hq.2]⟩,
    abs_central_face]
  have hd : |q.1.val-3/2| ≤ 1/128 := abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩
  linarith

theorem central_joint_exists_preconnected_to_zero (h : J → MarkedBodyEnd g)
    (hlevel : ∀ j, (h j).level = 3 / 2)
    (hsep : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (U : TopologicalSpace.Opens M) (hU : ∀ j,
      (h j).embedding '' roundShell (h j).Q (95 / 64) (97 / 64) ⊆ U)
    (x : U) (hx : |jointBodyCut (fun k => (h k).face) x.val| ≤ 1 / 16) :
    ∃ K : Set U, IsPreconnected K ∧ x ∈ K ∧
      ∃ y ∈ K, jointBodyCut (fun k => (h k).face) y.val = 0 := by
  obtain ⟨j,q,hq,he⟩ := exists_original_collar_of_small_joint_cut h hlevel hsep x.val hx
  let I := Icc (95/64:ℝ) (97/64)
  let rho (t : I) : positiveRadius := ⟨t.val,by change 0 < t.val; linarith [t.property.1]⟩
  let f (t : I) := (rho t,q.2)
  have hK (t : I) : f t ∈ roundShell (h j).Q (95/64) (97/64) := t.property
  let path (t : I) : U := ⟨(h j).embedding (f t),hU j (mem_image_of_mem _ (hK t))⟩
  have hc : Continuous f := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  have hc' : Continuous path := (ContinuousOn.comp_continuous
    (h j).embedding.contMDiffOn_toFun.continuousOn hc (fun t => (h j).shell.source
      ⟨by linarith [(hK t).1],by linarith [(hK t).2]⟩)).subtype_mk _
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let t₀ : I := ⟨3/2,by constructor <;> norm_num⟩
  refine ⟨range path,isPreconnected_range hc',⟨⟨q.1.val,hq⟩,Subtype.ext he⟩,
    path t₀,mem_range_self _,?_⟩
  rw [show (path t₀).val = (h j).embedding (f t₀) from rfl,
    central_joint_radial_value h hlevel hsep j _ (hK t₀)]
  change bodyFaceCut _ (3/2) (3/2) = 0
  rw [bodyFaceCut,sub_self,mul_zero]

end DifferentialGeometry.FourManifold
