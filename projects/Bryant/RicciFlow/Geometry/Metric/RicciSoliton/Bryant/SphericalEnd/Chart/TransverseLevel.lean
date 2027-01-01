/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.HeightCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.LevelTransport
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Spherical levels transverse to a neck

In a product neck the potential need only be strictly increasing to first order
in the axial direction, with the two ends on opposite sides of the specified
height. The level inside the neck is then the image of a smooth embedding of
the sphere. Connectedness of the complete level identifies that image with
the whole level. This is the level-set step used in Law, §2.1, Corollary 2.7.
-/

noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : Nonempty S :=
  ⟨⟨NormalEndChart.north, mem_sphere_zero_iff_norm.mpr NormalEndChart.norm_north⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- The exact level in a transverse spherical collar is a smooth embedded
angular graph. It agrees with the ambient level throughout the open collar. -/
theorem exists_sphericalSection_of_transverse_neck
    (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (f : C^∞⟮I₄, M; ℝ⟯)
    {l r c : ℝ} (hlr : l < r)
    (hband : ∀ θ : S, ∀ s ∈ Icc l r, (θ, s) ∈ Φ.source)
    (haxis : ∀ θ : S, ∀ s ∈ Ioo l r, 0 < deriv (fun t => f (Φ (θ, t))) s)
    (hends : ∀ θ : S, f (Φ (θ, l)) < c ∧ c < f (Φ (θ, r))) :
    ∃ h : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h ∧ (∀ θ, h θ ∈ Ioo l r) ∧
      let ι (θ : S) := Φ (θ, h θ)
      IsSmoothEmbedding (𝓡 3) I₄ ∞ ι ∧ (∀ θ, f (ι θ) = c) ∧
        range ι = (Φ '' {q : S × ℝ | q.2 ∈ Ioo l r}) ∩ {x : M | f x = c} := by
  classical
  let U := {q : S × ℝ | q.2 ∈ Ioo l r}
  let u (q : S × ℝ) := f (Φ q)
  let T (q : S × ℝ) := (q.1, u q)
  have hsub : U ⊆ Φ.source := fun q hq => hband q.1 q.2 (Ioo_subset_Icc_self hq)
  obtain ⟨H,hHs,hHt,hH,hex⟩ := exists_transverse_height_coordinates Φ f hlr hband haxis hends
  let e := H.symm.trans Φ
  let z (θ : S) := (θ,c)
  have hz (θ : S) : z θ ∈ H.target := by
    obtain ⟨s,hs,he⟩ := hex θ
    rw [hHt]
    exact ⟨(θ,s), hs, Prod.ext rfl he⟩
  have hez (θ : S) : z θ ∈ e.source := by
    have hh := H.map_target (hz θ)
    rw [hHs] at hh
    exact ⟨hz θ, hsub hh⟩
  let ι (θ : S) := e (z θ)
  have hzs : ContMDiff (𝓡 3) P ∞ z := contMDiff_id.prodMk contMDiff_const
  have his : ContMDiff (𝓡 3) I₄ ∞ ι := fun θ =>
    (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hez θ))).comp θ hzs.contMDiffAt
  have hi : Injective ι := fun θ η h => congrArg Prod.fst
    (e.toPartialEquiv.injOn (hez θ) (hez η) h)
  have himm : IsImmersion (𝓡 3) I₄ ∞ ι := by
    apply isImmersion_of_injective_mfderiv (by simp) his
    intro θ
    have hp : MDifferentiableAt P I₄ e (z θ) := e.mdifferentiableAt (by simp) (hez θ)
    have hdz := (hasMFDerivAt_id (I := 𝓡 3) θ).prodMk
      (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ)) c θ)
    change Injective (mfderiv (𝓡 3) I₄ (e ∘ z) θ)
    rw [mfderiv_comp θ hp (hzs.mdifferentiableAt (by simp))]
    let d := (e.isLocalDiffeomorphAt P I₄ ∞ (hez θ)).mfderivToContinuousLinearEquiv (by simp)
    apply d.injective.comp
    intro v w heq
    have h := congrArg Prod.fst heq
    rw [show mfderiv (𝓡 3) P z θ = _ from hdz.mfderiv] at h
    exact h
  have hiClosed := his.continuous.isClosedEmbedding hi
  let L := {x : M | f x = c}
  let V := Φ '' U
  have hgraph (θ : S) : ∃ s ∈ Ioo l r, ι θ = Φ (θ,s) ∧ f (ι θ) = c := by
    obtain ⟨s,hs,hc⟩ := hex θ
    have hq : (θ,s) ∈ H.source := hHs.symm ▸ (show (θ,s) ∈ U from hs)
    have heq : H (θ,s) = z θ := (congrFun hH _).trans (Prod.ext rfl hc)
    have heθ : H.symm (z θ) = (θ,s) := heq ▸ H.left_inv hq
    have hp : ι θ = Φ (θ,s) := congrArg (fun q : S × ℝ => Φ q) heθ
    exact ⟨s,hs,hp, hp ▸ hc⟩
  have hVL : range ι = V ∩ L := by
    ext y
    constructor
    · rintro ⟨θ,rfl⟩
      obtain ⟨s,hs,he,hc⟩ := hgraph θ
      exact ⟨⟨(θ,s),hs,he.symm⟩,hc⟩
    · rintro ⟨⟨q,hq,rfl⟩,hc⟩
      have hmem : q ∈ H.source := hHs.symm ▸ hq
      have heq : H q = z q.1 := (congrFun hH q).trans (Prod.ext rfl hc)
      have hback : H.symm (z q.1) = q := heq ▸ H.left_inv hmem
      exact ⟨q.1, congrArg (fun q : S × ℝ => Φ q) hback⟩
  let h (θ : S) := (H.symm (z θ)).2
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h := fun θ =>
    contMDiffAt_snd.comp θ ((H.symm.contMDiffOn.contMDiffAt
      (H.open_target.mem_nhds (hz θ))).comp θ hzs.contMDiffAt)
  have hfst (θ : S) : (H.symm (z θ)).1 = θ :=
    congrArg Prod.fst ((congrFun hH (H.symm (z θ))).symm.trans (H.right_inv (hz θ)))
  have him : (fun θ : S => Φ (θ, h θ)) = ι :=
    funext fun θ => congrArg Φ (Prod.ext (hfst θ).symm rfl)
  refine ⟨h, hs, fun θ => ?_, ?_⟩
  · have ht := H.map_target (hz θ)
    rw [hHs] at ht
    exact ht
  · let A (k : S → M) := IsSmoothEmbedding (𝓡 3) I₄ ∞ k ∧
        (∀ θ, f (k θ) = c) ∧ range k = V ∩ L
    exact (congrArg A him).mpr ⟨⟨himm, hiClosed.isEmbedding⟩,
      fun θ => (hgraph θ).choose_spec.2.2, hVL⟩

set_option backward.isDefEq.respectTransparency false in
/-- A connected level crossing a marked spherical product neck is a smoothly
embedded sphere. At every angle the point on the level lies on that angle's
axial line in the given neck. -/
theorem exists_sphericalLevel_of_transverse_neck
    (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (f : C^∞⟮I₄, M; ℝ⟯)
    {l r c : ℝ} (hlr : l < r)
    (hband : ∀ θ : S, ∀ s ∈ Icc l r, (θ, s) ∈ Φ.source)
    (haxis : ∀ θ : S, ∀ s ∈ Ioo l r, 0 < deriv (fun t => f (Φ (θ, t))) s)
    (hends : ∀ θ : S, f (Φ (θ, l)) < c ∧ c < f (Φ (θ, r)))
    (hconnected : IsPreconnected {x : M | f x = c}) :
    ∃ ι : S → M, IsSmoothEmbedding (𝓡 3) I₄ ∞ ι ∧ range ι = {x | f x = c} ∧
      ∀ θ, ∃ s ∈ Ioo l r, ι θ = Φ (θ, s) := by
  classical
  obtain ⟨h, _, hh, hι, hc, hVL⟩ :=
    exists_sphericalSection_of_transverse_neck Φ f hlr hband haxis hends
  let ι (θ : S) := Φ (θ, h θ)
  let L := {x : M | f x = c}
  let U := {q : S × ℝ | q.2 ∈ Ioo l r}
  let V := Φ '' U
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hsub : U ⊆ Φ.source := fun z hz => hband z.1 z.2 (Ioo_subset_Icc_self hz)
  have hV : IsOpen V := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hsub
  have hVL' : range ι = V ∩ L := hVL
  have hwhole : L ⊆ range ι := by
    let _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hconnected
    have hrel : (Subtype.val : L → M) ⁻¹' range ι = Subtype.val ⁻¹' V := by
      ext y
      simp only [hVL', mem_preimage, mem_inter_iff, y.property, and_true]
    have hcl : IsClopen ((Subtype.val : L → M) ⁻¹' range ι) :=
      ⟨(isCompact_range hι.contMDiff.continuous).isClosed.preimage continuous_subtype_val,
        hrel ▸ (hV.preimage continuous_subtype_val)⟩
    have hne : ((Subtype.val : L → M) ⁻¹' range ι).Nonempty := by
      let θ := Classical.arbitrary S
      exact ⟨⟨ι θ,hc θ⟩, mem_range_self θ⟩
    intro y hy
    change (⟨y,hy⟩ : L) ∈ (Subtype.val : L → M) ⁻¹' range ι
    rw [hcl.eq_univ hne]
    trivial
  exact ⟨ι, hι, subset_antisymm (hVL' ▸ inter_subset_right) hwhole, fun θ => ⟨h θ, hh θ, rfl⟩⟩

end BryantBlueprint

namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- A single transverse neck on a sufficiently high level determines a smooth
normal chart on the full end, with marking induced by the given neck. -/
theorem eventually_exists_of_transverse_neck (hg : RiemannianMetricComplete g)
    (hham : ∀ x, metricScalarAt g x + normGradSqFun g f x = 1)
    (hf : Tendsto f (cocompact M) atTop) (hsc : Tendsto (metricScalarAt g) (cocompact M) (𝓝 0))
    (hone : ∀ U ∈ cocompact M, ∃ W ∈ cocompact M, W ⊆ U ∧ IsPreconnected W) :
    ∀ᶠ c : ℝ in atTop, ∀ (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) {l r : ℝ}, l < r →
      (∀ θ : S, ∀ t ∈ Icc l r, (θ,t) ∈ Φ.source) →
      (∀ θ : S, ∀ t ∈ Ioo l r, 0 < deriv (fun s => f (Φ (θ,s))) t) →
      (∀ θ : S, f (Φ (θ,l)) < c ∧ c < f (Φ (θ,r))) →
      ∃ C : NormalEndChart g f, C.start < c ∧
        ∀ θ : S, ∃ t ∈ Ioo l r, C.chart (c • (θ : Euc 4)) = Φ (θ,t) := by
  obtain ⟨K,hK,hKR⟩ := mem_cocompact.mp (hsc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  obtain ⟨B,hB⟩ := hK.bddAbove_image f.contMDiff.continuous.continuousOn
  let a := max B 1 + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_right B 1]
  have hR (x : M) (hx : a < f x) : metricScalarAt g x ≤ 1/2 := by
    apply le_of_lt
    apply hKR
    intro hxK
    have hb := hB (mem_image_of_mem (f : M → ℝ) hxK)
    dsimp [a] at hx
    linarith [le_max_left B 1]
  have hgrad (x : M) (hx : a < f x) : 1 / 2 ≤ normGradSqFun g f x := by
    linarith [hR x hx,hham x]
  have hlev := eventually_isPreconnected_level_of_connected_at_infinity
    g hg f f.contMDiff hf hgrad hone
  filter_upwards [hlev,eventually_gt_atTop a] with c hcon hac
  intro Φ l r hlr hΦ haxis hends
  obtain ⟨ι,hι,hrange,hmark⟩ := exists_sphericalLevel_of_transverse_neck
    Φ f hlr hΦ haxis hends hcon
  obtain ⟨C,hC,hinit⟩ := exists_of_sphericalLevel hg hham ha hac hR ι hι hrange
  refine ⟨C,hC ▸ hac,fun θ => ?_⟩
  obtain ⟨t,ht,he⟩ := hmark θ
  exact ⟨t,ht,(hinit θ).trans he⟩

end BryantBlueprint.NormalEndChart
