import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Compatibility
import RicciFlow.CheegerNaber2015.FourManifold.FixedRound.Parameters

/-! A single compatible angular parameterization of the entire punctured marked four-ball. -/
noncomputable section
open Set Manifold Metric Filter Function TopologicalSpace Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y} {a c : ℝ}

/-- A buffered interior shell around one prescribed radius and radius one. -/
private structure BufferedInterval (r : ℝ) where
  lower : ℝ
  upper : ℝ
  pos : 0 < lower
  inner : lower < 1
  outer : 1 < upper
  bound : upper < 4
  point : r ∈ Ioo lower upper

private def bufferedInterval (r : radialInterval 0 4) : BufferedInterval r.val :=
  let a := min (1 / 2 : ℝ) (r.val / 2)
  let c := (max 1 r.val + 4) / 2
  have h : 0 < r.val ∧ r.val < 4 := r.property
  have hmax : max 1 r.val < 4 := max_lt (by norm_num) h.2
  ⟨a,c,lt_min (by norm_num) (half_pos h.1),(min_le_left ..).trans_lt (by norm_num),
    by dsimp [c]; linarith [le_max_left (1 : ℝ) r.val],
    by dsimp [c]; linarith,
    (min_le_right ..).trans_lt (half_lt_self h.1),by dsimp [c]; linarith [le_max_right 1 r.val]⟩

namespace RoundRadialModel
variable (M : RoundRadialModel b)
local notation "P" => radialInterval 0 4 × M.quotient.Q

private def pickDilation (r : radialInterval 0 4) :=
  let B := bufferedInterval r
  (M.region.nonempty_radialDilation (sq_pos_of_pos B.pos)
    (show B.upper ^ 2 < 16 by nlinarith [B.bound,B.outer])).some

/-- The same quotient gives one canonically coherent positive-radius map, encompassing all
inner radii simultaneously. Different complete radial cutoffs agree by ODE uniqueness. -/
def fullParameters (p : P) : puncturedFourBall b :=
  M.parameters (M.pickDilation p.1) (⟨p.1.val,p.1.property.1⟩,p.2)

/-- On every buffered shell this single map is the genuine smooth local parameterization. -/
theorem fullParameters_eq (D : RadialDilation M.region (a ^ 2) (c ^ 2))
    (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) (p : P) (hp : p.1.val ∈ Ioo a c) :
    M.fullParameters p = M.parameters D (⟨p.1.val,p.1.property.1⟩,p.2) := by
  let := M.region.linkAtlas
  let B := bufferedInterval p.1
  exact (M.pickDilation p.1).flow_log_eq D B.pos ha B.inner B.outer ha₁ hc₁ B.point hp
    (M.angular.symm p.2)

/-- Positive radial parameters measure the original metric distance to the mark exactly. -/
theorem radius_fullParameters (p : P) : markedRadius b (M.fullParameters p) = p.1.val :=
  let B := bufferedInterval p.1
  M.radius_parameters (M.pickDilation p.1) B.pos B.inner B.outer
    ⟨p.1.val,p.1.property.1⟩ B.point p.2

theorem continuous_fullParameters : Continuous M.fullParameters := by
  let := M.region.atlas
  apply continuous_iff_continuousAt.mpr
  intro p
  let B := bufferedInterval p.1
  let D := M.pickDilation p.1
  let j (z : P) : positiveRadius × M.quotient.Q := (⟨z.1.val,z.1.property.1⟩,z.2)
  have hj : Continuous j := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    continuous_snd
  apply ((M.smooth_parameters D).continuous.comp hj).continuousAt.congr_of_eventuallyEq
  have hmem : ∀ᶠ z : P in 𝓝 p, z.1.val ∈ Ioo B.lower B.upper :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds B.point)
  filter_upwards [hmem] with z hz
  exact M.fullParameters_eq D B.pos B.inner B.outer z hz

/-- Every positive marked point has exactly one radius and one point of the classified link. -/
theorem bijective_fullParameters : Bijective M.fullParameters := by
  let := M.region.atlas
  constructor
  · rintro ⟨r,z⟩ ⟨s,w⟩ he
    have h := congrArg (markedRadius b) he
    rw [M.radius_fullParameters,M.radius_fullParameters] at h
    obtain rfl : r = s := Subtype.ext h
    let B := bufferedInterval r
    let D := M.pickDilation r
    let e := M.shellParameters D B.pos B.inner B.outer
    let s : radialInterval B.lower B.upper := ⟨r.val,B.point⟩
    have hh : e (s,z) = e (s,w) := Subtype.ext he
    have hw : z = w := congrArg Prod.snd (e.injective hh)
    exact Prod.ext rfl hw
  · intro x
    let r : radialInterval 0 4 := ⟨markedRadius b x,x.property⟩
    let B := bufferedInterval r
    let D := M.pickDilation r
    let e := M.shellParameters D B.pos B.inner B.outer
    let y : radialShell b B.lower B.upper := ⟨x,B.point⟩
    obtain ⟨⟨s,w⟩,hw⟩ := e.surjective y
    let q : positiveRadius := ⟨s.val,B.pos.trans s.property.1⟩
    have hx : M.parameters D (q,w) = x :=
      (M.shellParameters_apply D B.pos B.inner B.outer s w).symm.trans (congrArg Subtype.val hw)
    have hr : s.val = r.val :=
      (M.radius_parameters D B.pos B.inner B.outer q s.property w).symm.trans
        (congrArg (markedRadius b) hx)
    refine ⟨(r,w),?_⟩
    have hq : (⟨r.val,r.property.1⟩ : positiveRadius) = q := Subtype.ext hr.symm
    change M.parameters D (⟨r.val,r.property.1⟩,w) = x
    rw [hq]
    exact hx

/-- Positive polar coordinates for the original marked limit region, with its metric topology. -/
def fullPolarHomeomorph : P ≃ₜ puncturedFourBall b := by
  let := M.quotient.proj_surjective.compactSpace M.quotient.proj_smooth.continuous
  let r (x : puncturedFourBall b) : radialInterval 0 4 := ⟨markedRadius b x,x.property⟩
  have hr : Continuous r := (continuous_subtype_val.dist continuous_const).subtype_mk _
  have hf := M.continuous_fullParameters
  have hproper : IsProperMap M.fullParameters := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf,fun K hK => ?_⟩
    apply ((hK.image hr).prod (isCompact_univ (X := M.quotient.Q))).of_isClosed_subset
      (hK.isClosed.preimage hf)
    intro p hp
    exact ⟨⟨_,hp,Subtype.ext (M.radius_fullParameters p)⟩,trivial⟩
  exact (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hf,hproper.isClosedMap,M.bijective_fullParameters⟩).homeomorph _

theorem fullPolarHomeomorph_apply (p : P) : M.fullPolarHomeomorph p = M.fullParameters p := rfl

end RoundRadialModel
end DifferentialGeometry.FourManifold
