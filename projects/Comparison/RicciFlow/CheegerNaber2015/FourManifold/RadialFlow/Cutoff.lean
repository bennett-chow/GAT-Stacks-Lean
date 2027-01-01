import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.Glue
import RicciFlow.Geometry.Operator.LocalGradientCutoff

/-! A compactly supported radial gradient field equal to the true dilation field on a shell. -/
noncomputable section
open Bundle Set Manifold TopologicalSpace Metric Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]

/-- Squared ambient radius is proper over compact subsets of the interior radial range. -/
theorem isCompact_preimage_radialPotential (b : Y) {K : Set ℝ} (hK : IsCompact K)
    (hK' : K ⊆ Ioo 0 16) : IsCompact (radialPotential b ⁻¹' K) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  let f := fun y : Y => dist y b ^ 2
  have he : Subtype.val '' (radialPotential b ⁻¹' K) = f ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      have h := hK' hy
      change 0 < dist y b ^ 2 ∧ dist y b ^ 2 < 16 at h
      have hpos : 0 < dist y b := (sq_pos_iff.mp h.1).lt_of_le' dist_nonneg
      have hlt : dist y b < 4 := by nlinarith
      exact ⟨⟨y,hpos,hlt⟩,hy,rfl⟩
  rw [he]
  refine (isCompact_closedBall b 4).of_isClosed_subset
    (hK.isClosed.preimage ((continuous_id.dist continuous_const).pow 2)) ?_
  intro y hy
  have h := (hK' hy).2
  change dist y b ^ 2 < 16 at h
  change dist y b ≤ 4
  nlinarith

/-- A complete smooth cutoff of the half-gradient. The multiplier depends only on actual
squared radius, so its flow can be compared with the scalar exponential ODE. -/
theorem SmoothRadialRegion.exists_radial_cutoff {b : Y} (S : SmoothRadialRegion b)
    {a c : ℝ} (ha : 0 < a) (hc : c < 16) :
    letI := S.atlas
    letI := S.manifold
    ∃ (β : ℝ → ℝ) (X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : puncturedFourBall b → Type _)⟯),
      ContDiff ℝ ∞ β ∧ β =ᶠ[𝓝ˢ (Icc a c)] 1 ∧ HasCompactSupport (X : ∀ x, TangentSpace _ x) ∧
      (∀ x, X x = (β (radialPotential b x) / 2) • gradFun S.metric (radialPotential b) x) ∧
      ∀ x, ∃ γ : ℝ → puncturedFourBall b, γ 0 = x ∧ IsMIntegralCurve γ X := by
  let := S.atlas
  let := S.manifold
  let f := radialPotential b
  obtain ⟨β,hβ,hcβ,hsub,_,hone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := 𝓘(ℝ))
      (K := Icc a c) isCompact_Icc isOpen_Ioo
    (show Icc a c ⊆ Ioo 0 16 from fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hc⟩)
  let w := fun x => β (f x) / 2
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w := (hβ.comp S.smooth).div_const 2
  let X : Cₛ^∞⟮𝓡 4; E, (TangentSpace (𝓡 4) : puncturedFourBall b → Type _)⟯ :=
    ⟨fun x => w x • gradFun S.metric f x,
      hw.smul_section (gradFun_contMDiff_total S.metric S.smooth)⟩
  have hpre := isCompact_preimage_radialPotential b hcβ hsub
  have hX : HasCompactSupport (X : ∀ x, TangentSpace _ x) := by
    refine hpre.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hpre.isClosed)
    intro x hx
    by_contra hn
    have hb0 : β (f x) = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hx
    change (β (f x) / 2) • gradFun S.metric f x = 0
    simp [hb0]
  exact ⟨β,X,contMDiff_iff_contDiff.mp hβ,hone,hX,fun _ => rfl,
    Analysis.ODE.exists_globalIntegralCurve_of_compactSupport X X.contMDiff hX⟩

end DifferentialGeometry.FourManifold
