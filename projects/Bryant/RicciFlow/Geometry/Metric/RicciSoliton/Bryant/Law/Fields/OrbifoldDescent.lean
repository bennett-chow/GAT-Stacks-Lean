/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularProjectGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FieldRestriction
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

/-! # Compatibility of the harmonic extensions on arbitrary orbifold chart changes -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

/-- The punctured four-ball is dense in the chart domain, including its center. -/
theorem Chart.dense_off_origin (c : Chart X) : Dense ({c.origin}ᶜ : Set c.Domain) := by
  have h := (dense_compl_singleton (0 : V)).preimage
    (ballOpen c.radius).isOpen.isOpenMap_subtype_val
  apply h.mono
  intro x hx he
  have hx' : x.val ≠ 0 := hx
  exact hx' (congrArg Subtype.val (show x = c.origin from he))

/-- A smooth extension agreeing off the center already realizes the raw
pullback at every regular lift, including a regular center. -/
theorem Atlas.chart_field_agrees (p : X) (W : RV)
    (S : Cₛ^∞⟮model; V, (TangentSpace model : (A.chart p).Domain → Type _)⟯)
    (hS : ∀ z ≠ (A.chart p).origin, S z = A.rawChartField p W z) (z : A.regularSheet p) :
    S z.val = A.rawChartField p W z.val := by
  let R := A.regularSheet p
  let T := restrictOpenTangentSection R S
  let P := pullTangent (A.sheetMap p) (A.sheetMap_local p) W
  have hd := (A.chart p).dense_off_origin.preimage R.isOpen.isOpenMap_subtype_val
  have H := Continuous.ext_on hd T.contMDiff.continuous P.contMDiff.continuous (by
    intro y hy
    apply congrArg (TotalSpace.mk y)
    exact (restrictOpenTangentSection_apply R S y).trans
      ((hS y.val hy).trans (A.rawChartField_sheet p W y)))
  have HE := congrArg (fun a : TangentBundle model R => (a.2 : V)) (congrFun H z)
  exact (restrictOpenTangentSection_apply R S z).symm.trans
    (HE.trans (A.rawChartField_sheet p W z).symm)

/-- Every choice of smooth chart extensions of one regular tangent field
satisfies the full orbifold transition law, including isotropy at the center. -/
theorem Atlas.chart_field_natural (W : RV)
    (S : ∀ p : X, Cₛ^∞⟮model; V, (TangentSpace model : (A.chart p).Domain → Type _)⟯)
    (hS : ∀ p (z : A.regularSheet p), S p z.val = A.rawChartField p W z.val)
    (p q : X) (u v) (T : Change (A.chart p) (A.chart q) u v)
    (z : (A.chart p).Domain) (hz : z ∈ T.lift.source) :
    mfderiv model model T.lift z (S p z) = S q (T.lift z) := by
  let D : TopologicalSpace.Opens (A.chart p).Domain := ⟨T.lift.source, T.lift.open_source⟩
  let J : D → (A.chart q).Domain := T.lift ∘ Subtype.val
  have hJ : IsLocalDiffeomorph model model ∞ J := isLocalDiffeomorph_restrict_open D
    (fun y => T.lift.isLocalDiffeomorphAt model model ∞ y.property)
  let B := restrictOpenTangentSection D (S p)
  let L := tangentMap model model J ∘ (fun y => TotalSpace.mk' V y (B y))
  let R := (fun w => TotalSpace.mk' V w (S q w)) ∘ J
  have hL : Continuous L :=
    (hJ.contMDiff.continuous_tangentMap (by simp)).comp B.contMDiff.continuous
  have hR : Continuous R := (S q).contMDiff.continuous.comp hJ.contMDiff.continuous
  have hd := (A.chart p).dense_off_origin.preimage D.isOpen.isOpenMap_subtype_val
  have hJv (y : D) (a : V) : mfderiv model model J y a = mfderiv model model T.lift y.val a :=
    (mfderiv_comp_apply y (T.lift.mdifferentiableAt (by simp) y.property)
      ((isLocalDiffeomorph_subtype_val (I := model) D y).mdifferentiableAt (by simp)) a).trans
      (congrArg (mfderiv model model T.lift y.val) (mfderiv_subtype_val_apply D y a))
  have H := Continuous.ext_on hd hL hR (by
    intro y hy
    have hr := A.regular_off_center p y.val (fun h => hy (Subtype.ext h))
    have hr' : A.Regular ((A.chart q).project (J y)) := T.over_base y.val y.property ▸ hr
    apply congrArg (TotalSpace.mk (J y))
    change mfderiv model model J y (B y) = S q (J y)
    refine (hJv y (B y)).trans ((congrArg (mfderiv model model T.lift y.val)
      (restrictOpenTangentSection_apply D (S p) y)).trans ?_)
    exact (congrArg (mfderiv model model T.lift y.val) (hS p ⟨y.val, hr⟩)).trans
      ((A.rawChartField_change p q u v T y.val y.property hr W).trans (hS q ⟨J y, hr'⟩).symm))
  let y : D := ⟨z, hz⟩
  have HE := congrArg (fun a : TangentBundle model (A.chart q).Domain => (a.2 : V)) (congrFun H y)
  change mfderiv model model J y (B y) = S q (T.lift z) at HE
  exact (congrArg (mfderiv model model T.lift z)
    (restrictOpenTangentSection_apply D (S p) y).symm).trans
    ((hJv y (B y)).symm.trans HE)

variable [T3Space X] [SecondCountableTopology X] {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A harmonic field on the regular locus with a locally bounded pullback at
every chart center extends to a genuine harmonic orbifold vector field. -/
theorem SolitonEquations.exists_harmonic_orbifold_field (hs : SolitonEquations g f) (W : RV)
    (hW : ∀ y, weightedVectorLaplacian g.regularMetric (-f.regularPotential) W y = 0)
    (hb : ∀ p, ¬A.Regular p → ∃ K : ℝ, ∀ᶠ z in 𝓝 (A.chart p).origin,
      √((g.lift p).inner z (A.rawChartField p W z) (A.rawChartField p W z)) ≤ K) :
    ∃ Z : VectorField A,
      (∀ p z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) (Z.lift p) z = 0) ∧
      ∀ p (z : A.regularSheet p), Z.lift p z.val = A.rawChartField p W z.val := by
  have bound (p : X) : ∃ K : ℝ, ∀ᶠ z in 𝓝 (A.chart p).origin,
      √((g.lift p).inner z (A.rawChartField p W z) (A.rawChartField p W z)) ≤ K := by
    by_cases hr : A.Regular p
    · let o := (A.chart p).origin
      have hh : o ∈ A.regularSheet p := by change A.Regular ((A.chart p).project o); rwa [A.center]
      obtain ⟨S, hS, -⟩ := A.rawChartField_harmonic_germ g f W hW p ⟨o, hh⟩
      let n := fun z => √((g.lift p).inner z (S z) (S z))
      have hn : Continuous n := (vectorPairing (g.lift p) S S).contMDiff.continuous.sqrt
      refine ⟨n o + 1, ?_⟩
      filter_upwards [hS, hn.continuousAt.eventually_lt continuousAt_const (lt_add_one (n o))]
        with z hz hnz
      rw [hz]
      exact hnz.le
    · exact hb p hr
  choose K hK using bound
  choose S hS hA using fun p => hs.exists_chart_harmonic_lift g f W hW p (hK p)
  have he (p : X) := A.chart_field_agrees p W (S p) (hA p)
  exact ⟨⟨S, A.chart_field_natural W S he⟩, hS, he⟩

end BryantOrbifold
