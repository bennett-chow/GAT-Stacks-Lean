/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryOrbifoldGibbs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SingularOrbifoldTimeBand
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRegularSource

/-! # A steady orbifold singularity model with an unquotiented round tangent is smooth

The cylinder's Nash entropy exceeds the short-time entropy allowed by any nontrivial
local group. Both estimates below evaluate the same marked transition probability
and the same intrinsic orbifold volume on the same ball at one common earlier time.
-/
noncomputable section
open Set Filter Metric MeasureTheory Real Bamler Manifold DifferentialGeometry
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped Topology Manifold ENNReal NNReal
universe u
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A single metric tangent with round unquotiented three-sphere slices forces every
local isotropy group in the original complete steady orbifold to be trivial. -/
theorem CylindricalModel.all_regular_of_round_tangent (H : CylindricalModel g f) (x : X) :
    A.Regular x := by
  by_contra hx
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : IsLocallyFiniteMeasure g.volume := g.hasVolume_volume.locallyFinite
  obtain ⟨P,⟨S,hB⟩,⟨t₀,p₀,Q,hQ,hround⟩,hdom,e,he⟩ := H.limits
  have hcut (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
      ∃ φ : X → ℝ, SmoothOnLifts A φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ Function.support φ ⊆ U ∧ ∀ y, φ y ∈ Icc 0 1 := by
    obtain ⟨φ,hcomp,hone,hsup,h01⟩ := A.exists_smooth_cutoff hK hU hKU
    exact ⟨φ,φ.smooth_lift,φ.continuous,hcomp,hone,subset_closure.trans hsup,h01⟩
  obtain ⟨t,p,l,hl,_,hc⟩ := hB.2
  let := hl
  let b : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  obtain ⟨R,_,c,hc₀,u,v,_,huv,hvb,htest⟩ :=
    H.singular_window_time_band he g.hasVolume_volume x hx b
  have hlow := ae_round_floor_le_orbifold_window g hB hdom he hcut hc hQ hround b x huv.le hvb
  obtain ⟨s,hs,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := volume) (s := Ioo u v) (by simp [Real.volume_Ioo,huv])
    (ae_restrict_of_ae hlow)
  let st : Iio (b : ℝ) := ⟨s,hs.2.trans hvb⟩
  let Ω := (backwardProbabilityIn e b x st : Measure X)
  let h (y : X) := (dist y x)^2 / (4*((b : ℝ)-s))
  have hh : Continuous h := ((continuous_id.dist continuous_const).pow 2).div_const _
  have hband : s ∈ Icc u v := ⟨hs.1.le,hs.2.le⟩
  obtain ⟨hm,hZ,hgap⟩ := htest st hband
  have hI : IntegrableOn h (ball x R) Ω :=
    (hh.continuousOn.integrableOn_compact
      (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hExp : IntegrableOn (fun y => exp (-h y)) (ball x R) g.volume :=
    ((continuous_exp.comp hh.neg).continuousOn.integrableOn_compact
      (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  exact hgap.not_ge (hgood hband (ball x R) measurableSet_ball h hh.measurable hm
    (fun y _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_pos.mpr st.2).le))
    hI hExp c hc₀ hZ)

end BryantOrbifold
