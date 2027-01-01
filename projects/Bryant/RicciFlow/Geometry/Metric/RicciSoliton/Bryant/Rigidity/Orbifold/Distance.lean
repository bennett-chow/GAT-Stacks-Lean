/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LengthVolume
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Orbifold length distance and comparison under a uniform tensor bound -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

namespace RiemannianMetric

theorem chartEDist_eq (g : RiemannianMetric A) (p : X) (u v : (A.chart p).Domain) :
    g.chartEDist p u v = riemannianEDistOf (g.lift p) u v := rfl

/-- Concatenate two chains with the same projected junction. -/
theorem ChainCost.append {g : RiemannianMetric A} {x y z : X} {L K : ℝ≥0∞}
    (hxy : g.ChainCost x y L) (hyz : g.ChainCost y z K) : g.ChainCost x z (L + K) := by
  induction hxy with
  | refl p => simpa only [zero_add] using hyz
  | prepend p u v tail ih =>
    simpa only [add_assoc] using ChainCost.prepend p u v (ih hyz)

/-- Reverse each lifted segment and reverse the order of the chain. -/
theorem ChainCost.reverse {g : RiemannianMetric A} {x y : X} {L : ℝ≥0∞}
    (h : g.ChainCost x y L) : g.ChainCost y x L := by
  induction h with
  | refl => exact .refl _
  | prepend p u v tail ih =>
    have hseg := ChainCost.prepend (g := g) p v u (.refl _)
    rw [add_zero, chartEDist_eq, riemannianEDistOf_comm] at hseg
    have h := ih.append hseg
    rwa [add_comm] at h

theorem lengthEDist_comm (g : RiemannianMetric A) (x y : X) :
    g.lengthEDist x y = g.lengthEDist y x := by
  unfold lengthEDist
  congr 1
  ext
  exact ⟨ChainCost.reverse, ChainCost.reverse⟩

theorem lengthEDist_triangle (g : RiemannianMetric A) (x y z : X) :
    g.lengthEDist x z ≤ g.lengthEDist x y + g.lengthEDist y z := by
  apply le_of_forall_gt
  intro r hr
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_add_lt_of_add_lt hr
  obtain ⟨u, hu, hua⟩ := sInf_lt_iff.mp ha
  obtain ⟨v, hv, hvb⟩ := sInf_lt_iff.mp hb
  exact (sInf_le (ChainCost.append hu hv)).trans_lt ((add_le_add hua.le hvb.le).trans_lt hab)

/-- Each small length ball is an original neighborhood: use one lifted chart at
its center and the openness of the orbifold projection. -/
theorem lengthEDist_lt_mem_nhds (g : RiemannianMetric A) (x : X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    {y | g.lengthEDist x y < ε} ∈ 𝓝 x := by
  let p := (A.chart x).origin
  have h := (Riemannian.continuous_riemannianEDist (g.lift x) p).continuousAt (x := p)
  have hlt : ∀ᶠ z in 𝓝 p, riemannianEDistOf (g.lift x) p z < ε :=
    h.eventually_lt_const (by
      change riemannianEDistOf (g.lift x) p p < ε
      rwa [riemannianEDistOf_self])
  have hh := ((A.chart x).eventually_project_iff p (fun y => g.lengthEDist x y < ε)).mpr
    (hlt.mono fun z hz => by
      have hle := g.lengthEDist_le_chartEDist x p z
      rw [show (A.chart x).project p = x from A.center x] at hle
      exact hle.trans_lt hz)
  rwa [show (A.chart x).project p = x from A.center x] at hh

/-- A global comparison of smooth positive quadratic forms descends to the same
comparison of the intrinsic distances, using each segment of every candidate chain. -/
theorem lengthEDist_le_of_quad (g h : RiemannianMetric A) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ p (z : (A.chart p).Domain) (v : TangentSpace model z),
      (g.lift p).inner z v v ≤ c * (h.lift p).inner z v v) (x y : X) :
    g.lengthEDist x y ≤ ENNReal.ofReal (Real.sqrt c) * h.lengthEDist x y := by
  let a := ENNReal.ofReal (Real.sqrt c)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  have hseg (p : X) (u v : (A.chart p).Domain) : g.chartEDist p u v ≤ a * h.chartEDist p u v :=
    edistOf_le_of_quad (h.lift p) (g.lift p) hc (hquad p) u v
  have hbound {P Q : X} {L : ℝ≥0∞} (hL : h.ChainCost P Q L) : g.lengthEDist P Q ≤ a * L := by
    induction hL with
    | refl p => simp [lengthEDist_self]
    | prepend p u v tail ih =>
      rw [mul_add]
      exact (g.lengthEDist_triangle _ _ _).trans
        (add_le_add ((g.lengthEDist_le_chartEDist p u v).trans (hseg p u v)) ih)
  change g.lengthEDist x y ≤ a * sInf {L | h.ChainCost x y L}
  rw [sInf_eq_iInf, ENNReal.mul_iInf_of_ne ha ENNReal.ofReal_ne_top]
  refine le_iInf fun L => ?_
  rw [ENNReal.mul_iInf_of_ne ha ENNReal.ofReal_ne_top]
  exact le_iInf fun hL => hbound hL

end RiemannianMetric
end BryantOrbifold
