/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.LocalQuotient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.FrozenChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.UniformChord

/-! # Isolated singular points cannot be midpoints of minimizing orbifold segments

The finite orbit of a tangent vector has average zero at a singular center.
Its shortest chord to another unit orbit is therefore at most `√2`. A small
chart compares actual distances with tangent chord lengths to any prescribed
relative accuracy. This gives strict shortening in the genuine orbifold metric.
Compare Borzellino and Zhu, *The splitting theorem for orbifolds*, Proposition 7.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Atlas X} (g : RiemannianMetric A)

omit [T2Space X] in
private theorem centerNorm_neg (p : X) (u : V) : g.centerNorm p (-u) = g.centerNorm p u := by
  let Q : V →L[ℝ] V →L[ℝ] ℝ := (g.lift p).inner (A.chart p).origin
  change Real.sqrt (Q (-u) (-u)) = Real.sqrt (Q u u)
  simp

/-- Nearby points at the same positive distance from an isolated singular point
are joined by a shortcut strictly shorter than the path through that point. -/
theorem exists_nhds_strict_shortcut (p : X) (hp : ¬ A.Regular p) :
    ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W, ∀ s : ℝ, 0 < s →
      g.lengthEDist p x = ENNReal.ofReal s → g.lengthEDist p y = ENNReal.ofReal s →
      g.lengthEDist x y < ENNReal.ofReal (2 * s) := by
  let c := A.chart p
  let o := c.origin
  let k : ℝ := 11/10
  have hk : 1 < k := by norm_num [k]
  let : Finite c.group := c.finite
  obtain ⟨U,hU,hq⟩ := g.exists_chartEDist_quotient_nhds p
  obtain ⟨V,hV,hfr⟩ := g.exists_chartEDist_centerNorm_nhds p hk
  let N := U ∩ V ∩ ⋂ a : c.group, (c.move a.val) ⁻¹' V
  have ho (a : c.group) : c.move a.val o = o := Subtype.ext (map_zero a.val)
  have hN : N ∈ 𝓝 o := inter_mem (inter_mem hU hV) (iInter_mem.mpr fun a => by
    apply (c.move_smooth a.val).continuous.continuousAt
    rwa [ho])
  have hproj : c.project '' N ∈ 𝓝 p := by
    rw [← A.center p]
    exact c.open_project.image_mem_nhds hN
  have horig (u : c.Domain) (hu : u ∈ N) : g.lengthEDist p (c.project u) = g.chartEDist p o u := by
    have h := hq o (mem_of_mem_nhds hU) u hu.1.1
    change g.lengthEDist (c.project o) (c.project u) = ⨅ a : c.group,
      g.chartEDist p (c.move a.val o) u at h
    simpa only [ho,show c.project o = p from A.center p,iInf_const] using h
  have hbound (u : c.Domain) (hu : u ∈ N) (s : ℝ) (hs : 0 < s)
      (heq : g.lengthEDist p (c.project u) = ENNReal.ofReal s) : g.centerNorm p u.val ≤ k * s := by
    have h := (hfr o (mem_of_mem_nhds hV) u hu.1.2).2
    change ENNReal.ofReal (g.centerNorm p (0 - u.val)) ≤ _ at h
    rw [zero_sub,centerNorm_neg,← horig u hu,heq,
      ← ENNReal.ofReal_mul (zero_le_one.trans hk.le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hk.le) hs.le)).mp h
  refine ⟨c.project '' N,hproj,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ s hs hxS hyS
  obtain ⟨a,ha⟩ := g.exists_orbit_chord_sq_le_add p hp x.val y.val
  let z := c.move a.val x
  have hz : z ∈ V := mem_iInter.mp hx.2 a
  have hxy := ((g.lengthEDist_le_chartEDist p z y).trans (hfr z hz y hy.1.2).1)
  change g.lengthEDist (c.project (c.move a.val x)) (c.project y) ≤ _ at hxy
  rw [c.project_move,← ENNReal.ofReal_mul (zero_le_one.trans hk.le)] at hxy
  apply hxy.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * s)).mpr
  have h₁ := hbound x hx s hs hxS
  have h₂ := hbound y hy s hs hyS
  have hch : (g.centerNorm p (z.val - y.val)) ^ 2 ≤
      (g.centerNorm p x.val)^2 + (g.centerNorm p y.val)^2 := by
    simp only [centerNorm_sq]
    exact ha
  have h₃ := sq_le_sq' (by linarith [show 0 ≤ g.centerNorm p x.val from Real.sqrt_nonneg _]) h₁
  have h₄ := sq_le_sq' (by linarith [show 0 ≤ g.centerNorm p y.val from Real.sqrt_nonneg _]) h₂
  by_contra! hcontra
  have hsquare := sq_le_sq' (a := 2*s) (b := k * g.centerNorm p (z.val-y.val))
    (by linarith) hcontra
  dsimp only [k] at *
  nlinarith [sq_pos_of_pos hs]

/-- Every interior point of an interval parametrized by orbifold arclength and
minimizing distance is regular. The endpoints may be singular. -/
theorem regular_of_minimizing_interval {a b : ℝ} {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc a b)) (hd : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      g.lengthEDist (γ u) (γ v) = ENNReal.ofReal |u - v|) {t : ℝ} (ht : t ∈ Ioo a b) :
    A.Regular (γ t) := by
  by_contra hs
  obtain ⟨W,hW,hshort⟩ := g.exists_nhds_strict_shortcut _ hs
  have hnb := (hγ.continuousAt (Icc_mem_nhds ht.1 ht.2)) hW
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnb
  let s := min r (min (t-a) (b-t)) / 2
  have hmin : 0 < min r (min (t-a) (b-t)) := lt_min hr (lt_min (by linarith [ht.1])
    (by linarith [ht.2]))
  have hspos : 0 < s := half_pos hmin
  have hslt : s < min r (min (t-a) (b-t)) := half_lt_self hmin
  have hsr := hslt.trans_le (min_le_left ..)
  have hsa := hslt.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hsb := hslt.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hl : t-s ∈ Icc a b := ⟨by linarith,by linarith [ht.2]⟩
  have hu : t+s ∈ Icc a b := ⟨by linarith [ht.1],by linarith⟩
  have h1 := hd t (Ioo_subset_Icc_self ht) (t-s) hl
  have h2 := hd t (Ioo_subset_Icc_self ht) (t+s) hu
  rw [sub_sub_cancel,abs_of_pos hspos] at h1
  rw [show t-(t+s) = -s by ring,abs_neg,abs_of_pos hspos] at h2
  have hshort' := hshort (γ (t-s)) (hball (by
    change |t-s-t| < r
    simpa only [show t-s-t = -s by ring,abs_neg,abs_of_pos hspos] using hsr))
    (γ (t+s)) (hball (by
      change |t+s-t| < r
      simpa only [add_sub_cancel_left,abs_of_pos hspos] using hsr)) s hspos h1 h2
  have h3 := hd (t-s) hl (t+s) hu
  rw [show (t-s)-(t+s) = -(2*s) by ring,abs_neg,abs_of_pos (by positivity)] at h3
  exact (not_lt_of_ge h3.ge) hshort'

end BryantOrbifold.RiemannianMetric
