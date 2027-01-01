/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfDilationSplit

/-! # Box 2.18, (Co-2): the sphere cosine law gives a metric cone (proved)

Children (Co-2a) `ConeSphereAngleTriangleStatement` and (Co-2b)
`ConeOfSphereCosineLawAngleStatement` of `Box218ConeOfDilationSplit.lean` (Bamler III,
arXiv:2009.03243v2, l.770), both generic metric geometry.

* (Co-2a) `coneSphereAngleTriangle`: planar trigonometry. With `2p = θ(y, w)`, `2q = θ(w, z)`,
  `p + q < π / 2` and `t = cos (p + q) / cos (p - q)`, the cosine law gives
  `d(y, δ_t w) cos (p - q) = sin 2p` and `d(δ_t w, z) cos (p - q) = sin 2q`, so the triangle
  inequality in `X` gives `d(y, z) ≤ 2 sin (p + q)`, i.e. `cos θ(y, z) ≥ cos (2p + 2q)`.
* (Co-2b) `coneOfSphereCosineLawAngle`: the angle metric on `ConeLinkPoint x₀` (the unit sphere)
  and the isometry `x ↦ (d(x₀, x), δ_{1/d(x₀, x)} x)` onto `EuclideanCone`, with inverse
  `(r, u) ↦ δ_r u`; distances by `d(δ_r u, δ_s v)² = (r - s)² + r s d(u, v)²`
  (`IsConeDilationFamily.dist_sq_of_cosineLaw`).

Consequences: (Co-2) `coneOfSphereCosineLaw` hypothesis-free, and (R6b) over (Co-3a) alone
(`box218ConeOfDilation_of_regularCosineLaw`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric

namespace RicciFlow.Bamler.Structure

/-! ## (Co-2a) The angle triangle inequality -/

/-- Two points on the unit sphere about `x₀` are at distance at most `2`. -/
theorem dist_le_two_of_unitSphere {X : Type} [MetricSpace X] {x₀ u v : X}
    (hu : dist x₀ u = 1) (hv : dist x₀ v = 1) : dist u v ≤ 2 := by
  have := dist_triangle u x₀ v
  rw [dist_comm u x₀, hu, hv] at this
  linarith

/-- On the unit sphere, `cos (arccos (1 - d(u, v)² / 2)) = 1 - d(u, v)² / 2`. -/
theorem cos_arccos_unitSphere {X : Type} [MetricSpace X] {x₀ u v : X}
    (hu : dist x₀ u = 1) (hv : dist x₀ v = 1) :
    Real.cos (Real.arccos (1 - dist u v ^ 2 / 2)) = 1 - dist u v ^ 2 / 2 := by
  have h2 := dist_le_two_of_unitSphere hu hv
  have h0 := dist_nonneg (x := u) (y := v)
  exact Real.cos_arccos (by nlinarith) (by nlinarith)

/-- Planar identity: `cos²(p - q) + cos²(p + q) - 2 cos (p + q) cos (p - q) cos 2p = sin² 2p`. -/
theorem cos_sub_sq_add_cos_add_sq (p q : ℝ) :
    Real.cos (p - q) ^ 2 + Real.cos (p + q) ^ 2 -
        2 * Real.cos (p + q) * Real.cos (p - q) * Real.cos (2 * p) =
      Real.sin (2 * p) ^ 2 := by
  have hS := Real.sin_sq_add_cos_sq p
  have hT := Real.sin_sq_add_cos_sq q
  rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (-4 * Real.cos p ^ 2 * Real.cos q ^ 2) * hS +
    (4 * Real.cos p ^ 2 * Real.sin p ^ 2) * hT

/-- The chord through the comparison point: if `u ≥ 0`, `u² = 1 + t² - 2 t cos 2p`,
`t cos (p - q) = cos (p + q)`, `cos (p - q) > 0` and `0 ≤ 2p ≤ π`, then
`u cos (p - q) = sin 2p`. -/
theorem chord_mul_cos_sub_eq {p q t u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ^ 2 = 1 + t ^ 2 - 2 * t * Real.cos (2 * p))
    (htk : t * Real.cos (p - q) = Real.cos (p + q)) (hk : 0 < Real.cos (p - q))
    (hp0 : 0 ≤ p) (hpπ : 2 * p ≤ Real.pi) :
    u * Real.cos (p - q) = Real.sin (2 * p) := by
  have hid := cos_sub_sq_add_cos_add_sq p q
  have hsq : (u * Real.cos (p - q)) ^ 2 = Real.sin (2 * p) ^ 2 := by
    linear_combination Real.cos (p - q) ^ 2 * hu +
      (t * Real.cos (p - q) + Real.cos (p + q) - 2 * Real.cos (p - q) * Real.cos (2 * p)) * htk +
      hid
  have h1 : 0 ≤ Real.sin (2 * p) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpπ
  exact (pow_left_inj₀ (mul_nonneg hu0 hk.le) h1 two_ne_zero).mp hsq

/-- **(Co-2a) proved**: the angle metric `arccos (1 - d² / 2)` on the unit sphere satisfies the
triangle inequality, given the sphere cosine law. -/
theorem coneSphereAngleTriangle : ConeSphereAngleTriangleStatement := by
  intro X _ R ι x₀ δ _ hcl y w z hy hw hz
  obtain ⟨p, hp⟩ : ∃ p, 2 * p = Real.arccos (1 - dist y w ^ 2 / 2) := ⟨_ / 2, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 * q = Real.arccos (1 - dist w z ^ 2 / 2) := ⟨_ / 2, by ring⟩
  have hp0 : 0 ≤ p := by have := Real.arccos_nonneg (1 - dist y w ^ 2 / 2); linarith
  have hq0 : 0 ≤ q := by have := Real.arccos_nonneg (1 - dist w z ^ 2 / 2); linarith
  have hcp : Real.cos (2 * p) = 1 - dist y w ^ 2 / 2 := by
    rw [hp]; exact cos_arccos_unitSphere hy hw
  have hcq : Real.cos (2 * q) = 1 - dist w z ^ 2 / 2 := by
    rw [hq]; exact cos_arccos_unitSphere hw hz
  rw [← hp, ← hq]
  by_cases hsum : Real.pi ≤ 2 * p + 2 * q
  · exact (Real.arccos_le_pi _).trans hsum
  replace hsum := not_le.mp hsum
  have hk : 0 < Real.cos (p - q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hm : 0 < Real.cos (p + q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨t, htk⟩ : ∃ t, t * Real.cos (p - q) = Real.cos (p + q) :=
    ⟨_ / _, div_mul_cancel₀ _ hk.ne'⟩
  have ht : 0 < t := by nlinarith
  have hu : dist y (δ t w) ^ 2 = 1 + t ^ 2 - 2 * t * Real.cos (2 * p) := by
    rw [hcl y trivial w trivial hy hw t ht, hcp]; ring
  have hv : dist z (δ t w) ^ 2 = 1 + t ^ 2 - 2 * t * Real.cos (2 * q) := by
    rw [hcl z trivial w trivial hz hw t ht, hcq, dist_comm z w]; ring
  have hU := chord_mul_cos_sub_eq dist_nonneg hu htk hk hp0 (by linarith)
  have hV : dist z (δ t w) * Real.cos (p - q) = Real.sin (2 * q) := by
    rw [← Real.cos_neg, neg_sub] at hk htk ⊢
    rw [add_comm p q] at htk
    exact chord_mul_cos_sub_eq dist_nonneg hv htk hk hq0 (by linarith)
  have hS := Real.sin_sq_add_cos_sq p
  have hT := Real.sin_sq_add_cos_sq q
  have hsin : Real.sin (2 * p) + Real.sin (2 * q) =
      2 * Real.sin (p + q) * Real.cos (p - q) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_sub]
    linear_combination (-2 * Real.sin q * Real.cos q) * hS +
      (-2 * Real.sin p * Real.cos p) * hT
  have htri := dist_triangle y (δ t w) z
  rw [dist_comm (δ t w) z] at htri
  have hc2 : dist y z ≤ 2 * Real.sin (p + q) := by
    refine le_of_mul_le_mul_right ?_ hk
    calc dist y z * Real.cos (p - q)
        ≤ (dist y (δ t w) + dist z (δ t w)) * Real.cos (p - q) :=
          mul_le_mul_of_nonneg_right htri hk.le
      _ = 2 * Real.sin (p + q) * Real.cos (p - q) := by rw [add_mul, hU, hV, hsin]
  have hcos2 : Real.cos (2 * p + 2 * q) ≤ 1 - dist y z ^ 2 / 2 := by
    have hc : Real.cos (2 * p + 2 * q) = 1 - 2 * Real.sin (p + q) ^ 2 := by
      rw [show 2 * p + 2 * q = 2 * (p + q) by ring, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (p + q)
    have hsq := mul_le_mul hc2 hc2 dist_nonneg (by linarith [dist_nonneg (x := y) (y := z)])
    rw [hc]
    nlinarith
  calc Real.arccos (1 - dist y z ^ 2 / 2)
      ≤ Real.arccos (Real.cos (2 * p + 2 * q)) := Real.arccos_le_arccos hcos2
    _ = 2 * p + 2 * q := Real.arccos_cos (by linarith) hsum.le

/-! ## (Co-2b) The cone isometry -/

/-- A point of the unit sphere `{d(x₀, ·) = 1}` (the link of the cone). -/
@[ext]
structure ConeLinkPoint {X : Type} [MetricSpace X] (x₀ : X) : Type where
  /-- The point of `X`. -/
  pt : X
  /-- It lies on the unit sphere about `x₀`. -/
  dist_eq : dist x₀ pt = 1

/-- The angle metric `arccos (1 - d² / 2)` on the unit sphere, given its triangle inequality
((Co-2a)). -/
@[instance_reducible]
def coneLinkMetricSpace {X : Type} [MetricSpace X] (x₀ : X)
    (htri : ∀ y w z : X, dist x₀ y = 1 → dist x₀ w = 1 → dist x₀ z = 1 →
      Real.arccos (1 - dist y z ^ 2 / 2) ≤
        Real.arccos (1 - dist y w ^ 2 / 2) + Real.arccos (1 - dist w z ^ 2 / 2)) :
    MetricSpace (ConeLinkPoint x₀) where
  dist u v := Real.arccos (1 - dist u.pt v.pt ^ 2 / 2)
  dist_self u := by
    show Real.arccos (1 - dist u.pt u.pt ^ 2 / 2) = 0
    simp
  dist_comm u v := by
    show Real.arccos (1 - dist u.pt v.pt ^ 2 / 2) = Real.arccos (1 - dist v.pt u.pt ^ 2 / 2)
    rw [dist_comm]
  dist_triangle u v w := htri u.pt v.pt w.pt u.dist_eq v.dist_eq w.dist_eq
  eq_of_dist_eq_zero := by
    intro u v h
    have h1 := Real.arccos_eq_zero.mp h
    have h0 : dist u.pt v.pt = 0 := by nlinarith [dist_nonneg (x := u.pt) (y := v.pt)]
    exact ConeLinkPoint.ext (dist_eq_zero.mp h0)

section Isometry

variable {X R : Type} [MetricSpace X] {ι : R → X} {x₀ : X} {δ : ℝ → X → X}

/-- **(Cb-2)** The cone distance formula along rays: for `u, v` on the unit sphere and
`r, s > 0`, `d(δ_r u, δ_s v)² = (r - s)² + r s d(u, v)²` (homothety and (CL) with `λ = s / r`). -/
theorem IsConeDilationFamily.dist_sq_of_cosineLaw (hδ : IsConeDilationFamily ι x₀ δ)
    (hcl : ConeSphereCosineLaw univ x₀ δ) {u v : X} (hu : dist x₀ u = 1) (hv : dist x₀ v = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dist (δ r u) (δ s v) ^ 2 = (r - s) ^ 2 + r * s * dist u v ^ 2 := by
  have hsr : 0 < s / r := div_pos hs hr
  have hδs : δ s v = δ r (δ (s / r) v) := by
    rw [hδ.2.2.2.1 r (s / r) hr hsr v, mul_div_cancel₀ s hr.ne']
  rw [hδs, hδ.1 r hr, mul_pow, hcl u trivial v trivial hu hv (s / r) hsr]
  field_simp

/-- **(Cb-glue)** A dilation family with the sphere cosine law, and the angle metric on the unit
sphere, make `x₀` a metric-cone vertex: `x ↦ (d(x₀, x), δ_{1/d(x₀, x)} x)` is an isometry
`X ≃ᵢ EuclideanCone (ConeLinkPoint x₀)` with inverse `(r, u) ↦ δ_r u`. -/
theorem isMetricCone_of_coneLink (hδ : IsConeDilationFamily ι x₀ δ)
    (hcl : ConeSphereCosineLaw univ x₀ δ) [MetricSpace (ConeLinkPoint x₀)]
    (hdist : ∀ u v : ConeLinkPoint x₀,
      dist u v = Real.arccos (1 - dist u.pt v.pt ^ 2 / 2)) :
    IsMetricCone x₀ := by
  classical
  let mk : ∀ x : X, 0 < dist x₀ x → ConeLinkPoint x₀ := fun x hx =>
    ⟨δ (1 / dist x₀ x) x, hδ.dist_vertex_normalize hx⟩
  let f : X → EuclideanCone (ConeLinkPoint x₀) := fun x =>
    if hx : 0 < dist x₀ x then some (⟨dist x₀ x, hx⟩, mk x hx) else EuclideanCone.tip
  let g : EuclideanCone (ConeLinkPoint x₀) → X := fun c =>
    Option.elim c x₀ (fun ru => δ ru.1 ru.2.pt)
  have hf_pos : ∀ x (hx : 0 < dist x₀ x), f x = some (⟨dist x₀ x, hx⟩, mk x hx) :=
    fun x hx => dite_eq_left hx
  have hf_zero : f x₀ = EuclideanCone.tip := dite_eq_right (by simp)
  have hfg : ∀ c, f (g c) = c := by
    rintro (_ | ⟨⟨r, hr⟩, u⟩)
    · exact hf_zero
    · have hd : dist x₀ (δ r u.pt) = r := by rw [hδ.dist_vertex hr, u.dist_eq, mul_one]
      have hpos : 0 < dist x₀ (δ r u.pt) := by rw [hd]; exact hr
      change f (δ r u.pt) = _
      rw [hf_pos _ hpos]
      refine congrArg some (Prod.ext (Subtype.ext hd) (ConeLinkPoint.ext ?_))
      change δ (1 / dist x₀ (δ r u.pt)) (δ r u.pt) = u.pt
      rw [hd, hδ.2.2.2.1 _ _ (one_div_pos.mpr hr) hr, one_div_mul_cancel hr.ne', hδ.2.2.1]
  have hx₀ : ∀ x, ¬ 0 < dist x₀ x → x = x₀ := fun x hx =>
    (dist_eq_zero.mp (le_antisymm (not_lt.mp hx) dist_nonneg)).symm
  have hiso : Isometry f := by
    refine Isometry.of_dist_eq fun x x' => ?_
    by_cases hx : 0 < dist x₀ x
    · by_cases hx' : 0 < dist x₀ x'
      · rw [hf_pos x hx, hf_pos x' hx', EuclideanCone.dist_some_some]
        have hd := hδ.dist_sq_of_cosineLaw hcl (mk x hx).dist_eq (mk x' hx').dist_eq hx hx'
        have hux : δ (dist x₀ x) (mk x hx).pt = x := hδ.normalize_inv hx
        have hux' : δ (dist x₀ x') (mk x' hx').pt = x' := hδ.normalize_inv hx'
        rw [hux, hux'] at hd
        refine (pow_left_inj₀ (coneDistance_nonneg _ _) dist_nonneg two_ne_zero).mp ?_
        rw [coneDistance_sq hx.le hx'.le, hd, hdist,
          min_eq_right (Real.arccos_le_pi _),
          cos_arccos_unitSphere (mk x hx).dist_eq (mk x' hx').dist_eq]
        ring
      · rw [hx₀ x' hx', hf_zero, EuclideanCone.dist_tip, dist_comm x x₀, hf_pos x hx]
        rfl
    · rw [hx₀ x hx, hf_zero, EuclideanCone.tip_dist]
      by_cases hx' : 0 < dist x₀ x'
      · rw [hf_pos x' hx']
        rfl
      · rw [hx₀ x' hx', hf_zero, EuclideanCone.radius_tip, dist_self]
  exact ⟨ConeLinkPoint x₀, inferInstance, IsometryEquiv.mk' f g hfg hiso, hf_zero⟩

end Isometry

/-- **(Co-2b) proved**: a dilation family with the sphere cosine law and the angle triangle
inequality makes `x₀` a metric-cone vertex. -/
theorem coneOfSphereCosineLawAngle : ConeOfSphereCosineLawAngleStatement := by
  intro X _ R ι x₀ δ hδ hcl htri
  exact @isMetricCone_of_coneLink X R _ ι x₀ δ hδ hcl (coneLinkMetricSpace x₀ htri)
    (fun _ _ => rfl)

/-- **(Co-2) proved**: a dilation family with the sphere cosine law on the whole unit sphere
makes `x₀` a metric-cone vertex. -/
theorem coneOfSphereCosineLaw : ConeOfSphereCosineLawStatement :=
  coneOfSphereCosineLaw_of_children coneSphereAngleTriangle coneOfSphereCosineLawAngle

/-- **(R6b) `Box218ConeOfDilationStatement`** over (Co-3a) `Box218RegularConeCosineLawStatement`
alone ((Co-1), (Co-2), (Co-3b) proved). -/
theorem box218ConeOfDilation_of_regularCosineLaw (hreg : Box218RegularConeCosineLawStatement) :
    Box218ConeOfDilationStatement :=
  box218ConeOfDilation_of_children coneOfSphereCosineLaw hreg

end RicciFlow.Bamler.Structure
