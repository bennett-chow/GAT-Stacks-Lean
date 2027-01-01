/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore
import DifferentialGeometry.Topology.Ends.ProperMaps
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Positive levels of a transverse flow

For a continuous flow that crosses all positive heights in increasing order,
the unique hitting time is jointly continuous. Its orbits give a genuine
homeomorphism between the positive region and one level times the positive
half-line. We compute the cube radial flow and the actual all-ray Busemann
sublevels of a bounded metric space times a line with its Euclidean product
distance.
-/

noncomputable section

open Set Filter Metric DifferentialGeometry.Geometry.Topology
open scoped Topology NNReal

namespace RicciFlow.ConvexLevelProduct

section Crossing

variable {X : Type*} [TopologicalSpace X]

/-- The time at which the orbit from the chosen point has the specified positive height. -/
def hitTime (G : X → ℝ → ℝ) (onto : ∀ x a, 0 < a → ∃ t, G x t = a)
    (p : X × Ioi (0 : ℝ)) : ℝ :=
  (onto p.1 p.2 p.2.2).choose

omit [TopologicalSpace X] in
theorem hitTime_spec (G : X → ℝ → ℝ) (onto : ∀ x a, 0 < a → ∃ t, G x t = a)
    (p : X × Ioi (0 : ℝ)) : G p.1 (hitTime G onto p) = p.2 :=
  (onto p.1 p.2 p.2.2).choose_spec

/-- The crossing time of a strictly increasing height is jointly continuous in
the initial point and the target height. -/
theorem continuous_hitTime (G : X → ℝ → ℝ) (hc : ∀ s, Continuous fun x => G x s)
    (hmono : ∀ x, StrictMono (G x)) (onto : ∀ x a, 0 < a → ∃ t, G x t = a) :
    Continuous (hitTime G onto) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_order.2 ⟨?_, ?_⟩
  · intro s hs
    have gap : G p.1 s < (p.2 : ℝ) := (hmono p.1 hs).trans_eq (hitTime_spec G onto p)
    have ho : IsOpen {q : X × Ioi (0 : ℝ) | G q.1 s < (q.2 : ℝ)} :=
      isOpen_lt ((hc s).comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    filter_upwards [ho.mem_nhds gap] with q hq
    exact (hmono q.1).lt_iff_lt.mp (hq.trans_eq (hitTime_spec G onto q).symm)
  · intro s hs
    have gap : (p.2 : ℝ) < G p.1 s := (hitTime_spec G onto p).symm.trans_lt (hmono p.1 hs)
    have ho : IsOpen {q : X × Ioi (0 : ℝ) | (q.2 : ℝ) < G q.1 s} :=
      isOpen_lt (continuous_subtype_val.comp continuous_snd) ((hc s).comp continuous_fst)
    filter_upwards [ho.mem_nhds gap] with q hq
    exact (hmono q.1).lt_iff_lt.mp ((hitTime_spec G onto q).trans_lt hq)

private theorem hitTime_shift (φ : Flow ℝ X) (h : X → ℝ) (x : X) (a : Ioi (0 : ℝ))
    (s : ℝ) (inc : ∀ y, StrictMono fun t => h (φ t y))
    (onto : ∀ y b, 0 < b → ∃ t, h (φ t y) = b) :
    hitTime (fun y t => h (φ t y)) onto (φ s x, a) =
      hitTime (fun y t => h (φ t y)) onto (x, a) - s := by
  apply (inc (φ s x)).injective
  calc
    _ = (a : ℝ) := hitTime_spec (fun y t => h (φ t y)) onto (φ s x, a)
    _ = h (φ (hitTime (fun y t => h (φ t y)) onto (x, a)) x) :=
      (hitTime_spec (fun y t => h (φ t y)) onto (x, a)).symm
    _ = _ := by simp only [← φ.map_add, sub_add_cancel]

/-- A transverse flow with all positive heights gives an actual homeomorphism.
The first component of its inverse records the orbit point on the chosen level. -/
def levelProduct (φ : Flow ℝ X) (h : X → ℝ) (hc : Continuous h)
    (hp : ∀ x, 0 < h x) (inc : ∀ x, StrictMono fun t => h (φ t x))
    (onto : ∀ x b, 0 < b → ∃ t, h (φ t x) = b) (a : Ioi (0 : ℝ)) :
    ({x : X // h x = a} × Ioi (0 : ℝ)) ≃ₜ X := by
  let G := fun (x : X) (t : ℝ) => h (φ t x)
  let τ := hitTime G onto
  have hτ : Continuous τ :=
    continuous_hitTime G (fun s => hc.comp (φ.continuous continuous_const continuous_id)) inc onto
  have hhit (x : X) (b : Ioi (0 : ℝ)) : h (φ (τ (x, b)) x) = b :=
    hitTime_spec G onto (x, b)
  have hz (x : X) (b : Ioi (0 : ℝ)) (hx : h x = b) : τ (x, b) = 0 := by
    apply (inc x).injective
    change h (φ (τ (x, b)) x) = h (φ 0 x)
    rw [hhit, φ.map_zero_apply, hx]
  refine
    { toFun := fun p => φ (τ (p.1.1, p.2)) p.1.1
      invFun := fun x => (⟨φ (τ (x, a)) x, hhit x a⟩, ⟨h x, hp x⟩)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨⟨x, hx⟩, b⟩
    apply Prod.ext
    · apply Subtype.ext
      change φ (τ (φ (τ (x, b)) x, a)) (φ (τ (x, b)) x) = x
      rw [show τ (φ (τ (x, b)) x, a) = τ (x, a) - τ (x, b) from
        hitTime_shift φ h x a (τ (x, b)) inc onto, ← φ.map_add, sub_add_cancel,
        hz x a hx, φ.map_zero_apply]
    · exact Subtype.ext (hhit x b)
  · intro x
    let b : Ioi (0 : ℝ) := ⟨h x, hp x⟩
    change φ (τ (φ (τ (x, a)) x, b)) (φ (τ (x, a)) x) = x
    rw [show τ (φ (τ (x, a)) x, b) = τ (x, b) - τ (x, a) from
      hitTime_shift φ h x b (τ (x, a)) inc onto, ← φ.map_add, sub_add_cancel,
      hz x b rfl, φ.map_zero_apply]
  · have hfst : Continuous fun p : {x : X // h x = a} × Ioi (0 : ℝ) => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact φ.continuous (hτ.comp (hfst.prodMk continuous_snd)) hfst
  · have hproj : Continuous (fun x : X => φ (τ (x, a)) x) :=
      φ.continuous (hτ.comp (continuous_id.prodMk continuous_const)) continuous_id
    exact (hproj.subtype_mk (fun x => hhit x a)).prodMk (hc.subtype_mk hp)

/-- The product coordinates preserve the prescribed positive height and
restrict to the identity on the distinguished level. -/
theorem positive_levels_form_product (φ : Flow ℝ X) (h : X → ℝ) (hc : Continuous h)
    (hp : ∀ x, 0 < h x) (inc : ∀ x, StrictMono fun t => h (φ t x))
    (onto : ∀ x b, 0 < b → ∃ t, h (φ t x) = b) (a : Ioi (0 : ℝ)) :
    ∃ e : ({x : X // h x = a} × Ioi (0 : ℝ)) ≃ₜ X,
      (∀ q, h (e q) = q.2) ∧ (∀ x, e (x, a) = x.1) := by
  refine ⟨levelProduct φ h hc hp inc onto a, ?_, ?_⟩
  · intro q
    exact hitTime_spec (fun x t => h (φ t x)) onto (q.1.1, q.2)
  · intro x
    let G := fun (y : X) (t : ℝ) => h (φ t y)
    change φ (hitTime G onto (x.1, a)) x.1 = x.1
    have hz : hitTime G onto (x.1, a) = 0 := by
      apply (inc x.1).injective
      change G x.1 (hitTime G onto (x.1, a)) = h (φ 0 x.1)
      rw [φ.map_zero_apply, x.2]
      exact hitTime_spec G onto (x.1, a)
    rw [hz, φ.map_zero_apply]

end Crossing

section Ends

variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M] [T2Space M]

/-- If a compact core has a height-preserving product exterior, two different
components of a level force two ends of the ambient space. -/
theorem connected_level_of_one_end (K : Set M) (hK : IsCompact K) (a : ℝ)
    (e : (L × Ioi a) ≃ₜ (Kᶜ : Set M)) (f : M → ℝ) (hf : Continuous f)
    (height : ∀ x : L × Ioi a, f (e x) = x.2)
    (hone : ¬ HasAtLeastEnds M 2) : PreconnectedSpace L := by
  let b := a + 1
  have hab : a < b := by dsimp [b]; linarith
  let b₀ : Ici b := ⟨b, mem_Ici.mpr (le_refl b)⟩
  let lift (u : L) (t : Ici b) := e (u, (⟨t.1, hab.trans_le t.2⟩ : Ioi a))
  let F (u : L) (t : Ici b) : M := lift u t
  have hF (u : L) : Continuous (F u) :=
    continuous_subtype_val.comp <| e.continuous.comp <|
      continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
  have hprop (u : L) : IsProperMap (F u) := by
    apply isProperMap_of_comp_of_t2 (hF u) hf
    have heq : f ∘ F u = ((↑) : Ici b → ℝ) :=
      funext fun t => height (u, ⟨t.1, hab.trans_le t.2⟩)
    rw [heq]
    exact isClosed_Ici.isProperMap_subtypeVal
  let _ : PreconnectedSpace (Ici b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let _ : NoncompactSpace (Ici b) := ⟨fun hcompact => by
    obtain ⟨B, hB⟩ := hcompact.bddAbove_image
      (continuous_subtype_val.continuousOn : ContinuousOn ((↑) : Ici b → ℝ) univ)
    let t : Ici b := ⟨max B b + 1, mem_Ici.mpr (by linarith [le_max_right B b])⟩
    have ht := hB (mem_image_of_mem ((↑) : Ici b → ℝ) (mem_univ t))
    change max B b + 1 ≤ B at ht
    linarith [le_max_left B b]⟩
  have hcomp (u v : L) :
      connectedComponentIn Kᶜ (F u b₀) = connectedComponentIn Kᶜ (F v b₀) := by
    by_contra hne
    apply hone
    let pts : Fin 2 → L := ![u, v]
    apply hasAtLeastEnds_of_proper_maps K hK (fun i => F (pts i)) (fun i => hprop (pts i))
      (fun _ => b₀) (fun i t => (lift (pts i) t).2)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pts]
  apply preconnectedSpace_iff_connectedComponent.mpr
  intro u
  apply eq_univ_of_forall
  intro v
  have hv : F v b₀ ∈ connectedComponentIn Kᶜ (F u b₀) := by
    rw [hcomp u v]
    exact mem_connectedComponentIn (lift v b₀).2
  rw [connectedComponentIn_eq_image (lift u b₀).2] at hv
  obtain ⟨z, hz, heq⟩ := hv
  have hzv : z = lift v b₀ := Subtype.ext heq
  let pr : (Kᶜ : Set M) → L := fun y => (e.symm y).1
  have hpr : Continuous pr := continuous_fst.comp e.symm.continuous
  have hmap : IsPreconnected (pr '' connectedComponent (lift u b₀)) :=
    isPreconnected_connectedComponent.image pr hpr.continuousOn
  have hu : pr (lift u b₀) = u := by simp [pr, lift]
  have hv' : pr z = v := by simp [hzv, pr, lift]
  apply hmap.subset_connectedComponent ⟨lift u b₀, mem_connectedComponent, hu⟩
  exact ⟨z, hz, hv'⟩

end Ends

/-- The radial flow crosses every level of any real norm, including every edge
and corner of a cube when the norm is the supremum norm on three coordinates. -/
theorem radial_time_to_level {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (hx : x ≠ 0) (b : ℝ) (hb : 0 < b) :
    ∃! s : ℝ, ‖Real.exp s • x‖ = b := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨Real.log (b / ‖x‖), ?_, ?_⟩
  · change ‖Real.exp (Real.log (b / ‖x‖)) • x‖ = b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_log (div_pos hb hn), div_mul_cancel₀ _ hn.ne']
  · intro s hs
    change ‖Real.exp s • x‖ = b at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hs
    rw [← Real.log_exp s, (eq_div_iff hn.ne').2 hs]

/-- The explicit cube homeomorphism has the actual supremum norm as its
second coordinate and positive scalar multiplication as its inverse. -/
theorem cube_level_product :
    ∃ e : ({0}ᶜ : Set (Fin 3 → ℝ)) ≃ₜ
        (sphere (0 : Fin 3 → ℝ) 1 × Ioi (0 : ℝ)),
      (∀ x, (e x).2.1 = ‖x.1‖) ∧ (∀ p, (e.symm p).1 = p.2.1 • p.1.1) := by
  refine ⟨homeomorphSphereProd _ 1 zero_lt_one, ?_, ?_⟩
  · intro x
    simp only [homeomorphSphereProd_apply_snd_coe, div_one]
  · intro p
    exact homeomorphSphereProd_symm_apply_coe _ _ _ p

section Cylinder

variable {N : Type*} [MetricSpace N]

private theorem cylinder_distance (x y : WithLp 2 (N × ℝ)) :
    dist x y = √(dist x.fst y.fst ^ 2 + (x.snd - y.snd) ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num [Real.dist_eq, sq_abs]

/-- A vertical unit-speed ray when the sign has absolute value one. -/
def axisRay (o : N) (σ : ℝ) (t : ℝ≥0) : WithLp 2 (N × ℝ) :=
  WithLp.toLp 2 (o, σ * t)

private theorem axis_isometry (o : N) (σ : ℝ) (hσ : |σ| = 1) :
    Isometry (axisRay o σ) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [cylinder_distance]
  change √(dist o o ^ 2 + (σ * s - σ * t) ^ 2) = |(s : ℝ) - t|
  rw [dist_self, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul, hσ,
    one_mul]

private theorem axial_limit (d z : ℝ) :
    Tendsto (fun t : ℝ => t - √(d ^ 2 + (t - z) ^ 2)) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨z + d ^ 2 / ε + 1, ?_⟩
  intro t ht
  have hν : 0 < t - z := by linarith [div_nonneg (sq_nonneg d) hε.le]
  have gap : d ^ 2 < (t - z) * ε := (div_lt_iff₀ hε).mp (by linarith)
  have hl : t - z ≤ √(d ^ 2 + (t - z) ^ 2) := by
    calc
      _ = √((t - z) ^ 2) := (Real.sqrt_sq hν.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg d])
  have hu : √(d ^ 2 + (t - z) ^ 2) < t - z + ε := by
    apply (Real.sqrt_lt' (by positivity : 0 < t - z + ε)).2
    nlinarith [mul_pos hν hε, sq_nonneg ε]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The increasing Busemann functions of the two actual axial product rays. -/
theorem cylinder_axial_busemann (o : N) (σ : ℝ) (hσ : |σ| = 1)
    (x : WithLp 2 (N × ℝ)) : busemann (axisRay o σ) x = σ * x.snd := by
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have hr (t : ℝ≥0) :
      busemannApprox (axisRay o σ) t x =
        (t : ℝ) - √(dist x.fst o ^ 2 + ((t : ℝ) - σ * x.snd) ^ 2) := by
    rw [busemannApprox, cylinder_distance]
    change (t : ℝ) - √(dist x.fst o ^ 2 + (x.snd - σ * t) ^ 2) = _
    congr 3
    linear_combination ((t : ℝ) ^ 2 - x.snd ^ 2) * hσ₂
  have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have lim := (axial_limit (dist x.fst o) (σ * x.snd)).comp hc
  apply tendsto_nhds_unique (tendsto_busemannApprox (axis_isometry o σ hσ) x)
  simpa only [hr, Function.comp_def] using lim

private theorem ray_axial_defect (t d s D : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hD : d ≤ D) (hpyth : t ^ 2 = d ^ 2 + s ^ 2) :
    t - s ≤ D ^ 2 / t := by
  have hst : s ≤ t := by nlinarith [sq_nonneg d]
  apply (le_div_iff₀ ht).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) hs, mul_self_le_mul_self hd hD]

/-- In a bounded cross-section times a line, one whole all-ray Busemann
sublevel is exactly the closed slab determined by the two axial rays. -/
theorem bounded_product_sublevel (o : N) (D : ℝ) (hD : ∀ p : N, dist o p ≤ D)
    (a : ℝ) (x : WithLp 2 (N × ℝ)) :
    x ∈ rayBusemannSublevel (WithLp.toLp 2 (o, (0 : ℝ))) a ↔ |x.snd| ≤ a := by
  constructor
  · intro h
    have hposRay := h (axisRay o 1) (axis_isometry o 1 (by norm_num)) (by simp [axisRay])
    have hnegRay := h (axisRay o (-1)) (axis_isometry o (-1) (by norm_num)) (by simp [axisRay])
    rw [cylinder_axial_busemann o 1 (by norm_num), one_mul] at hposRay
    rw [cylinder_axial_busemann o (-1) (by norm_num), neg_one_mul] at hnegRay
    exact abs_le.mpr ⟨by linarith, hposRay⟩
  · intro hx c hc hc₀
    refine le_trans ?_ hx
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto (tendsto_busemannApprox hc x)
    have hlarge : ∀ᶠ t : ℝ≥0 in atTop, D ^ 2 / ε + 1 ≤ (t : ℝ) :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (eventually_ge_atTop _)
    filter_upwards [hlarge] with t ht
    have ht₀ : 0 < (t : ℝ) := by linarith [div_nonneg (sq_nonneg D) hε.le]
    have hab : (t : ℝ) = dist (WithLp.toLp 2 (o, (0 : ℝ))) (c t) := by
      rw [← hc₀, hc.dist_eq]
      change (t : ℝ) = |(0 : ℝ) - t|
      rw [zero_sub, abs_neg]
      exact (abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2)).symm
    have hp : (t : ℝ) ^ 2 = dist o (c t).fst ^ 2 + |(c t).snd| ^ 2 := by
      rw [hab, cylinder_distance, Real.sq_sqrt (by positivity)]
      change dist o (c t).fst ^ 2 + (0 - (c t).snd) ^ 2 = _
      rw [zero_sub, neg_sq, sq_abs]
    have hb := ray_axial_defect t (dist o (c t).fst) |(c t).snd| D ht₀
      dist_nonneg (abs_nonneg _) (hD _) hp
    have hsmall : D ^ 2 / t ≤ ε := (div_le_iff₀ ht₀).mpr (by
      have hlt : D ^ 2 / ε < (t : ℝ) := by linarith
      nlinarith [(div_lt_iff₀ hε).mp hlt])
    have hdist : |(c t).snd - x.snd| ≤ dist x (c t) := by
      rw [cylinder_distance, abs_sub_comm]
      calc
        _ = √((x.snd - (c t).snd) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist x.fst (c t).fst)])
    have htri : |(c t).snd| ≤ |(c t).snd - x.snd| + |x.snd| := by
      simpa using abs_add_le ((c t).snd - x.snd) x.snd
    change (t : ℝ) - dist x (c t) ≤ _
    linarith

end Cylinder

end RicciFlow.ConvexLevelProduct
