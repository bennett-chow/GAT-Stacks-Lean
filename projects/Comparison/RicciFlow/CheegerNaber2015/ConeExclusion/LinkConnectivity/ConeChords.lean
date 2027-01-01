import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.PolarSpace

/-! Angular paths induced by cone chords shorter than the broken path through the axis. -/
noncomputable section
open Set WithLp
open scoped Topology
namespace Metric.SplitCone
variable {Z : Type*} [MetricSpace Z] {k : ℕ}

/-- The transverse ray over the horizontal origin. -/
def rayPoint (k : ℕ) (r : Ioi (0 : ℝ)) (z : Z) : SplitCone k Z :=
  toLp 2 (0, EuclideanCone.ray r z)

theorem dist_rayPoint_vertex (r : Ioi (0 : ℝ)) (z : Z) :
    dist (rayPoint k r z) vertex = r := by
  apply (sq_eq_sq₀ dist_nonneg r.property.le).mp
  simp [dist_vertex_sq, rayPoint, EuclideanCone.radius]

theorem dist_rayPoint_sq (r s : Ioi (0 : ℝ)) (z w : Z) :
    dist (rayPoint k r z) (rayPoint k s w) ^ 2 =
      r.val ^ 2 + s.val ^ 2 - 2 * r * s * Real.cos (min Real.pi (dist z w)) := by
  rw [prod_dist_sq_eq_of_L2]
  simp only [rayPoint, toLp_fst, toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add,
    EuclideanCone.dist_ray_ray, coneDistance_sq (x := (r.val, z)) (y := (s.val, w)) r.2.le s.2.le]

theorem dist_rayPoint_of_pi_le (r s : Ioi (0 : ℝ)) {z w : Z} (h : Real.pi ≤ dist z w) :
    dist (rayPoint k r z) (rayPoint k s w) = r + s := by
  apply (sq_eq_sq₀ dist_nonneg (add_nonneg r.2.le s.2.le)).mp
  rw [dist_rayPoint_sq, min_eq_left h, Real.cos_pi]
  ring

theorem sub_cos_le_dist_rayPoint (r : Ioi (0 : ℝ)) (z w : Z) :
    r.val - Real.cos (min Real.pi (dist z w)) ≤
      dist (rayPoint k r z) (rayPoint k ⟨1, by change (0 : ℝ) < 1; norm_num⟩ w) := by
  have hd := dist_rayPoint_sq (k := k) r ⟨1, by change (0 : ℝ) < 1; norm_num⟩ z w
  have hl := Real.neg_one_le_cos (min Real.pi (dist z w))
  have hu := Real.cos_le_one (min Real.pi (dist z w))
  have hD := @dist_nonneg _ _ (rayPoint k r z) (rayPoint k ⟨1, by change (0 : ℝ) < 1; norm_num⟩ w)
  dsimp only at hd
  have h := mul_nonneg (sub_nonneg.mpr hu)
    (by linarith : 0 ≤ 1 + Real.cos (min Real.pi (dist z w)))
  nlinarith

/-- A constant-speed segment joining unit rays at angular distance less than π stays
away from the singular axis, hence projects to a path in the original angular link. -/
theorem joined_of_dist_lt_pi_of_cone_geodesics [CompactSpace Z]
    (hseg : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    {z w : Z} (h : dist z w < Real.pi) : Joined z w := by
  let r : Ioi (0 : ℝ) := ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  let a := rayPoint k r z
  let b := rayPoint k r w
  have hchord : dist a b < 2 := by
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi dist_nonneg le_rfl h
    rw [Real.cos_pi] at hcos
    have hd := dist_rayPoint_sq (k := k) r r z w
    rw [min_eq_right h.le] at hd
    change dist a b ^ 2 = 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (dist z w) at hd
    nlinarith [dist_nonneg (x := a) (y := b)]
  obtain ⟨γ, hγ⟩ := hseg a b
  have hpos (t : unitInterval) : γ t ∈ positiveRegion k Z := by
    rw [mem_positiveRegion_iff]
    cases ht : (γ t).snd with
    | ray s v => exact s.property
    | vertex =>
      have ha := WithLp.dist_snd_le a (γ t)
      have hb := WithLp.dist_snd_le b (γ t)
      rw [ht, EuclideanCone.dist_vertex_right] at ha hb
      change 1 ≤ dist a (γ t) at ha
      change 1 ≤ dist b (γ t) at hb
      have h0 := hγ 0 t
      have h1 := hγ 1 t
      rw [γ.source] at h0
      rw [γ.target] at h1
      have ht0 : dist (0 : unitInterval) t = t.val := by
        change |0 - t.val| = t.val
        simp [abs_of_nonneg t.2.1]
      have ht1 : dist (1 : unitInterval) t = 1 - t.val := by
        change |1 - t.val| = 1 - t.val
        exact abs_of_nonneg (sub_nonneg.mpr t.2.2)
      rw [ht0] at h0
      rw [ht1] at h1
      exfalso
      nlinarith
  let f (t : unitInterval) := ((polarHomeomorph (k := k) (Z := Z)).symm ⟨γ t, hpos t⟩).2
  have hcont : Continuous f := continuous_snd.comp
    (polarHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk hpos))
  have hf {t : unitInterval} {v : Z} (ht : γ t = rayPoint k r v) : f t = v := by
    have he : (⟨γ t, hpos t⟩ : positiveRegion k Z) =
        polarHomeomorph (((0 : EuclideanSpace ℝ (Fin k)),
        (⟨1, by change (0 : ℝ) < 1; norm_num⟩ : positiveRadius)), v) := Subtype.ext ht
    simp [f, he]
  exact ⟨⟨⟨f, hcont⟩, hf γ.source, hf γ.target⟩⟩

end Metric.SplitCone
