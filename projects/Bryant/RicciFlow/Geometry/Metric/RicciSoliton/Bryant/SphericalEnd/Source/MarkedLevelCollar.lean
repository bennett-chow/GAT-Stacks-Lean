/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSlabPoints
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OpenMarkedCollar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrientedLevelShift

/-!
# Recentering the marked round cylinder without a potential lower bound

Hamilton rescaling changes the length scale and preserves the ordinary Gram
entries. The resulting signed height controls a genuine potential level through
the physical marked center, with a fixed-width oriented collar on either side.
-/

open Set Filter Manifold Function Metric Topology
open scoped Topology ContDiff Manifold ContinuousMap
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Manifold
open BryantLaw
noncomputable section
namespace BryantBlueprint.MarkedRoundCylinderConvergence
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "S" => RoundLink
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  (D : MarkedRoundCylinderConvergence g) {f : C^∞⟮I₄, M; ℝ⟯}

/-- The unshifted physical potential has signed axial limit after rescaling its height by
the Hamilton energy. Only the steady equation and constancy of the energy are used. -/
theorem exists_signed_heights_of_steady (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      TendstoUniformlyOn (fun n => markedSlabHeight f D.chart D.angle
        (fun i => D.scale i / Real.sqrt E) (σ n)) (fun z => t * z.2) atTop
        (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n => slabAxisDerivative (markedSlabHeight f D.chart D.angle
        (fun i => D.scale i / Real.sqrt E) (σ n))) (fun _ => t) atTop
        (univ ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨j,hj⟩ := D.eventually_positive_center_scalar.exists
  let x := D.chart j (D.angle,0)
  have hp : 0 < E := by
    rw [← hE x]
    exact add_pos_of_pos_of_nonneg hj (metric_inner_self_nonneg g x _)
  let C : MarkedRoundCylinderSequence g (⊤ : Filter M) := ⟨D,tendsto_top⟩
  let Z := C.rescale hp
  have he : f - ContMDiffMap.const (0 : ℝ) = f := by
    ext y
    change f y - 0 = f y
    ring
  have hnorm : SteadySolitonEquations (scaleMetric E hp g) f := by
    refine ⟨he ▸ steady_scale_shift hs 0 hp, fun y => ?_⟩
    change hamiltonEnergy (scaleMetric E hp g) f y = 1
    rw [← he, hamiltonEnergy_scale_shift, hE, inv_mul_cancel₀ hp.ne']
  exact exists_signed_heights_of_marked_cylinder hnorm Z.chart Z.contains_slabs Z.scale
    Z.scale_pos Z.scale_zero Z.angle Z.linkScale Z.linkScale_pos Z.gram

private theorem oriented_center_level {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [TopologicalSpace X] (e F : A × ℝ → X) (he : IsOpenEmbedding e)
    (hfix : EqOn e F (univ ×ˢ Icc (-1 : ℝ) 1)) (f : X → ℝ) (hf : Continuous f)
    {c k t : ℝ} (hk : 0 < k) (ht : t = 1 ∨ t = -1)
    (hF : ∀ z ∈ (univ : Set A) ×ˢ Icc (-1 : ℝ) 1,
      |t * z.2 - k * (f (F z) - c)| < 1 / 4)
    (hD : ∀ z ∈ (univ : Set A) ×ˢ Icc (-1 : ℝ) 1,
      |t - deriv (fun s => k * (f (F (z.1, s)) - c)) z.2| < 1) :
    ∃ u : C(A, ℝ), (∀ a, u a ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) ∧
      IsOpenEmbedding (e ∘ shiftCollar u) ∧
      (∀ a, f ((e ∘ shiftCollar u) (a,0)) = c) ∧
      ((∀ a r, r ∈ Ioo (-(1 / 4 : ℝ)) 0 → f ((e ∘ shiftCollar u) (a,r)) < c) ∨
        (∀ a r, r ∈ Ioo 0 (1 / 4 : ℝ) → f ((e ∘ shiftCollar u) (a,r)) < c)) := by
  let d := (1 / 4 : ℝ)
  let h := fun y => t * (k * (f y - c))
  have hh : Continuous h := continuous_const.mul (continuous_const.mul (hf.sub continuous_const))
  have hd : 0 < d := by norm_num [d]
  have hL : -d ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num [d]
  have hR : d ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num [d]
  have hbr (a : A) : h (e (a,-d)) ≤ 0 ∧ 0 ≤ h (e (a,d)) := by
    have h₁ := abs_lt.mp (hF (a,-d) ⟨mem_univ _, hL⟩)
    have h₂ := abs_lt.mp (hF (a,d) ⟨mem_univ _, hR⟩)
    dsimp only [h, d] at *
    rw [hfix ⟨mem_univ _, hL⟩, hfix ⟨mem_univ _, hR⟩]
    rcases ht with rfl | rfl <;> constructor <;> linarith
  have hder (a : A) (r : ℝ) (hr : r ∈ Ioo (-(2*d)) (2*d)) :
      0 < deriv (fun s => h (e (a,s))) r := by
    have hir : r ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> dsimp [d] at hr <;> linarith [hr.1,hr.2]
    have hax := abs_lt.mp (hD (a,r) ⟨mem_univ _,Ioo_subset_Icc_self hir⟩)
    have heq : (fun s => h (e (a,s))) =ᶠ[𝓝 r] fun s => t * (k * (f (F (a,s)) - c)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hir] with s hs'
      rw [hfix ⟨mem_univ _,Ioo_subset_Icc_self hs'⟩]
    rw [heq.deriv_eq, deriv_const_mul_field]
    rcases ht with rfl | rfl <;> linarith
  obtain ⟨u, hu, hO, hlevel, hneg, hpos⟩ :=
    exists_oriented_level_shift e he h hh hd hbr hder
  have ht₀ : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨u,hu,hO,fun a => ?_,?_⟩
  · have ha := hlevel a
    dsimp only [h] at ha
    have ha' := (mul_eq_zero.mp ha).resolve_left ht₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha').resolve_left hk.ne')
  · rcases ht with rfl | rfl
    · left
      intro a r hr
      have ha := hneg a r hr
      simp only [h, one_mul] at ha
      exact sub_neg.mp (neg_of_mul_neg_right ha hk.le)
    · right
      intro a r hr
      have ha := hpos a r hr
      simp only [h, neg_one_mul] at ha
      exact sub_neg.mp (neg_of_mul_neg_right (neg_pos.mp ha) hk.le)

/-- A whole open collar agreeing with the original marking on the chosen finite window
can be recentered by a graph of height at most one quarter. Its middle is exactly at
the marked center's physical potential, and smaller potential lies on a specified side. -/
def HasOrientedLevelCollarAt (A : ℝ) (n : ℕ) : Prop :=
  ∃ (e : S × ℝ → M) (u : C(S, ℝ)), IsOpenEmbedding e ∧
    EqOn e (D.chart n) (univ ×ˢ Icc (-A) A) ∧ (∀ a, u a ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) ∧
    IsOpenEmbedding (e ∘ shiftCollar u) ∧
    (∀ a, f ((e ∘ shiftCollar u) (a,0)) = f (D.chart n (D.angle,0))) ∧
    ((∀ a r, r ∈ Ioo (-(1 / 4 : ℝ)) 0 →
      f ((e ∘ shiftCollar u) (a,r)) < f (D.chart n (D.angle,0))) ∨
      (∀ a r, r ∈ Ioo 0 (1 / 4 : ℝ) →
        f ((e ∘ shiftCollar u) (a,r)) < f (D.chart n (D.angle,0))))

/-- Every sufficiently late marked chart admits a uniformly small oriented level
shift. The potential need not have a known minimum or any lower bound. -/
theorem eventually_hasOrientedLevelCollar {A : ℝ} (hA : 1 ≤ A)
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∀ᶠ n in atTop, D.HasOrientedLevelCollarAt (f := f) A n := by
  obtain ⟨B,hB,H⟩ := @exists_open_collar_agree_on_slab RoundLink M _ _ A (by linarith)
  by_contra hbad
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let Z := D.subsequence σ hσ
  obtain ⟨τ,hτ,t,ht,hF,hD⟩ := Z.exists_signed_heights_of_steady hs hE
  obtain ⟨j,hj⟩ := D.eventually_positive_center_scalar.exists
  have hpos : 0 < E := by
    rw [← hE (D.chart j (D.angle,0))]
    exact add_pos_of_pos_of_nonneg hj (metric_inner_self_nonneg g _ _)
  obtain ⟨i,hi,hv,hd⟩ := (((hσ.comp hτ).tendsto_atTop.eventually (D.contains_slabs B
    (by linarith))).and ((Metric.tendstoUniformlyOn_iff.mp hF (1 / 4) (by norm_num)).and
      (Metric.tendstoUniformlyOn_iff.mp hD 1 zero_lt_one))).exists
  let n := σ (τ i)
  obtain ⟨e,he,hEq⟩ := H (D.chart n).toOpenPartialHomeomorph hi
  have hfix : EqOn e (D.chart n) (univ ×ˢ Icc (-1 : ℝ) 1) := fun z hz => hEq
    ⟨mem_univ _,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  obtain ⟨u, hu, hO, hm, hor⟩ := oriented_center_level e (D.chart n) he hfix f
    f.contMDiff.continuous
    (c := f (D.chart n (D.angle,0))) (div_pos (D.scale_pos n) (Real.sqrt_pos.mpr hpos)) ht
    (fun z hz => by
      simpa only [Real.dist_eq, markedSlabHeight, Z, subsequence, n, comp_apply] using hv z hz)
    (fun z hz => by
      simpa only [Real.dist_eq, slabAxisDerivative, markedSlabHeight, Z, subsequence, n,
        comp_apply] using hd z hz)
  exact hbad (τ i) ⟨e,u,he,hEq,hu,hO,hm,hor⟩

end BryantBlueprint.MarkedRoundCylinderConvergence
