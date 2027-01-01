/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.TransverseSection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.MarkedHeights

/-! # Exact level spheres on both orientations of a physical marked collar -/
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T2Space M]


/-- The exact potential level in the marked unit collar is a smooth embedded
sphere, and its graph is transverse to the ambient soliton gradient. -/
def IsRegularSphericalLevelGraph (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (m : ℝ) (h : S → ℝ) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h ∧ (∀ θ, h θ ∈ Ioo (-1 : ℝ) 1) ∧
    let i (θ : S) := Φ (θ, h θ)
    IsSmoothEmbedding (𝓡 3) I₄ ∞ i ∧ (∀ θ, f (i θ) = m) ∧
      (∀ θ, gradFun g f (i θ) ≠ 0) ∧
        ∀ θ, ∀ z ∈ Ioo (-1 : ℝ) 1, f (Φ (θ, z)) = m ↔ z = h θ

/-- The first-derivative quantitative cylindrical test produces a section
without changing the prescribed angular or axial marking. -/
theorem exists_regular_graph_of_slab_estimate (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (Φ : PartialDiffeomorph P I₄ (S × ℝ) M ∞) {d m ε : ℝ}
    (hd : 0 < d) (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ θ : S, ∀ z ∈ Icc (-1 : ℝ) 1, (θ,z) ∈ Φ.source)
    (hV : ∀ θ : S, ∀ z ∈ Icc (-1 : ℝ) 1, |ε*z - d*(f (Φ (θ,z))-m)| < 1)
    (hD : ∀ θ : S, ∀ z ∈ Ioo (-1 : ℝ) 1, |ε - d*deriv (fun s => f (Φ (θ,s))) z| < 1) :
    ∃ h, IsRegularSphericalLevelGraph g f Φ m h := by
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hlr : (-1 : ℝ) < 1 := by norm_num
  rcases hε with rfl | rfl
  · apply exists_regular_spherical_section g Φ f hlr hs
    · intro θ s hst
      have h := (abs_lt.mp (hD θ s hst)).2
      exact (mul_pos_iff_of_pos_left hd).mp (by linarith)
    · intro θ
      have h₁ := (abs_lt.mp (hV θ (-1) hl)).1
      have h₂ := (abs_lt.mp (hV θ 1 hr)).2
      exact ⟨sub_neg.mp (neg_of_mul_neg_right (by linarith : d * _ < 0) hd.le),
        sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp (by linarith))⟩
  · obtain ⟨h, ha, hb, hi, hm, hg, hu⟩ :=
      exists_regular_spherical_section g Φ (-f) (c := -m) hlr hs (fun θ s hst => by
        change 0 < deriv (-(fun z => f (Φ (θ,z)))) s
        rw [deriv.neg]
        exact neg_pos.mpr (neg_of_mul_neg_right
          (by linarith [(abs_lt.mp (hD θ s hst)).1] : d * _ < 0) hd.le)) (fun θ => by
        change -f (Φ (θ,-1)) < -m ∧ -m < -f (Φ (θ,1))
        have h₁ := (abs_lt.mp (hV θ (-1) hl)).2
        have h₂ := (abs_lt.mp (hV θ 1 hr)).1
        exact ⟨neg_lt_neg (sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp (by linarith))),
          neg_lt_neg (sub_neg.mp (neg_of_mul_neg_right (by linarith : d * _ < 0) hd.le))⟩)
    refine ⟨h, ha, hb, hi, fun θ => neg_injective (hm θ), fun θ hzero => hg θ ?_, ?_⟩
    · change gradFun g (fun z => -f z) (Φ (θ,h θ)) = 0
      rw [gradFun_neg g (f.contMDiff.mdifferentiable (by simp) _), hzero, neg_zero]
    · intro θ z hz
      have H : -f (Φ (θ,z)) = -m ↔ z = h θ := hu θ z hz
      simpa only [neg_inj] using H

/-- One family of exact physical sections on the original markings converges
uniformly to the central sphere, regardless of the common limiting sign. -/
theorem exists_marked_regular_graphs_of_uniform_height (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (Φ : ℕ → PartialDiffeomorph P I₄ (S × ℝ) M ∞) (m d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hs : ∀ᶠ n in atTop, ∀ θ : S, ∀ z ∈ Icc (-1 : ℝ) 1, (θ,z) ∈ (Φ n).source)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hv : TendstoUniformlyOn (fun n (y : S × ℝ) => d n * (f (Φ n y) - m n))
      (fun y => ε*y.2) atTop (univ ×ˢ Icc (-1 : ℝ) 1))
    (ha : TendstoUniformlyOn (fun n (y : S × ℝ) =>
      deriv (fun z => d n * (f (Φ n (y.1,z)) - m n)) y.2)
      (fun _ => ε) atTop (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ h : ℕ → S → ℝ, (∀ᶠ n in atTop, IsRegularSphericalLevelGraph g f (Φ n) (m n) (h n)) ∧
      TendstoUniformlyOn h (fun _ => 0) atTop univ := by
  classical
  let G (n : ℕ) := IsRegularSphericalLevelGraph g f (Φ n) (m n)
  have hG : ∀ᶠ n in atTop, ∃ h, G n h := by
    filter_upwards [hd, hs, Metric.tendstoUniformlyOn_iff.mp hv 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp ha 1 zero_lt_one] with n hn hs' hv' ha'
    apply exists_regular_graph_of_slab_estimate g f (Φ n) hn hε hs'
    · exact fun θ z hz => hv' (θ,z) ⟨mem_univ _, hz⟩
    · intro θ z hz
      simpa only [Real.dist_eq, deriv_const_mul_field, deriv_sub_const] using
        ha' (θ,z) ⟨mem_univ _, Ioo_subset_Icc_self hz⟩
  let h (n : ℕ) : S → ℝ := if e : ∃ h, G n h then e.choose else fun _ => 0
  have hg : ∀ᶠ n in atTop, G n (h n) := hG.mono fun n hn => by
    simpa only [h, dite_eq_left hn] using hn.choose_spec
  refine ⟨h, hg, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
  filter_upwards [hg, Metric.tendstoUniformlyOn_iff.mp hv δ hδ] with n hn hval
  intro θ _
  have H := hval (θ,h n θ) ⟨mem_univ _, Ioo_subset_Icc_self (hn.2.1 θ)⟩
  have hm := hn.2.2.2.1 θ
  rcases hε with rfl | rfl <;> simpa [Real.dist_eq, hm] using H

end BryantBlueprint
