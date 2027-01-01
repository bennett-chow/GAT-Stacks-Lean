/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatCoefficients

/-! # Bounded forward compactness on one prescribed relatively compact domain -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
/-- The affine forward engine clock, with its explicit inverse. -/
def closedForwardTime (t T : ℝ) : ℝ ≃ₜ ℝ where
  toFun s := T-(t-s)
  invFun r := t-(T-r)
  left_inv s := by simp only [sub_sub_cancel]
  right_inv r := by simp only [sub_sub_cancel]
  continuous_toFun := continuous_const.sub (continuous_const.sub continuous_id)
  continuous_invFun := continuous_const.sub (continuous_const.sub continuous_id)

/-- The inverse engine clock is the corresponding affine translation. -/
theorem closedForwardTime_symm_apply (t T r : ℝ) :
    (closedForwardTime t T).symm r = t-(T-r) := rfl

/-- The engine clock is smooth at every order. -/
theorem contDiff_closedForwardTime (t T : ℝ) : ContDiff ℝ ∞ (closedForwardTime t T) :=
  contDiff_const.sub (contDiff_const.sub contDiff_id)

/-- The inverse engine clock is smooth at every order. -/
theorem contDiff_closedForwardTime_symm (t T : ℝ) :
    ContDiff ℝ ∞ (closedForwardTime t T).symm :=
  contDiff_const.sub (contDiff_const.sub contDiff_id)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

/-- The native parabolic compactness engine specializes to bounded forward
heat solutions in the given spatial domain, with zero reaction potential. -/
theorem closedForward_exists_smooth_subsequence
    {a b : ℝ} (hab : a < b) (U : Opens M) [Nonempty U]
    {m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    {m₀ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    (hcoef : ParabolicCoefficientConvergence U (b - a)
      (fun n τ => m n (b - ((b - a) - τ))) (fun τ => m₀ (b - ((b - a) - τ)))
      (fun _ _ _ => 0) (fun _ _ => 0))
    (f : ℕ → ℝ × M → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      (Ioo a b ×ˢ (U : Set M)))
    (hPDE : ∀ n, ∀ t ∈ Ioo a b, ∀ x : U,
      HasDerivAt (fun s => f n (s,x.val))
        (laplacian (LeviCivita (m n t)) (m n t) (fun y : U => f n (t,y.val)) x) t)
    (hrange : ∀ n, ∀ t ∈ Ioo a b, ∀ x : M, f n (t,x) ∈ Icc 0 1) :
    ∃ (σ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono σ ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo a b ×ˢ (U : Set M)) ∧
      (∀ C, C ⊆ Ioo a b ×ˢ (U : Set M) → IsCompact C →
        TendstoUniformlyOn (fun n => f (σ n)) v atTop C) ∧
      (∀ t ∈ Ioo a b, ∀ x : U, HasDerivAt (fun s => v (s,x.val))
        (laplacian (LeviCivita (m₀ t)) (m₀ t) (fun y : U => v (t,y.val)) x) t) ∧
      ∀ z ∈ Ioo a b ×ˢ (U : Set M), v z ∈ Icc 0 1 := by
  let θ := closedForwardTime b (b - a)
  have hwindow : θ ⁻¹' Ioo 0 (b - a) = Ioo a b := by
    ext s
    change (0 < (b - a)-(b-s) ∧ (b - a)-(b-s) < b-a) ↔ (a < s ∧ s < b)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have htime {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) : θ.symm τ ∈ Ioo a b := by
    change a < b-((b - a)-τ) ∧ b-((b - a)-τ) < b
    constructor <;> linarith [hτ.1,hτ.2]
  have hf' (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      ((θ ⁻¹' Ioo 0 (b - a)) ×ˢ (U : Set M)) := by rw [hwindow]; exact hf n
  have hEq (n : ℕ) (τ : ℝ) (hτ : τ ∈ Ioo 0 (b - a)) (x : U) :
      HasDerivAt (fun s => f n (θ.symm s,x.val))
        (laplacian (LeviCivita (m n (b - ((b - a) - τ)))) (m n (b - ((b - a) - τ)))
          (fun y : U => f n (θ.symm τ,y.val)) x + 0*f n (θ.symm τ,x.val)) τ := by
    have hh := (hPDE n _ (htime hτ) x).comp τ
      (((hasDerivAt_id' τ).const_sub (b - a)).const_sub b)
    simpa only [θ,closedForwardTime_symm_apply,Function.comp_def,one_mul,mul_one,neg_neg,zero_mul,
      add_zero] using hh
  obtain ⟨σ,v,hσ,hvs,hvl,hvc,_,hvEq,_⟩ := exists_smooth_limit_of_parabolic_family U θ
    (contDiff_closedForwardTime b _) (contDiff_closedForwardTime_symm b _) (sub_pos.mpr hab)
    hcoef f hf' hEq (fun p a₀ a' b' _ _ x₀ ha₀ haa hab' hb _ _ _ _ =>
      ⟨1,Eventually.of_forall fun n τ hτ y _ => by
        simp only [timeSpacetimeChart_symm_apply]
        let x : M := ((extChartAt 𝓘(ℝ, E) p).symm
          ((toEuclidean (E := E)).symm y)).val
        have hτ' : τ ∈ Ioo 0 (b - a) :=
          ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
        have hh := hrange n (θ.symm τ) (htime hτ') x
        change |f n (θ.symm τ,x)| ≤ (1 : ℝ)
        exact (abs_of_nonneg hh.1).trans_le hh.2⟩)
  rw [hwindow] at hvs hvl hvc
  refine ⟨σ,v,hσ,hvs,hvc,?_,?_⟩
  · intro t ht x
    have hτ : (b - a)-(b-t) ∈ Ioo 0 (b - a) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hh := (hvEq _ hτ x).comp t
      (((hasDerivAt_id' t).const_sub b).const_sub (b - a))
    simp only [θ,Function.comp_def,closedForwardTime_symm_apply,sub_sub_cancel,zero_mul,
      add_zero,neg_neg,mul_one] at hh
    exact hh
  · intro z hz
    have hh := hvl.tendsto_at hz
    exact ⟨ge_of_tendsto' hh (fun n => (hrange (σ n) z.1 hz.1 z.2).1),
      le_of_tendsto' hh (fun n => (hrange (σ n) z.1 hz.1 z.2).2)⟩

end RicciFlow.VolumeDichotomy
