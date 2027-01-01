/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Orthogonal
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Descent

/-! Uniform orthogonal normalization of the genuine parameter change on a marked overlap. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- One lift and one orthogonal map for the whole compact overlap. The group identity is
exact. Both value and first derivative errors in the Cartesian lift use the same map. -/
structure IsAlignedShellTransition {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (Q D : RoundSphereQuotient V 3)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞) (l r : ℝ) (K : Set V) (η ε : ℝ)
    (A : V ≃ₗᵢ[ℝ] V) (F : V → V) : Prop where
  smooth : ContDiffOn ℝ ∞ F (openCartesianAnnulus l r)
  deck : ∀ γ : Q.Γ, ∃ δ : D.Γ, ∀ x : V, A (Q.ρ γ x) = D.ρ δ (A x)
  transition : ∀ x ∈ openCartesianAnnulus l r,
    roundShellCover D (F x) = e'.symm (e (roundShellCover Q x)) ∧
    e' (roundShellCover D (F x)) = e (roundShellCover Q x)
  radial : ∀ x ∈ openCartesianAnnulus l r, |‖F x‖ - ‖x‖| < 2 * ε
  hessian : ∀ x ∈ openCartesianAnnulus l r, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54 * ε
  close : ∀ x ∈ K, ‖F x - A x‖ < η ∧
    ‖fderiv ℝ F x - A.toContinuousLinearEquiv.toContinuousLinearMap‖ < η

/-- Choose the metric tolerance before the manifold and both shell charts. Each pair of
actual charts in common units then has a single compatible orthogonal normalization. -/
theorem exists_aligned_marked_shell_transition (Q D : RoundSphereQuotient.{0, 0} V 3)
    {a b c d l r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hl : a ≤ l) (hr : r ≤ b) (hlr : l < r)
    (hl' : c < l) (hr' : r < d) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ openCartesianAnnulus l r) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q g p a b ε e →
      IsMarkedC1RoundShellApproximation D g p c d ε e' →
      ∃ (A : V ≃ₗᵢ[ℝ] V) (F : V → V), IsAlignedShellTransition Q D e e' l r K η ε A F := by
  classical
  by_contra! hbad
  let z := min (1/2:ℝ) (min ((l-c)/4) ((d-r)/4))
  have hz : 0 < z := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  let ε (i : ℕ) := z * (1/((i:ℝ)+1))
  have he i : 0 < ε i := by dsimp [ε]; positivity
  have hz' i : ε i ≤ z := mul_le_of_le_one_right hz.le (by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i])
  have he' i : ε i ≤ 1 / 2 := (hz' i).trans (min_le_left ..)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z
  choose M t ch sm g p e e' H H' hfail using fun i => hbad (ε i) (he i)
  let : ∀ i, TopologicalSpace (M i) := t
  let : ∀ i, ChartedSpace V (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  have hlb i : c + 2*ε i ≤ l := by
    have h : ε i ≤ (l-c)/4 := (hz' i).trans ((min_le_right ..).trans (min_le_left ..))
    linarith
  have hrb i : r + 2*ε i ≤ d := by
    have h : ε i ≤ (d-r)/4 := (hz' i).trans ((min_le_right ..).trans (min_le_right ..))
    linarith
  choose F hF hT using fun i => exists_lifted_transition_on_marked_overlap
    (H i) (H' i) ha hc (he i) (he' i) hl hr hlr (hlb i) (hrb i)
  let U := openCartesianAnnulus l r
  let : SimplyConnectedSpace U := simplyConnectedSpace_openCartesianAnnulus (ha.trans hl) hlr
  let x₀ : U := Classical.choice inferInstance
  have hconn : IsPreconnected (U : Set V) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hn : -x₀.val ∈ U := by
    change l < ‖-x₀.val‖ ∧ ‖-x₀.val‖ < r
    rw [norm_neg]; exact x₀.property
  obtain ⟨σ,A,hσ,hconv⟩ := exists_orthogonal_limit_of_lifted_jets U.isOpen hconn x₀.property hn
    ((ha.trans hl).trans hlr.le) (fun x hx => hx.2.le) F ht (fun i => (he i).le)
    (fun i => (he' i).trans (by norm_num)) hF (fun i x hx => (hT i x hx).2.2.1.le)
    (fun i v => ((hT i x₀.val x₀.property).2.2.2.1 v).1)
    (fun i => (hT i x₀.val x₀.property).2.2.2.2.1) (fun i x hx => (hT i x hx).2.2.2.2.2)
  let R : positiveRadius := ⟨‖x₀.val‖,(ha.trans hl).trans_lt x₀.property.1⟩
  have hR (w : sphere (0 : V) 1) : R.val • w.val ∈ U := by
    change l < ‖R.val • w.val‖ ∧ ‖R.val • w.val‖ < r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < R.val from R.property),
      norm_eq_of_mem_sphere,mul_one]
    exact x₀.property
  have hA := intertwines_deck_groups_of_cartesian_limit Q D R (F ∘ σ)
    (fun i z => (e' (σ i)).symm (e (σ i) z)) A
    (fun i w => (hT (σ i) _ (hR w)).1) (fun w =>
      (hconv _ isCompact_singleton (singleton_subset_iff.mpr (hR w))).1.tendsto_at
        (mem_singleton _))
  obtain ⟨hv,hd⟩ := hconv K hK hKU
  obtain ⟨i,hv',hd'⟩ := ((Metric.tendstoUniformlyOn_iff.mp hv η hη).and
    (Metric.tendstoUniformlyOn_iff.mp hd η hη)).exists
  apply hfail (σ i) A (F (σ i))
  refine ⟨hF _,hA,fun x hx => ⟨(hT _ x hx).1,(hT _ x hx).2.1⟩,
    fun x hx => (hT _ x hx).2.2.1,fun x hx => (hT _ x hx).2.2.2.2.2,fun x hx => ?_⟩
  exact ⟨by simpa only [dist_eq_norm,norm_sub_rev] using hv' x hx,
    by simpa only [dist_eq_norm,norm_sub_rev] using hd' x hx⟩

end DifferentialGeometry.FourManifold
