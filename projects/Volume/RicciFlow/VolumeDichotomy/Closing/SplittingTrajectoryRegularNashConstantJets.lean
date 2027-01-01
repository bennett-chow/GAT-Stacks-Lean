/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.Jets
import RicciFlow.Analysis.LinearAlgebra.Matrix.UniformEllipticity

/-! # Global jets for the actual constant covariance before normalization -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
open RicciFlow.Analysis.Parabolic.LocalCylinder

private theorem norm_mixed_constant_le_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) {K : ℝ} (hK : 0 ≤ K) (hc : ‖c‖ ≤ K)
    (J : Set ℝ) (t : ℝ) (x : E) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun _ : E => iteratedDerivWithin k (fun _ : ℝ => c) J t) x‖ ≤ K := by
  simp only [iteratedDerivWithin_const]
  by_cases hm : m = 0
  · subst m
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]
    split_ifs <;> simp_all
  · rw [iteratedFDeriv_const_of_ne hm]
    simpa using hK

/-- Bounded smooth solutions for a fixed genuine positive definite matrix
have global mixed jets on every inner positive-age slab. The ellipticity
and coefficient constants are produced from that same matrix, rather than
supplied as independent premises. This supplies bounded jets before applying
the fixed physical Gaussian normalization map. -/
theorem global_constant_diffusion_mixed_jet_bound_of_scalar_bound
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (u : ℝ → E → ℝ) {a a₁ b M : ℝ} (haa : a < a₁) (hab : a₁ ≤ b) (hM : 0 ≤ M)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hheat : ∀ t ∈ Icc a b, ∀ x : E,
      cylinderOperator a b e (fun _ _ => A) (fun _ _ => (0 : E)) u t x = 0)
    (hbound : ∀ t ∈ Icc a b, ∀ x : E, |u t x| ≤ M) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a₁ b, ∀ x : E,
      ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => u s y) (Icc a b) t) x‖ ≤ C := by
  classical
  obtain ⟨ell, hell, hquad⟩ :=
    RicciFlow.Analysis.Matrix.exists_eventual_uniform_coordinate_ellipticity
      (show IsCompact ({0} : Set ℝ) from isCompact_singleton)
      (fun (_ : ℕ) (_ : ℝ) => A) (fun _ => A)
      (fun _ _ => continuousOn_const) (fun _ _ => hA)
      (fun i j => (tendsto_const_nhds : Tendsto (fun _ : ℕ => A i j) atTop
        (𝓝 (A i j))).tendstoUniformlyOn_const _)
  obtain ⟨_, hquadratic⟩ := hquad.exists
  let K : ℝ := 1 + ∑ i, ∑ j, |A i j|
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hentry (l q : ι) : |A l q| ≤ K := by
    have h1 : |A l q| ≤ ∑ j, |A l j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (A l j)) (Finset.mem_univ q)
    have h2 : (∑ j, |A l j|) ≤ ∑ i, ∑ j, |A i j| :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (A i j)))
        (Finset.mem_univ l)
    exact h1.trans (h2.trans (by dsimp only [K]; linarith))
  let C := mixedJetInteriorCoefficient (Fintype.card ι) ell K k m
    (interiorCylinderRadius 2 1 a a₁) (interiorCylinderRadius 2 1 a a₁ / 2) * M
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t ht x
  have hb := coordinate_mixed_jet_bound_on_inner_cylinder haa hab
    (by norm_num : (1 : ℝ) < 2) hell hK hM x isOpen_univ (subset_univ _)
    e (fun _ _ => A) (fun _ _ => (0 : E)) (fun _ _ => (0 : ℝ)) u k m hu
    (fun _ _ => contDiffOn_const) contDiffOn_const contDiffOn_const
    (fun _ _ _ _ => hA.isHermitian)
    (fun _ _ _ _ z => hquadratic 0 (by simp) z)
    (by
      intro s hs y hy i hi j hj l q
      exact norm_mixed_constant_le_bound (A l q) hK
        (by simpa only [Real.norm_eq_abs] using hentry l q) (Icc a b) s y i j)
    (by
      intro s hs y hy i hi j hj
      exact norm_mixed_constant_le_bound (0 : E) hK (by simpa using hK)
        (Icc a b) s y i j)
    (by
      intro s hs y hy i hi j hj
      exact norm_mixed_constant_le_bound (0 : ℝ) hK (by simpa using hK)
        (Icc a b) s y i j)
    (by intro s hs y hy; simpa only [zero_mul] using hheat s hs y)
    (fun s hs y _ => hbound s hs y) t ht x (mem_closedBall_self (by norm_num))
  exact hb.trans (le_max_right 0 C)

end RicciFlow.VolumeDichotomy.Closing
