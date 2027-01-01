/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DistributionalLimit

/-! # Intrinsic decaying distributional solution

All integrals below are taken with respect to the Riemannian measure. The
unknown takes values in the actual tangent spaces. Measure-theoretic details
of the auxiliary frame have disappeared from its equation and estimates.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace MeasurableTangentFrame

omit [T3Space M] [SigmaCompactSpace M] in
theorem coords_fromCoords (F : MeasurableTangentFrame g) (x : M) (z : EuclideanSpace ℝ ι) :
    F.coords x (F.fromCoords x z) = z := by
  ext i
  change g.inner x (F.vec i x) (∑ j, z j • F.vec j x) = z i
  simp only [map_sum, map_smul, smul_eq_mul, F.orth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [T3Space M] [SigmaCompactSpace M] in
theorem fromCoords_pairing (F : MeasurableTangentFrame g) (x : M) (z : EuclideanSpace ℝ ι)
    (u : TangentSpace I₄ x) :
    g.inner x (F.fromCoords x z) u = inner ℝ z (F.coords x u) := by
  rw [← F.coords_inner, F.coords_fromCoords]

end MeasurableTangentFrame

/-- A globally defined tangent field with pointwise almost-everywhere power decay
solves the vector equation against every smooth compact test. The scalar pairings
are measurable and all compact test integrals exist. -/
theorem NormalizedSmoothSoliton.exists_distributional_power_solution
    (h : NormalizedSmoothSoliton g f) (Q : Vec) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ V : (x : M) → TangentSpace I₄ x,
      (∀ᵐ x ∂μ, Real.sqrt (g.inner x (V x) (V x)) ≤ (4 * B / e) * (a + f x) ^ (-e)) ∧
      (∀ W : Vec, AEStronglyMeasurable (fun x => g.inner x (V x) (W x)) μ) ∧
      ∀ W : Vec, HasCompactSupport W →
        Integrable (fun x => Real.exp (f x) * g.inner x (V x) (W x)) μ ∧
        (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
          ∫ x, Real.exp (f x) * g.inner x (Q x) (W x) ∂μ := by
  let _ := h.1
  obtain ⟨F⟩ := exists_measurableTangentFrame g
  obtain ⟨v, hv, hdec, hsol⟩ := exists_distributional_power_solution_coords F h.toChart
    (PowerSource.ofNormalized h Q) he ha hB hQ
  let V := fun x => Real.exp (-(f x / 2)) • F.fromCoords x (v x)
  let b := fun x => 4 * B / e * (a + f x) ^ (-e)
  have hb : Continuous b := continuous_const.mul ((continuous_const.add f.contMDiff.continuous)
    |>.rpow_const (fun x => Or.inl (show a + f x ≠ 0 by linarith [h.toChart.potential_nonneg x])))
  have hin (x : M) (u : TangentSpace I₄ x) :
      g.inner x (V x) u = Real.exp (-(f x / 2)) * inner ℝ (v x) (F.coords x u) := by
    simp only [V, map_smul, smul_apply, smul_eq_mul, F.fromCoords_pairing]
  have hmeas (W : Vec) : AEStronglyMeasurable (fun x => g.inner x (V x) (W x)) μ := by
    simp_rw [hin]
    exact (Real.measurable_exp.comp ((f.contMDiff.continuous.measurable.div_const 2).neg))
      |>.aestronglyMeasurable.mul (hv.inner (F.measurable_coords W).aestronglyMeasurable)
  have hV : ∀ᵐ x ∂μ, Real.sqrt (g.inner x (V x) (V x)) ≤ b x := by
    filter_upwards [hdec] with x hx
    rw [show V x = Real.exp (-(f x/2)) • F.fromCoords x (v x) from rfl,
      Riemannian.sqrt_inner_smul, abs_of_pos (Real.exp_pos _), ← F.coords_norm_sq,
      F.coords_fromCoords, Real.sqrt_sq (norm_nonneg _), Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hx
  refine ⟨V, hV, hmeas, fun W hW => ⟨?_, ?_⟩⟩
  · let m := fun x => Real.sqrt (g.inner x (W x) (W x))
    let E := fun x => Real.exp (f x)
    have hm : Continuous m := (vectorPairing g W W).contMDiff.continuous.sqrt
    have hE := Real.continuous_exp.comp f.contMDiff.continuous
    have hI : Integrable (fun x => E x * (b x * m x)) μ := by
      apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        (hE.mul (hb.mul hm))
      apply HasCompactSupport.of_support_subset_isCompact hW
      intro x hx
      by_contra hn
      have hz : W x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hn
      exact hx (by simp [m, hz])
    apply hI.mono' (hE.aestronglyMeasurable.mul (hmeas W))
    filter_upwards [hV] with x hx
    change ‖Real.exp (f x) * g.inner x (V x) (W x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _).trans
      (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _))
  · let W' : D := ⟨W, tsupport W, hW, subset_univ _,
      fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
    let T := dirichletTestLaplacian g (-f) W'
    refine (integral_congr_ae ?_).trans (hsol W')
    have ht := (F.weightedCoords_memLp f T.val (dirichletTestFields_hasCompactSupport T)).coeFn_toLp
    filter_upwards [ht] with x hx
    change _ = inner ℝ (v x) (F.valueL2 f T x)
    rw [MeasurableTangentFrame.valueL2, hx, real_inner_smul_right, hin,
      show T.val x = weightedVectorLaplacian g (-f) W x from
        weightedVectorLaplacianSection_apply g _ W x,
      ← mul_assoc, ← Real.exp_add, show f x + -(f x / 2) = f x / 2 by ring]

end BryantBlueprint
