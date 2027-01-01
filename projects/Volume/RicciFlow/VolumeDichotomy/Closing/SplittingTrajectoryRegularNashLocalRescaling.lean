/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder

/-! # Locality-safe spatial rescaling at a positive scale

Positive scalar dilation is a continuous linear equivalence. Consequently
the exact iterated derivative transformation holds for the actual total
chart representative, without asking that representative to be smooth
outside its coordinate domain.
-/
noncomputable section
open Filter
open DifferentialGeometry.Analysis.Schauder
open scoped NNReal
namespace RicciFlow.VolumeDichotomy.Closing

/-- Composition with a nonzero scalar dilation transforms every iterated
Fréchet derivative, with no global regularity hypothesis on the function. -/
theorem iteratedFDeriv_comp_nonzero_smul
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) (hr : r ≠ 0) (f : V → F) (j : ℕ) (x : V) :
    iteratedFDeriv ℝ j (fun y => f (r • y)) x =
      r ^ j • iteratedFDeriv ℝ j f (r • x) := by
  let L : V ≃L[ℝ] V :=
    { LinearEquiv.smulOfNeZero ℝ V r hr with
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have h := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (L x)) j
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (fun y => f (r • y)) x = _ at h
  rw [h]
  ext v
  change (iteratedFDeriv ℝ j f (r • x)) (fun i => r • v i) =
    r ^ j • (iteratedFDeriv ℝ j f (r • x)) v
  simpa using (iteratedFDeriv ℝ j f (r • x)).map_smul_univ (fun _ => r) v

/-- At a positive blowup scale the native spatial jet formula needs no
smoothness of the raw chart inverse away from its admitted patch. -/
theorem parabolicSpatialJet_rescaleAt_positive
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ≥0) (hr : 0 < r) (p₀ : ParabolicPoint V) (u : ℝ → V → F)
    (j : ℕ) (p : ParabolicPoint V) :
    parabolicSpatialJet j (parabolicRescaleAt r p₀ u) p =
      (r : ℝ) ^ j • parabolicSpatialJet j u (parabolicDilationAt r p₀ p) := by
  unfold parabolicSpatialJet parabolicRescaleAt
  have h := iteratedFDeriv_comp_nonzero_smul (r : ℝ) (by exact_mod_cast hr.ne')
    (fun x => u (p₀.time + (r : ℝ) ^ 2 * p.time) (p₀.space + x)) j p.space
  simpa only [iteratedFDeriv_comp_add_left, parabolicDilationAt_time,
    parabolicDilationAt_space] using h


section Operator
open DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Nonempty n] [DecidableEq n] in
/-- The actual nondivergence operator rescales at a positive scale without
any off-chart global regularity assumption. -/
theorem parabolicNondivergenceOperator_rescaleAt_positive
    (r : ℝ≥0) (hr : 0 < r) (p₀ : ParabolicPoint (EuclideanSpace ℝ n))
    (a : n → n → ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (b : n → ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (c : ParabolicPoint (EuclideanSpace ℝ n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ n → F) (p : ParabolicPoint (EuclideanSpace ℝ n)) :
    parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescale r p₀ a)
        (parabolicDriftCoefficientRescale r p₀ b)
        (parabolicPotentialCoefficientRescale r p₀ c)
        (parabolicRescaleAt r p₀ u) p =
      parabolicSourceRescaleAt r p₀ (parabolicNondivergenceOperator a b c u) p := by
  classical
  have hh (i j : n) :
      parabolicHessianComponent (parabolicRescaleAt r p₀ u) i j p =
        (r : ℝ) ^ 2 • parabolicHessianComponent u i j (parabolicDilationAt r p₀ p) := by
    unfold parabolicHessianComponent
    rw [parabolicSpatialJet_rescaleAt_positive r hr p₀ u 2 p]
    simp
  have hl : parabolicVariableMatrixLap (parabolicMatrixCoefficientRescale r p₀ a)
      (parabolicRescaleAt r p₀ u) p =
      (r : ℝ) ^ 2 • parabolicVariableMatrixLap a u (parabolicDilationAt r p₀ p) := by
    simp only [parabolicVariableMatrixLap_apply, parabolicMatrixCoefficientRescale, hh,
      Finset.smul_sum, smul_smul]
    congr 1
    funext i
    congr 1
    funext j
    rw [mul_comm]
  have hg (i : n) :
      parabolicGradientComponent (parabolicRescaleAt r p₀ u) i p =
        (r : ℝ) • parabolicGradientComponent u i (parabolicDilationAt r p₀ p) := by
    unfold parabolicGradientComponent
    rw [parabolicSpatialJet_rescaleAt_positive r hr p₀ u 1 p]
    simp
  have hd : parabolicDriftTerm (parabolicDriftCoefficientRescale r p₀ b)
      (parabolicRescaleAt r p₀ u) p =
      (r : ℝ) ^ 2 • parabolicDriftTerm b u (parabolicDilationAt r p₀ p) := by
    simp only [parabolicDriftTerm, parabolicDriftCoefficientRescale, hg, smul_smul,
      Finset.smul_sum]
    congr 1
    funext i
    congr 1
    ring
  unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
    parabolicLowerOrderTerm parabolicSourceRescaleAt
  simp only [Pi.sub_apply, Pi.add_apply, hl, hd,
    parabolicTimeDerivative_rescaleAt, parabolicPotentialTerm_rescaleAt,
    smul_sub, smul_add]

end Operator

end RicciFlow.VolumeDichotomy.Closing
