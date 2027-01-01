/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarCovariantNorms
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Global finite covariant norms and finite chart observations

The intrinsic norm is the supremum of the sum of actual covariant tensor
norms through the finite order. Every covering finite family of compact
genuine chart cores gives a uniformly equivalent observation norm, with
constants chosen before all finite-Cm scalar inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle FiniteJetBounds
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The standard intrinsic finite scalar norm: uniform sum of the actual
covariant tensor norms through m. Finiteness is proved for compact covers. -/
def finiteCovariantNorm (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) : ℝ :=
  ⨆ x : M, finiteCovariantPointNorm g m f hf x

/-- The global intrinsic finite norm is nonnegative, including on an empty manifold. -/
theorem finiteCovariantNorm_nonneg (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) : 0 ≤ finiteCovariantNorm g m f hf :=
  Real.iSup_nonneg (fun x => finiteCovariantPointNorm_nonneg g m f hf x)

/-- Uniform two-sided comparison with any covering finite compact chart
observation family. The intrinsic supremum is bounded, and each pointwise
norm is bounded by it. All constants precede the original finite input. -/
theorem exists_finiteCovariantNorm_observation_equivalence
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I M)
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier) (m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
      BddAbove (range (finiteCovariantPointNorm g m f hf)) ∧
      (∀ x, finiteCovariantPointNorm g m f hf x ≤ finiteCovariantNorm g m f hf) ∧
      finiteCovariantNorm g m f hf ≤ C * ‖finiteChartJetObservation K m f hf‖ ∧
      ‖finiteChartJetObservation K m f hf‖ ≤ C * finiteCovariantNorm g m f hf := by
  classical
  choose A hA ha using fun i => exists_finiteCovariantPointNorm_chart_equivalence g
    (K i).center (K i).isCompact (K i).subset_target m
  let D := 1 + ∑ i, A i
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => (hA i).le))
  have hiD (i : ι) : A i ≤ D := by
    have h := Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ i)
    dsimp only [D]; linarith
  let C := D * (m + 1 : ℕ)
  have hC : 0 < C := mul_pos hD (by positivity)
  have hDC : D ≤ C := by
    exact le_mul_of_one_le_right hD.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  refine ⟨C, hC, fun f hf => ?_⟩
  have hpoint (x : M) : finiteCovariantPointNorm g m f hf x ≤
      C * ‖finiteChartJetObservation K m f hf‖ := by
    obtain ⟨i, y, hy, rfl⟩ := hcover x
    apply (ha i f hf y hy).1.trans
    have hj : jetSum m (f ∘ (extChartAt I (K i).center).symm) y ≤
        (m + 1 : ℕ) * ‖finiteChartJetObservation K m f hf‖ := by
      apply (Finset.sum_le_sum (fun j hj => norm_iteratedFDeriv_le_finiteChartJetObservation
        K m f hf i y hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans_eq
      simp
    calc
      _ ≤ A i * ((m + 1 : ℕ) * ‖finiteChartJetObservation K m f hf‖) :=
        mul_le_mul_of_nonneg_left hj (hA i).le
      _ ≤ D * ((m + 1 : ℕ) * ‖finiteChartJetObservation K m f hf‖) :=
        mul_le_mul_of_nonneg_right (hiD i) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp only [C]; ring
  have hb : BddAbove (range (finiteCovariantPointNorm g m f hf)) :=
    ⟨C * ‖finiteChartJetObservation K m f hf‖, by rintro _ ⟨x, rfl⟩; exact hpoint x⟩
  have hle (x : M) := le_ciSup hb x
  refine ⟨hb, hle, Real.iSup_le hpoint (mul_nonneg hC.le (norm_nonneg _)), ?_⟩
  apply (norm_finiteChartJetObservation_le_iff K m f hf
    (mul_nonneg hC.le (finiteCovariantNorm_nonneg g m f hf))).mpr
  intro i y hy j hj
  calc
    _ ≤ jetSum m (f ∘ (extChartAt I (K i).center).symm) y := norm_jet_le_jetSum hj _ _
    _ ≤ A i * finiteCovariantPointNorm g m f hf ((extChartAt I (K i).center).symm y) :=
      (ha i f hf y hy).2
    _ ≤ A i * finiteCovariantNorm g m f hf := mul_le_mul_of_nonneg_left (hle _) (hA i).le
    _ ≤ C * finiteCovariantNorm g m f hf :=
      mul_le_mul_of_nonneg_right ((hiD i).trans hDC) (finiteCovariantNorm_nonneg _ _ _ _)

end FiniteCovariantComponents
