/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarCovariantTensor
import RicciFlow.Geometry.Manifold.SmoothScalarDerivativeComparison

/-!
# Uniform intrinsic finite scalar norm comparison in genuine charts

The norm is the sum of the actual intrinsic Hilbert-Schmidt tensor norms
through the selected finite order. A pointwise smooth representative of the
same finite jet transfers the uniform smooth comparison without increasing
the regularity required of the original input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates FiniteJetBounds
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)

/-- The sum of genuine intrinsic scalar covariant tensor norms through m. -/
def finiteCovariantPointNorm (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) : ℝ :=
  ∑ j : Fin (m + 1), tensor0SFiberNorm g x (0 + j.val)
    (finiteScalarCovariantTensor g j.val f
      (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)) x)

/-- The intrinsic finite norm sum is nonnegative. -/
theorem finiteCovariantPointNorm_nonneg (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) :
    0 ≤ finiteCovariantPointNorm g m f hf x :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

/-- One smooth representative of the entire finite jet realizes the
intrinsic norm sum simultaneously at every included derivative order. -/
theorem finiteCovariantPointNorm_eq_representative (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (x : M) :
    finiteCovariantPointNorm g m f hf x =
      ∑ j ∈ Finset.range (m + 1), tensor0SFiberNorm g x (0 + j)
        (iterCov g 0 (Tensor0SField.fromScalarField ∞ (scalarJetRepresentative f hf x)
          (scalarJetRepresentative f hf x).contMDiff) j x) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply finiteScalarCovariantTensor_eq_of_jet
  intro k hk
  exact scalarJetRepresentative_spec f hf x x (mem_extChartAt_source x)
    (hk.trans (Nat.le_of_lt_succ j.isLt))

/-- One positive constant gives both directions of the intrinsic versus
ordinary finite jet norm comparison on a compact genuine metric chart.
The same constant precedes all scalar inputs of exactly class Cm. -/
theorem exists_finiteCovariantPointNorm_chart_equivalence
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f, ∀ y ∈ K,
      finiteCovariantPointNorm g m f hf ((extChartAt I p).symm y) ≤
        C * jetSum m (f ∘ (extChartAt I p).symm) y ∧
      jetSum m (f ∘ (extChartAt I p).symm) y ≤
        C * finiteCovariantPointNorm g m f hf ((extChartAt I p).symm y) := by
  classical
  choose A hA ha using fun j : ℕ =>
    SmoothScalarCovariantDerivatives.exists_covariant_chart_derivative_bounds g p hK hKt j
  let C := 1 + ∑ j ∈ Finset.range (m + 1), A j
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => (hA j).le))
  refine ⟨C, hC, fun f hf y hy => ?_⟩
  let x := (extChartAt I p).symm y
  let u := scalarJetRepresentative f hf x
  let N (j : ℕ) := tensor0SFiberNorm g x (0 + j)
    (iterCov g 0 (Tensor0SField.fromScalarField ∞ u u.contMDiff) j x)
  have hN (j : ℕ) : 0 ≤ N j := Real.sqrt_nonneg _
  have hpoint : finiteCovariantPointNorm g m f hf x = ∑ j ∈ Finset.range (m + 1), N j :=
    finiteCovariantPointNorm_eq_representative g m f hf x
  have hjet (j : ℕ) (hj : j ≤ m) :
      iteratedFDeriv ℝ j ((u : M → ℝ) ∘ (extChartAt I p).symm) y =
        iteratedFDeriv ℝ j (f ∘ (extChartAt I p).symm) y := by
    have h := scalarJetRepresentative_spec f hf x p ((extChartAt I p).map_target (hKt hy)) hj
    simpa only [x, (extChartAt I p).right_inv (hKt hy)] using h
  have hforward (j : ℕ) (hj : j ≤ m) :
      N j ≤ A j * jetSum m (f ∘ (extChartAt I p).symm) y := by
    have h := (ha j u y hy).1
    simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_extChartAt_target p) (hKt hy)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (hA j).le
    calc
      _ = jetSum j (f ∘ (extChartAt I p).symm) y := by
        apply Finset.sum_congr rfl
        intro k hk
        change ‖iteratedFDeriv ℝ k ((u : M → ℝ) ∘ (extChartAt I p).symm) y‖ = _
        rw [hjet k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj)]
      _ ≤ _ := jetSum_mono hj _ _
  have hreverse (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (f ∘ (extChartAt I p).symm) y‖ ≤
        A j * finiteCovariantPointNorm g m f hf x := by
    have h := (ha j u y hy).2
    simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_extChartAt_target p) (hKt hy)] at h
    change ‖iteratedFDeriv ℝ j ((u : M → ℝ) ∘ (extChartAt I p).symm) y‖ ≤ _ at h
    rw [hjet j hj] at h
    apply h.trans
    rw [hpoint]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hj 1))
        (fun k _ _ => hN k)) (hA j).le
  have hsum : (∑ j ∈ Finset.range (m + 1), A j) ≤ C := by dsimp only [C]; linarith
  constructor
  · rw [hpoint]
    calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), A j * jetSum m (f ∘ (extChartAt I p).symm) y :=
        Finset.sum_le_sum (fun j hj => hforward j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ ≤ C * jetSum m (f ∘ (extChartAt I p).symm) y := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hsum (jetSum_nonneg _ _ _)
  · calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), A j * finiteCovariantPointNorm g m f hf x :=
        Finset.sum_le_sum (fun j hj => hreverse j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ ≤ C * finiteCovariantPointNorm g m f hf x := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hsum (finiteCovariantPointNorm_nonneg _ _ _ _ _)

end FiniteCovariantComponents
