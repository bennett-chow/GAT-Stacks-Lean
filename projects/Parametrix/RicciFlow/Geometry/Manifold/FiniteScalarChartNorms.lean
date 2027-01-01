/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarMaximumNorm
import RicciFlow.Analysis.Manifold.FiniteChartCores

/-!
# Nested finite chart norms and the intrinsic maximum norm

One finite nested cover works at every derivative order. Both observation
norms compare to the actual maximum of intrinsic covariant tensor norms;
the constants are selected before the scalar function.
-/

set_option autoImplicit false
noncomputable section
open Set ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Every finite covering family of actual chart cores gives a norm uniformly
equivalent to the displayed intrinsic maximum norm, for exactly finite Cm inputs. -/
theorem exists_finiteCovariantMaximumNorm_observation_equivalence
    {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric I M)
    (K : ι → CompactPreferredChartCore I M)
    (hc : ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier) (m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
      finiteCovariantMaximumNorm g m f hf ≤ C * ‖finiteChartJetObservation K m f hf‖ ∧
      ‖finiteChartJetObservation K m f hf‖ ≤ C * finiteCovariantMaximumNorm g m f hf := by
  obtain ⟨A, hA, h⟩ := exists_finiteCovariantNorm_observation_equivalence g K hc m
  have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hAC : A ≤ A * (m + 1 : ℕ) := le_mul_of_one_le_right hA.le hm
  refine ⟨A * (m + 1 : ℕ), mul_pos hA (by positivity), fun f hf => ?_⟩
  obtain ⟨hmax, hsum⟩ := finiteCovariantMaximumNorm_equivalence g m f hf
  constructor
  · exact hmax.trans ((h f hf).2.2.1.trans
      (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)))
  · exact (h f hf).2.2.2.trans ((mul_le_mul_of_nonneg_left hsum hA.le).trans_eq
      (mul_assoc _ _ _).symm)

/-- One nested finite cover, independent of every derivative order, with both
actual chart norms equivalent to the same original intrinsic maximum norm.
The target jet spaces are the existing complete spaces of continuous fields. -/
theorem exists_nested_chart_norm_equivalence (g : SmoothRiemannianMetric I M) :
    ∃ S : Finset M, ∃ K L : {i // i ∈ S} → CompactPreferredChartCore I M,
      (∀ i, (K i).center = i.val ∧ (L i).center = i.val ∧
        (K i).carrier ⊆ interior (L i).carrier) ∧
      (∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' interior (K i).carrier) ∧
      ∀ m : ℕ, ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
        (finiteCovariantMaximumNorm g m f hf ≤ C * ‖finiteChartJetObservation K m f hf‖ ∧
          ‖finiteChartJetObservation K m f hf‖ ≤ C * finiteCovariantMaximumNorm g m f hf) ∧
        (finiteCovariantMaximumNorm g m f hf ≤ C * ‖finiteChartJetObservation L m f hf‖ ∧
          ‖finiteChartJetObservation L m f hf‖ ≤ C * finiteCovariantMaximumNorm g m f hf) := by
  classical
  obtain ⟨S, K, L, hKL, hc⟩ := exists_nested_preferred_chart_cores (I := I) (M := M)
  have hcK (x : M) : ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier := by
    obtain ⟨i, y, hy, he⟩ := hc x
    exact ⟨i, y, interior_subset hy, he⟩
  have hcL (x : M) : ∃ i, x ∈ (extChartAt I (L i).center).symm '' (L i).carrier := by
    obtain ⟨i, y, hy, he⟩ := hcK x
    refine ⟨i, y, interior_subset ((hKL i).2.2 hy), ?_⟩
    simpa only [(hKL i).1, (hKL i).2.1] using he
  refine ⟨S, K, L, hKL, hc, fun m => ?_⟩
  obtain ⟨A, hA, ha⟩ := exists_finiteCovariantMaximumNorm_observation_equivalence g K hcK m
  obtain ⟨B, hB, hb⟩ := exists_finiteCovariantMaximumNorm_observation_equivalence g L hcL m
  refine ⟨A + B, add_pos hA hB, fun f hf => ?_⟩
  have hAC : A ≤ A + B := le_add_of_nonneg_right hB.le
  have hBC : B ≤ A + B := le_add_of_nonneg_left hA.le
  exact ⟨⟨(ha f hf).1.trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)),
      (ha f hf).2.trans (mul_le_mul_of_nonneg_right hAC
        (finiteCovariantMaximumNorm_nonneg g m f hf))⟩,
    ⟨(hb f hf).1.trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _)),
      (hb f hf).2.trans (mul_le_mul_of_nonneg_right hBC
        (finiteCovariantMaximumNorm_nonneg g m f hf))⟩⟩

end FiniteCovariantComponents
