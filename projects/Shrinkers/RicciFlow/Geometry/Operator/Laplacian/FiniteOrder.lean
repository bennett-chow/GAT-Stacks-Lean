/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity
import RicciFlow.Analysis.Calculus.PartialDerivative.FiniteRegularity
import DifferentialGeometry.Geometry.Coordinates.Fields.LocalScalarRegularity

/-!
# Finite regularity of the canonical Laplacian

The actual Levi-Civita Laplacian loses exactly two finite derivatives on the
original open domain. The proof uses its checked local C2 coordinate identity;
it neither assumes smooth input nor replaces the input by a smooth germ.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The canonical Laplacian sends local C^(m+2) functions to local C^m functions
on the same open domain. -/
theorem contMDiffOn_laplacian_leviCivita_of_contMDiffOn_add_two
    (g : SmoothRiemannianMetric I M) (m : ℕ) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) (m + 2) f U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) m (laplacian (LeviCivita g) g f) U := by
  classical
  let : IsManifold I (m + 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hf2 : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U := hf.of_le (by simp)
  apply contMDiffOn_of_locally_contMDiffOn
  intro x hx
  let V := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hscalar : ContDiffOn ℝ (m + 2) (scalarOnE (I := I) x f) V :=
    scalarOnE_contDiffOn_of_contMDiffOn x hf
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ (m + 1) (partialDeriv i (scalarOnE (I := I) x f)) V := by
    apply contDiffOn_partialDeriv_of_isOpen hV (m + 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
      using hscalar
  have hsecond (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ m (partialDeriv i (partialDeriv j (scalarOnE (I := I) x f))) V :=
    contDiffOn_partialDeriv_of_isOpen hV m (hfirst j) i
  let F : E → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E), chartInvGramOnE g x i j y *
      (partialDeriv i (partialDeriv j (scalarOnE (I := I) x f)) y -
        ∑ k : Fin (Module.finrank ℝ E), chartChristoffel g x i j k y *
          partialDeriv k (scalarOnE (I := I) x f) y)
  have hF : ContDiffOn ℝ m F V := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    refine ((chartInvGramOnE_contDiffOn g x i j).mono inter_subset_left).of_le
      (by simp) |>.mul ((hsecond i j).sub ?_)
    apply ContDiffOn.sum
    intro k _
    have hΓ := chartChristoffel_contDiffOn_interior g x i j k
    rw [(isOpen_extChartAt_target (I := I) x).interior_eq] at hΓ
    exact ((hΓ.mono inter_subset_left).of_le (by simp)).mul
      ((hfirst k).of_le (by simp))
  refine ⟨(chartAt H x).source, (chartAt H x).open_source,
    mem_chart_source H x, ?_⟩
  have hmap : ContMDiffOn I 𝓘(ℝ, E) m (extChartAt I x)
      (U ∩ (chartAt H x).source) := contMDiffOn_extChartAt.mono inter_subset_right
  have hmaps : MapsTo (extChartAt I x) (U ∩ (chartAt H x).source) V := by
    intro y hy
    have hys : y ∈ (extChartAt I x).source := by simpa using hy.2
    exact ⟨(extChartAt I x).map_source hys, by
      simpa only [mem_preimage, (extChartAt I x).left_inv hys] using hy.1⟩
  refine (hF.contMDiffOn.comp hmap hmaps).congr ?_
  intro y hy
  simp only [Function.comp_apply]
  rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x hU hf2 hy.1 hy.2]
  simp only [F, chartHessianTensor_def, chartIteratedPartialDeriv_def,
    chartInvGramOnE_def]
  rw [(extChartAt I x).left_inv (by simpa using hy.2)]

/-- The global canonical Laplacian loses exactly two finite derivatives. -/
theorem contMDiff_laplacian_leviCivita_of_contMDiff_add_two
    (g : SmoothRiemannianMetric I M) (m : ℕ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (m + 2) f) :
    ContMDiff I 𝓘(ℝ, ℝ) m (laplacian (LeviCivita g) g f) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_laplacian_leviCivita_of_contMDiffOn_add_two g m isOpen_univ
    hf.contMDiffOn

end DifferentialGeometry.Geometry.Operator
