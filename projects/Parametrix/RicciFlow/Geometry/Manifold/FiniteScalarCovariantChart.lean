/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteCovariantNormComparison
import RicciFlow.Geometry.Manifold.SmoothScalarCovariantDerivatives

/-!
# Finite scalar covariant components in genuine metric charts

The finite coordinate recurrence is instantiated with the actual Levi-Civita
Christoffel symbols and canonical chart basis. On smooth functions it is
exactly the pinned intrinsic iterated covariant derivative. Its finite-order
regularity and bounds require only the corresponding finite scalar input.
This module does not yet assert a global intrinsic finite-Cm norm comparison.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates FiniteJetBounds
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The canonical chart recurrence of the actual metric connection applied
to an unbundled scalar function, at any finite order. -/
def finiteScalarChartComponent (g : SmoothRiemannianMetric I M) (p : M)
    (m : ℕ) (f : M → ℝ) : E → (Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E) → ℝ :=
  coordinateIterate (chartModelBasis E) (fun y i j k => chartChristoffel g p i j k y)
    (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y)) m

omit [T2Space M] in
/-- Genuine finite scalar regularity supplies the exact remaining number
of derivatives of every metric chart covariant component. -/
theorem contDiffOn_finiteScalarChartComponent
    (g : SmoothRiemannianMetric I M) (p : M) {m q : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (m + q : ℕ) f)
    (a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E) :
    ContDiffOn ℝ q (fun y => finiteScalarChartComponent g p m f y a)
      (extChartAt I p).target := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  exact contDiffOn_coordinateIterate (isOpen_extChartAt_target p) (chartModelBasis E)
    (fun y i j k => chartChristoffel g p i j k y) _ m q
    (fun i j k => (hΓ i j k).of_le (by simp))
    (fun _ => (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn) a

/-- The finite recurrence agrees exactly with the actual pinned intrinsic
iterated Levi-Civita derivative whenever the input is smooth. -/
theorem finiteScalarChartComponent_eq_smooth
    (g : SmoothRiemannianMetric I M) (p : M) (f : C^∞⟮I, M; ℝ⟯) (m : ℕ) :
    ∀ y ∈ (extChartAt I p).target, ∀ a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E,
      finiteScalarChartComponent g p m f y a =
        SmoothScalarCovariantDerivatives.chartComponent g p m f y a := by
  classical
  induction m with
  | zero =>
    intro y _ a
    exact (SmoothScalarCovariantDerivatives.chartComponent_zero g p f y a).symm
  | succ m ih =>
    intro y hy a
    have he : (fun z => finiteScalarChartComponent g p m f z (Fin.tail a)) =ᶠ[𝓝 y]
        (fun z => SmoothScalarCovariantDerivatives.chartComponent g p m f z (Fin.tail a)) :=
      eventually_of_mem ((isOpen_extChartAt_target (I := I) p).mem_nhds hy)
        (fun z hz => ih z hz (Fin.tail a))
    unfold finiteScalarChartComponent
    rw [coordinateIterate_succ, SmoothScalarCovariantDerivatives.chartComponent_succ g p m f hy a]
    change fderiv ℝ (fun z => finiteScalarChartComponent g p m f z (Fin.tail a)) y
        (chartModelBasis E (a 0)) - _ = _
    rw [he.fderiv_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [show coordinateIterate (chartModelBasis E)
      (fun z i j k => chartChristoffel g p i j k z)
      (fun z (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm z)) m y
        (Function.update (Fin.tail a) j k) =
      SmoothScalarCovariantDerivatives.chartComponent g p m f y
        (Function.update (Fin.tail a) j k) from ih y hy _]

omit [T2Space M] in
/-- On each compact genuine metric chart, one constant controls the full
finite component-derivative family by the same total order of scalar chart
jets. No smoothness beyond m+q is required of the input function. -/
theorem exists_finiteScalarChartComponent_jet_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (m q : ℕ) :
    ∃ C ≥ 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (m + q : ℕ) f →
      ∀ y ∈ K, ∀ a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E, ∀ k ≤ q,
        ‖iteratedFDeriv ℝ k (fun z => finiteScalarChartComponent g p m f z a) y‖ ≤
          C * jetSum (m + q) (fun z => f ((extChartAt I p).symm z)) y := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  obtain ⟨C, hC, h⟩ := exists_coordinateIterate_jet_bound (isOpen_extChartAt_target p) hK hKt
    (chartModelBasis E) (fun y i j k => chartChristoffel g p i j k y) hΓ m q
  exact ⟨C, hC, fun f hf => h _
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn⟩

omit [T2Space M] in
/-- Both finite chart norms are equivalent for actual Cm scalar functions
on a compact subset of a genuine Levi-Civita chart, with no surplus input
regularity and one constant chosen before the input. -/
theorem exists_finiteScalarChartComponent_norm_equivalence
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m f → ∀ y ∈ K,
      (∑ j ∈ Finset.range (m + 1), ∑ a : Fin (0 + j) → CoordinateIdx (𝕜 := ℝ) E,
        ‖finiteScalarChartComponent g p j f y a‖) ≤
          C * jetSum m (fun z => f ((extChartAt I p).symm z)) y ∧
      jetSum m (fun z => f ((extChartAt I p).symm z)) y ≤
        C * ∑ j ∈ Finset.range (m + 1), ∑ a : Fin (0 + j) → CoordinateIdx (𝕜 := ℝ) E,
          ‖finiteScalarChartComponent g p j f y a‖ := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  obtain ⟨C, hC, h⟩ := exists_coordinate_covariant_norm_equivalence
    (isOpen_extChartAt_target p) hK hKt (chartModelBasis E)
    (fun y i j k => chartChristoffel g p i j k y) hΓ m
  exact ⟨C, hC, fun f hf => h _
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn⟩

end FiniteCovariantComponents
