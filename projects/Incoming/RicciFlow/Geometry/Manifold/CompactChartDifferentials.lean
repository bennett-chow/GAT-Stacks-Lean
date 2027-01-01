/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import DifferentialGeometry.Topology.Manifold.BumpFunction.Nested
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Compact chart differentials on the original carrier -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Actual compact scalar coordinates recover every tangent vector on a smaller native chart. -/
def compactChartDifferentialsContract (a : M) (V : TopologicalSpace.Opens M) : Prop :=
  let n := Module.finrank ℝ E
  let Eucl := EuclideanSpace ℝ (Fin n)
  let κ : M → Eucl := fun y => toEuclidean (extChartAt I a y)
  ∃ (χ : SmoothBumpFunction I a) (W : TopologicalSpace.Opens M)
    (φ : Fin n → C^∞⟮I, M; ℝ⟯),
    tsupport (χ : M → ℝ) ⊆ (V : Set M) ∧
    a ∈ W ∧ IsCompact (closure (W : Set M)) ∧
    closure (W : Set M) ⊆ (V : Set M) ∧
    closure (W : Set M) ⊆ (extChartAt I a).source ∧
    (∀ y ∈ closure (W : Set M), χ y = 1) ∧
    (∀ i y, φ i y = χ y * κ y i) ∧
    (∀ i, HasCompactSupport (φ i : M → ℝ) ∧ tsupport (φ i : M → ℝ) ⊆ (V : Set M)) ∧
    (∀ i, ∀ y ∈ W, φ i y = κ y i ∧
      ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ) (φ i) y v = (mvfderiv I κ y v) i) ∧
    (∀ y ∈ W, (mvfderiv I κ y).IsInvertible ∧
      ∀ v : TangentSpace I y,
        (mvfderiv I κ y).inverse
          (∑ i, (mfderiv I 𝓘(ℝ) (φ i) y v) • EuclideanSpace.single i 1) = v)

/-- Compact scalar coordinates recover tangent vectors by the actual chart derivative. -/
theorem compact_chart_differentials (a : M) (V : TopologicalSpace.Opens M) (ha : a ∈ V) :
    compactChartDifferentialsContract (I := I) a V := by
  classical
  unfold compactChartDifferentialsContract
  intro n Eucl κ
  obtain ⟨χ, _, hχV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) a).mem_iff.mp
    (V.isOpen.mem_nhds ha)
  obtain ⟨ρ, hρ⟩ := χ.exists_tsupport_subset_interior_one
  let W : TopologicalSpace.Opens M :=
    ⟨Function.support (ρ : M → ℝ), isOpen_ne_fun ρ.continuous continuous_const⟩
  have hWone (y : M) (hy : y ∈ closure (W : Set M)) : χ y = 1 :=
    show y ∈ {p : M | χ p = 1} from interior_subset (hρ hy).1
  have hWs (y : M) (hy : y ∈ closure (W : Set M)) :
      y ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source] using (hρ hy).2
  have hκ : ContMDiffOn I 𝓘(ℝ, Eucl) ∞ κ (chartAt H a).source :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  let e : Fin n → Eucl →L[ℝ] ℝ := fun i => PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hcoord (i : Fin n) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y => κ y i) (chartAt H a).source :=
    (e i).contMDiff.comp_contMDiffOn hκ
  let φ : Fin n → C^∞⟮I, M; ℝ⟯ := fun i =>
    ⟨fun y => χ y * κ y i, χ.contMDiff_smul (hcoord i)⟩
  have hnear (i : Fin n) (y : M) (hy : y ∈ W) :
      (φ i : M → ℝ) =ᶠ[𝓝 y] (fun z => κ z i) := by
    filter_upwards [W.isOpen.mem_nhds hy] with z hz
    change χ z * κ z i = κ z i
    rw [hWone z (subset_closure hz), one_mul]
  have hd (i : Fin n) (y : M) (hy : y ∈ W) (v : TangentSpace I y) :
      mfderiv I 𝓘(ℝ) (φ i) y v = (mvfderiv I κ y v) i := by
    have hys : y ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using hWs y (subset_closure hy)
    have hk := (hκ.contMDiffAt ((chartAt H a).open_source.mem_nhds hys)).mdifferentiableAt
      (by simp)
    have hp := (e i).hasFDerivAt.hasMFDerivAt.comp y hk.hasMFDerivAt
    have he := congrArg (fun L => L v)
      ((hnear i y hy).mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
    exact he.trans (congrArg (fun L => L v) hp.mfderiv)
  have hi (y : M) (hy : y ∈ W) : (mvfderiv I κ y).IsInvertible := by
    have hys := hWs y (subset_closure hy)
    have hyc : y ∈ (chartAt H a).source := by simpa only [extChartAt_source] using hys
    have hp := (toEuclidean (E := E)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (I := I) hyc).hasMFDerivAt
    have he : mvfderiv I κ y = (toEuclidean (E := E)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) y) := hp.mfderiv
    rw [he]
    exact ContinuousLinearMap.IsInvertible.comp ⟨toEuclidean (E := E), rfl⟩
      (isInvertible_mfderiv_extChartAt hys)
  refine ⟨χ, W, φ, hχV, ?_, ρ.hasCompactSupport, ?_, hWs, hWone, ?_, ?_, ?_, ?_⟩
  · change ρ a ≠ 0
    rw [ρ.eq_one]
    exact one_ne_zero
  · intro y hy
    apply hχV
    apply subset_tsupport
    change χ y ≠ 0
    rw [hWone y hy]
    exact one_ne_zero
  · intro i y
    rfl
  · intro i
    refine ⟨χ.hasCompactSupport.mul_right, ?_⟩
    exact tsupport_mul_subset_left.trans hχV
  · intro i y hy
    exact ⟨(hnear i y hy).eq_of_nhds, hd i y hy⟩
  · intro y hy
    refine ⟨hi y hy, ?_⟩
    intro v
    have hd' (i : Fin n) : mvfderiv I (φ i) y v = (mvfderiv I κ y v) i := hd i y hy v
    have he : (∑ i : Fin n, (mvfderiv I (φ i) y v) • EuclideanSpace.single i 1) =
        mvfderiv I κ y v := by
      simp_rw [hd']
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (mvfderiv I κ y v)
    change (mvfderiv I κ y).inverse
      (∑ i : Fin n, (mvfderiv I (φ i) y v) • EuclideanSpace.single i 1) = v
    rw [he]
    exact (hi y hy).inverse_apply_self v

end DifferentialGeometry.Geometry
end
