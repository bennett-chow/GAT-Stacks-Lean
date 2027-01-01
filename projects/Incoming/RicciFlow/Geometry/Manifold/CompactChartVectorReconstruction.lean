/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import RicciFlow.Geometry.Manifold.CompactChartDifferentials
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Compact-coordinate vector reconstruction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Compact scalar coordinates determine native vector fields and space-time regularity. -/
def compactChartVectorReconstructionContract (a : M) (V : TopologicalSpace.Opens M) : Prop :=
  let n := Module.finrank ℝ E
  let Eucl := EuclideanSpace ℝ (Fin n)
  let κ : M → Eucl := fun y => toEuclidean (extChartAt I a y)
  let e : Fin n → (y : M) → TangentSpace I y := fun i y =>
    (mvfderiv I κ y).inverse (EuclideanSpace.single i 1)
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
          (∑ i, (mfderiv I 𝓘(ℝ) (φ i) y v) • EuclideanSpace.single i 1) = v) ∧
    (∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (e i y)) (extChartAt I a).source) ∧
    (∀ i j, ∀ y ∈ W,
      mvfderiv I (φ j) y (e i y) = if j = i then 1 else 0) ∧
    (∀ y ∈ W, ∀ v : TangentSpace I y,
      ∑ i, (mvfderiv I (φ i) y v) • e i y = v) ∧
    (∀ (k : ℕ∞) (O : TopologicalSpace.Opens (ℝ × M)),
      (∀ p ∈ O, p.2 ∈ W) → ∀ J : (p : ℝ × M) → TangentSpace I p.2,
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) k
          (fun p => TotalSpace.mk' E p.2 (J p)) O ↔
        ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) k
          (fun p => mvfderiv I (φ i) p.2 (J p)) O)

/-- The compact scalar differentials determine vectors and joint space-time regularity. -/
theorem compact_chart_vector_reconstruction (a : M) (V : TopologicalSpace.Opens M)
    (ha : a ∈ V) : compactChartVectorReconstructionContract (I := I) a V := by
  classical
  unfold compactChartVectorReconstructionContract
  intro n Eucl κ e
  obtain ⟨χ, W, φ, hχ, haW, hWc, hWV, hWs, hχone, hφ, hφc, hd, hi⟩ :=
    compact_chart_differentials (I := I) a V ha
  let τ := trivializationAt E (TangentSpace I) a
  have hbase (y : M) (hy : y ∈ (extChartAt I a).source) : y ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hlin (y : M) (hy : y ∈ (extChartAt I a).source) (v : TangentSpace I y) :
      mvfderiv I κ y v = toEuclidean ((τ ⟨y, v⟩).2) := by
    have hyc : y ∈ (chartAt H a).source := by simpa only [extChartAt_source] using hy
    have hp := (toEuclidean (E := E)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (I := I) hyc).hasMFDerivAt
    have he : mvfderiv I κ y = (toEuclidean (E := E)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) y) := hp.mfderiv
    have ht := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hyc
    have hv := congrArg (fun L => L v) ht
    exact (congrArg (fun L => L v) he).trans
      (congrArg (toEuclidean (E := E))
        (hv.symm.trans (τ.continuousLinearMapAt_apply_of_mem ℝ (hbase y hy) v)))
  have hInv (y : M) (hy : y ∈ (extChartAt I a).source) :
      (mvfderiv I κ y).IsInvertible := by
    have hyc : y ∈ (chartAt H a).source := by simpa only [extChartAt_source] using hy
    have hp := (toEuclidean (E := E)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (I := I) hyc).hasMFDerivAt
    have he : mvfderiv I κ y = (toEuclidean (E := E)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) y) := hp.mfderiv
    rw [he]
    exact ContinuousLinearMap.IsInvertible.comp ⟨toEuclidean (E := E), rfl⟩
      (isInvertible_mfderiv_extChartAt hy)
  have hecoord (i : Fin n) (y : M) (hy : y ∈ (extChartAt I a).source) :
      (τ ⟨y, e i y⟩).2 = (toEuclidean (E := E)).symm (EuclideanSpace.single i 1) := by
    apply (toEuclidean (E := E)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hlin y hy]
    exact (hInv y hy).self_apply_inverse _
  refine ⟨χ, W, φ, hχ, haW, hWc, hWV, hWs, hχone, hφ, hφc, hd, hi, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [τ.contMDiffOn_section_iff (extChartAt_source I a ▸ (chartAt H a).open_source)
      (fun y hy => hbase y hy)]
    exact contMDiffOn_const.congr (fun y hy => hecoord i y hy)
  · intro i j y hy
    have he := (hd j y hy).2 (e i y)
    change mvfderiv I (φ j) y (e i y) = (mvfderiv I κ y (e i y)) j at he
    rw [he, (hInv y (hWs (subset_closure hy))).self_apply_inverse]
    simp only [PiLp.single_apply]
  · intro y hy v
    have he := (hi y hy).2 v
    change (mvfderiv I κ y).inverse
      (∑ i, (mvfderiv I (φ i) y v) • EuclideanSpace.single i 1) = v at he
    simpa only [map_sum, map_smul] using he
  · intro k O hO J
    let L : E ≃L[ℝ] (Fin n → ℝ) := (toEuclidean (E := E)).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
    let F : ℝ × M → TangentBundle I M := fun p => ⟨p.2, J p⟩
    have hm : MapsTo F (O : Set (ℝ × M)) τ.source := by
      intro p hp
      exact τ.mem_source.mpr (hbase p.2 (hWs (subset_closure (hO p hp))))
    have hc (i : Fin n) (p : ℝ × M) (hp : p ∈ O) :
        L ((τ (F p)).2) i = mvfderiv I (φ i) p.2 (J p) := by
      change toEuclidean ((τ ⟨p.2, J p⟩).2) i = _
      rw [← hlin p.2 (hWs (subset_closure (hO p hp)))]
      exact ((hd i p.2 (hO p hp)).2 (J p)).symm
    constructor
    · intro h i
      have hτ := (τ.contMDiffOn_iff hm).mp h
      have hL := L.toContinuousLinearMap.contMDiff.comp_contMDiffOn hτ.2
      exact (contMDiffOn_pi_space.mp hL i).congr (fun p hp => (hc i p hp).symm)
    · intro h
      have hL : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, Fin n → ℝ) k
          (fun p => L ((τ (F p)).2)) O :=
        contMDiffOn_pi_space.mpr (fun i => (h i).congr (fun p hp => hc i p hp))
      have hτ := L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hL
      apply (τ.contMDiffOn_iff hm).mpr
      refine ⟨contMDiffOn_snd, hτ.congr ?_⟩
      intro p _
      exact (L.symm_apply_apply _).symm

end DifferentialGeometry.Geometry
end
