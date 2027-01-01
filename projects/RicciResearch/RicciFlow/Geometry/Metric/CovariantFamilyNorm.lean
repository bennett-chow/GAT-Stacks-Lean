/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation

/-!
# Joint regularity of a covariant tensor's moving norm

The inputs are smooth metric and tensor sections on a time set. Coordinate
regularity used internally is derived from those bundle sections. The coordinate
contraction argument generalizes the pinned normSq0S_jointContMDiffOn to an arbitrary
finite-dimensional normed model; no auxiliary inner product on the model is needed.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology Bundle BigOperators

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open scoped Matrix.Norms.Elementwise in
private theorem inverseGram_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (z : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) z p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet))
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartInvGramMatrix (I := I) (g p.1) z p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) := by
  let B := fun (p : ℝ × M) (k l : Fin (Module.finrank ℝ E)) =>
    chartGramMatrix (I := I) (g p.1) z p.2 k l
  have hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)) ∞ B
      (J ×ˢ (trivializationAt E (TangentSpace I) z).baseSet) := by
    exact contMDiffOn_pi_space.mpr fun k => contMDiffOn_pi_space.mpr (hgram k)
  intro p hp
  have hd : Matrix.det (B p) ≠ 0 := ne_of_gt (chartGramMatrix_det_pos (g p.1) z hp.2)
  exact (DifferentialGeometry.Analysis.contDiffAt_inv_of_entries
    (fun C : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) => C)
    (fun k l => (contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l)) hd i
      j).contMDiffAt.comp_contMDiffWithinAt p (hB p hp)

private theorem prodOpen_nhdsWithin {S : Set M} (hS : IsOpen S) {x₀ : M} (hx₀ : x₀ ∈ S)
    (J : Set ℝ) (t : ℝ) :
    J ×ˢ S ∈ 𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) := by
  have hset : (J ×ˢ (Set.univ : Set M)) ∩ ((fun p : ℝ × M => p.2) ⁻¹' S) = J ×ˢ S := by
    ext p
    simp [Set.mem_prod]
  have hopen : ((fun p : ℝ × M => p.2) ⁻¹' S) ∈ nhds ((t, x₀) : ℝ × M) :=
    (hS.preimage continuous_snd).mem_nhds hx₀
  have h := inter_mem_nhdsWithin (J ×ˢ (Set.univ : Set M)) (a := ((t, x₀) : ℝ × M)) hopen
  rwa [hset] at h

variable (g : ℝ → SmoothRiemannianMetric I M)

private theorem normSq_coords_contMDiffOn {J : Set ℝ} {s : ℕ}
    (A : ℝ → (x : M) → Tensor0SSpace s I x)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hA : ∀ (x₀ : M) (K : Fin s → Fin (Module.finrank ℝ E)) {t : ℝ}, t ∈ J →
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M =>
          A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (I := I) (g p.1) p.2 s (A p.1 p.2))
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  rintro ⟨t, x₀⟩ ⟨htJ, -⟩
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hqbase : x₀ ∈ e.baseSet := by
    rw [he]
    exact FiberBundle.mem_baseSet_trivializationAt' x₀
  have hnhd : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M) :=
    prodOpen_nhdsWithin e.open_baseSet hqbase J t
  have hsum : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        ∑ K : Fin s → Fin (Module.finrank ℝ E),
          ∑ L : Fin s → Fin (Module.finrank ℝ E),
            (∏ a : Fin s, chartInvGramMatrix (I := I) (g p.1) x₀ p.2 (K a) (L a)) *
              A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (K a) p.2) *
              A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (L a) p.2))
      (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) := by
    refine ContMDiffWithinAt.sum fun K _ => ContMDiffWithinAt.sum fun L _ => ?_
    have hinvAt : ∀ k l : Fin (Module.finrank ℝ E),
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => chartInvGramMatrix (I := I) (g p.1) x₀ p.2 k l)
          (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) :=
      fun k l => (inverseGram_contMDiffOn (I := I) g x₀ (hgram x₀) k l
        ((t, x₀) : ℝ × M) ⟨htJ, hqbase⟩).mono_of_mem_nhdsWithin hnhd
    have hAAt : ∀ N : Fin s → Fin (Module.finrank ℝ E),
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M =>
            A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (N a) p.2))
          (J ×ˢ (Set.univ : Set M)) ((t, x₀) : ℝ × M) :=
      fun N => hA x₀ N htJ
    exact ((ContMDiffWithinAt.prod fun a _ => hinvAt (K a) (L a)).mul (hAAt K)).mul (hAAt L)
  have heq : (fun p : ℝ × M => normSq0S (I := I) (g p.1) p.2 s (A p.1 p.2))
      =ᶠ[𝓝[J ×ˢ (Set.univ : Set M)] ((t, x₀) : ℝ × M)]
      fun p : ℝ × M =>
        ∑ K : Fin s → Fin (Module.finrank ℝ E),
          ∑ L : Fin s → Fin (Module.finrank ℝ E),
            (∏ a : Fin s, chartInvGramMatrix (I := I) (g p.1) x₀ p.2 (K a) (L a)) *
              A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (K a) p.2) *
              A p.1 p.2 (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (L a) p.2) := by
    filter_upwards [hnhd] with p hp
    have hpb : p.2 ∈ e.baseSet := hp.2
    rw [normSq0S_eq_coord (I := I) (g p.1) p.2 s (chartBasisFamily (I := I) x₀ hpb)
      (fun k l => chartInvGramMatrix (I := I) (g p.1) x₀ p.2 k l)
      (chartInvGram_inverse (I := I) (g p.1) x₀ hpb) (A p.1 p.2)]
    unfold coordInner0S
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
    rw [tensor0SComponent_apply, tensor0SComponent_apply]
    have hbas : ∀ N : Fin s → Fin (Module.finrank ℝ E),
        (fun a : Fin s => (chartBasisFamily (I := I) x₀ hpb) (N a)) =
          fun a : Fin s => chartBasisVecFiber (I := I) x₀ (N a) p.2 := by
      intro N
      funext a
      exact chartBasisFamily_apply (I := I) x₀ hpb (N a)
    rw [hbas K, hbas L]
  exact hsum.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨htJ, Set.mem_univ x₀⟩)


/-- Joint smoothness of the actual squared norm under a moving metric. -/
theorem normSq_covariant_family_contMDiffOn
    {J : Set ℝ} {k : ℕ} (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → ∀ x : M, Tensor0SSpace k I x)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun p : ℝ × M => (⟨p.2, A p.1 p.2⟩ : TotalSpace (Tensor0SModel k ℝ E)
        (fun x => Tensor0SSpace k I x))) (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 k (A p.1 p.2))
      (J ×ˢ (univ : Set M)) := by
  apply normSq_coords_contMDiffOn (I := I) (M := M) g A
    (fun z => chartGramMatrix_joint_contMDiffOn (I := I) g J hg z)
  intro z slots r hr
  apply TensorMultilinear.contMDiffWithinAt_section_apply_base k Prod.snd
    contMDiffWithinAt_snd (fun p => A p.1 p.2) (hA (r, z) ⟨hr, mem_univ z⟩)
    (fun i p => chartBasisVecFiber z (slots i) p.2)
  intro i
  have hs := (chartBasisVec_contMDiffOn (I := I) z (slots i) z
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) z)).contMDiffAt
      ((trivializationAt E (TangentSpace I) z).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) z))
  have hproj : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) :=
    contMDiff_snd
  exact hs.comp_contMDiffWithinAt (r, z) (hproj (r, z)).contMDiffWithinAt

end RicciFlow.Geometry.Metric
