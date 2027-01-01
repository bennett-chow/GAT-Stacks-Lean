/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantHeatFamily
import RicciFlow.Analysis.Parabolic.LocalTensorRestart
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Parabolic.TimeL2Inclusion

/-! Uniform local restart for connection heat with a smooth potential
on any smooth metric path. The radius is independent of the initial datum. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Around each time of an arbitrary smooth metric and potential family,
one radius gives unique strong evolution for every nearby restart time
and every initial tensor in the natural Sobolev trace space. -/
theorem exists_local_strong_covariant_heat_restart_radius
    (g : ℝ → SmoothRiemannianMetric I M) (k : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ k k) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel k k ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel k k ℝ E)
        (fun x => TensorRSSpace k k I x))) (univ ×ˢ Icc 0 b)) (n : ℕ) {c : ℝ} (hc : c ∈ Icc 0 b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z T : ℝ, z ∈ Icc 0 b → dist z c < δ → 0 < T → T ≤ δ → z + T ≤ b →
      ∀ u0 : TensorHs (g c) 0 k ((n + 1 : ℕ) : ℝ),
      ∃! p, IsStrongCovariantHeatSolution (g c) (fun t => g (z + t)) k
        (fun t => V (z + t)) n T u0 p := by
  let A2 := fun t => covariantPrincipalPartHs (g c) (g t) k n -
    tensorScaleLaplacian (g := g c) (r := 0) (s := k) (n : ℝ)
  have h2 : ContinuousOn A2 (Icc 0 b) :=
    (covariantPrincipalPartHs_continuousOn_of_joint (g c) k n g hg).sub continuousOn_const
  have h1 := covariantHeatLowerOrderHs_continuousOn
    (g c) g k V (uniqueDiffOn_Icc hb) hg hV n
  have h2c : A2 c = 0 := by
    dsimp only [A2]
    rw [covariantPrincipalPartHs_self, sub_self]
  obtain ⟨δ, hδ, hδ1, hex⟩ := exists_local_tensor_restart_radius
    (g c) 0 k (n : ℝ) hc A2 (fun t => covariantHeatLowerOrderHs (g c) (g t) k n (V t)) h2 h1 h2c
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro z T hz hzc hT hTδ hzT u0
  let horder : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by norm_num
  let e := (Equiv.refl (timeH1 (TensorHs (g c) 0 k (n : ℝ)) T)).prodCongr
    (Equiv.ofBijective (timeL2Inclusion (g := g c) (r := 0) (s := k) (T := T) horder.le)
      (timeL2Inclusion_bijective_of_eq horder))
  let v0 := tensorHsInclusion (g := g c) (r := 0) (s := k)
    (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ)) u0
  apply (e.existsUnique_congr (fun p => ?_)).mpr (hex z T hz hzc hT hTδ hzT v0)
  have hi : tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) v0 =
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
        (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) u0 :=
    (tensorHsInclusion_trans_apply _ _ u0).symm
  have hl : timeL2Inclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) (e p).2 =
      timeL2Inclusion (by exact_mod_cast Nat.le_add_right n 2 :
        (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) p.2 := timeL2Inclusion_trans_apply _ _ p.2
  have heq :
      ((p.1.deriv : ℝ → TensorHs (g c) 0 k (n : ℝ)) =ᵐ[timeMeasure T]
        fun r => tensorScaleLaplacian (n : ℝ) ((e p).2 r) + A2 (z + r) ((e p).2 r) +
          covariantHeatLowerOrderHs (g c) (g (z + r)) k n (V (z + r))
            (tensorHsInclusion (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith) ((e p).2 r))) ↔
      ((p.1.deriv : ℝ → TensorHs (g c) 0 k (n : ℝ)) =ᵐ[timeMeasure T]
        fun r => covariantHeatHs (g c) (g (z + r)) k n (V (z + r)) (p.2 r)) := by
    apply Filter.eventually_congr
    have hcoe := (tensorHsInclusion (g := g c) (r := 0) (s := k) horder.le).coeFn_compLpL
       (p := 2) (μ := timeMeasure T) p.2
    change (e p).2 =ᵐ[timeMeasure T] _ at hcoe
    filter_upwards [hcoe] with r hr
    rw [hr, covariantHeatHs_eq_principal_add_lower, ← tensorHsInclusion_trans_apply]
    dsimp only [A2]
    rw [sub_apply]
    abel_nf
  constructor
  · intro hp
    exact ⟨hp.initial_trace.trans hi.symm, hl.trans hp.field_eq, heq.mpr hp.equation⟩
  · rintro ⟨hinit, hlink, he⟩
    exact ⟨hinit.trans hi, hl.symm.trans hlink, heq.mp he⟩

end RicciFlow.Analysis.Heat
