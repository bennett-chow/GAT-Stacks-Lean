/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Submanifold.IsometricImmersion
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.NeighborhoodRetraction
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-!
# Scalar extension from a compact isometrically embedded target

The actual retraction differential preserves the intrinsic norm on its fixed
ambient directions. A constructed compact smooth scalar extension inherits
the intrinsic directional bound. Its ambient operator bound is used only for
composition and is not asserted independent of the embedding.
-/

section
noncomputable section
open Function Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem fderiv_comp_manifold_apply
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {r : A → M} {f : M → B} {z : A}
    (hr : MDifferentiableAt 𝓘(ℝ, A) I r z)
    (hf : MDifferentiableAt I 𝓘(ℝ, B) f (r z)) (w : A) :
    fderiv ℝ (f ∘ r) z w =
      mfderiv I 𝓘(ℝ, B) f (r z) (mfderiv 𝓘(ℝ, A) I r z w) := by
  have h := mfderiv_comp z hf hr
  rw [mfderiv_eq_fderiv] at h
  have hw := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (r z))
    (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))) h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using! hw

namespace IsRiemannianIsometricImmersion

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {g : SmoothRiemannianMetric I M} {e : M → F}

/-- On a vector fixed by the actual ambient retraction differential, its
preimage under the retraction differential has exactly the ambient norm.
No orthogonality of the retraction or ambient operator bound is needed. -/
theorem sqrt_inner_mfderiv_retraction_eq_norm_of_fixed
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    {r : F → M} {z : F} (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    (w : F) (hw : fderiv ℝ (e ∘ r) z w = w) :
    Real.sqrt (g.inner (r z) (mfderiv 𝓘(ℝ, F) I r z w)
      (mfderiv 𝓘(ℝ, F) I r z w)) = ‖w‖ := by
  have hchain : fderiv ℝ (e ∘ r) z w =
      mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z w) :=
    fderiv_comp_manifold_apply hr (he.contMDiff.mdifferentiableAt (by simp)) w
  have himage : mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z w) = w :=
    hchain.symm.trans hw
  have hmetric := he.inner_map (r z)
    (mfderiv 𝓘(ℝ, F) I r z w) (mfderiv 𝓘(ℝ, F) I r z w)
  change inner ℝ
      (show F from mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z w))
      (show F from mfderiv I 𝓘(ℝ, F) e (r z) (mfderiv 𝓘(ℝ, F) I r z w)) = _ at hmetric
  rw [himage, real_inner_self_eq_norm_sq] at hmetric
  rw [← hmetric, Real.sqrt_sq (norm_nonneg w)]

/-- An intrinsic scalar differential bound transfers to the ordinary
derivative of the actual retraction composition, on retraction-fixed vectors. -/
private theorem abs_fderiv_comp_retraction_le_of_fixed
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    {r : F → M} {z : F} (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f (r z)) {L : ℝ}
    (hbound : ∀ v : TangentSpace I (r z),
      |(show ℝ from mfderiv I 𝓘(ℝ) f (r z) v)| ≤ L * Real.sqrt (g.inner (r z) v v))
    (w : F) (hw : fderiv ℝ (e ∘ r) z w = w) :
    |fderiv ℝ (f ∘ r) z w| ≤ L * ‖w‖ := by
  rw [fderiv_comp_manifold_apply hr hf w]
  have h := hbound (mfderiv 𝓘(ℝ, F) I r z w)
  rw [he.sqrt_inner_mfderiv_retraction_eq_norm_of_fixed hr w hw] at h
  exact h

/-- At an actual embedded target point, an ambient extension agreeing near
that point with the scalar retraction composition inherits its intrinsic
bound. The left inverse is used to retain the same target point p. -/
private theorem abs_fderiv_extension_le_of_retraction
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    {r : F → M} (hleft : LeftInverse r e) (p : M)
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r (e p))
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f p) {L : ℝ}
    (hbound : ∀ v : TangentSpace I p,
      |(show ℝ from mfderiv I 𝓘(ℝ) f p v)| ≤ L * Real.sqrt (g.inner p v v))
    {T : F → ℝ} (hT : T =ᶠ[𝓝 (e p)] f ∘ r)
    (w : F) (hw : fderiv ℝ (e ∘ r) (e p) w = w) :
    |fderiv ℝ T (e p) w| ≤ L * ‖w‖ := by
  rw [hT.fderiv_eq]
  apply he.abs_fderiv_comp_retraction_le_of_fixed hr
  · simpa only [hleft p] using hf
  · rw [hleft p]
    exact hbound
  · exact hw

end IsRiemannianIsometricImmersion
end DifferentialGeometry.Geometry
end

end

noncomputable section
open Function Filter Manifold Set
open scoped ContDiff Manifold Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [Nonempty N]
  {n : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin n)

/-- Construct the actual compact ambient extension and its directional
bound from an intrinsic scalar differential bound and a genuine compact
isometric embedding. The neighborhood retraction is also constructed. -/
theorem IsRiemannianIsometricImmersion.exists_compact_scalar_extension
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {L : ℝ≥0}
    (hdf : ∀ p (w : TangentSpace I p),
      |(show ℝ from mfderiv I 𝓘(ℝ) f p w)| ≤ (L : ℝ) * Real.sqrt (g.inner p w w)) :
    ∃ (r : F → N) (U : Set F) (T : F → ℝ) (C : ℝ),
      IsOpen U ∧ range e ⊆ U ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ r U ∧
      LeftInverse r e ∧ ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      T =ᶠ[𝓝ˢ (range e)] f ∘ r ∧ 0 ≤ C ∧ (∀ y, ‖fderiv ℝ T y‖ ≤ C) ∧
      (∀ p, T (e p) = f p) ∧
      ∀ p w, fderiv ℝ (e ∘ r) (e p) w = w →
        |fderiv ℝ T (e p) w| ≤ (L : ℝ) * ‖w‖ := by
  obtain ⟨r, U, hU, heU, hr, hleft⟩ :=
    exists_smooth_neighborhood_retraction he.contMDiff hemb
      (he.isImmersion.mfderiv_injective (by simp))
  have hK : IsCompact (range e) := isCompact_range he.continuous
  have hfr : ContDiffOn ℝ ∞ (f ∘ r) U :=
    (hf.comp_contMDiffOn hr).contDiffOn
  obtain ⟨T, hT, hTc, hTeq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      hK hU heU hfr
  obtain ⟨C, hC⟩ := (hT.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hTc.fderiv (𝕜 := ℝ))
  have hnear (p : N) : T =ᶠ[𝓝 (e p)] f ∘ r :=
    hTeq.filter_mono (nhds_le_nhdsSet (mem_range_self p))
  refine ⟨r, U, T, max C 0, hU, heU, hr, hleft, hT, hTc, hTeq,
    le_max_right _ _, fun y => (hC y).trans (le_max_left _ _), ?_, ?_⟩
  · intro p
    exact (hnear p).eq_of_nhds.trans (congrArg f (hleft p))
  · intro p w hw
    exact he.abs_fderiv_extension_le_of_retraction hleft p
      ((hr.contMDiffAt (hU.mem_nhds (heU (mem_range_self p)))).mdifferentiableAt
        (by simp))
      (hf.mdifferentiableAt (by simp)) (hdf p) (hnear p) w hw

end DifferentialGeometry.Geometry

end
