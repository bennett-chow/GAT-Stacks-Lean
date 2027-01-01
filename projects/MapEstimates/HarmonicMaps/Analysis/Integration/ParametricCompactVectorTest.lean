/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import DifferentialGeometry.Bundle.SmoothScalarGerm
import DifferentialGeometry.Topology.VectorField.Transport
import DifferentialGeometry.Topology.VectorField.Pushforward

import HarmonicMaps.Analysis.Integration.OrthonormalParametricDensitySmoothness

/-!
# Compact weighted vector tests in an actual parametrization

A compact scalar test divided by the positive metric density multiplies the
actual pushforward of a constant coordinate vector. The resulting field is
smooth on the original manifold and has compact support inside the chart image.
The divergence identity is a separate obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An actual compactly supported test field realizes the Jacobian-weighted
pushforward of any constant coordinate vector. -/
theorem exists_compact_parametric_vector_test
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (b : OrthonormalBasis ι ℝ E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Ψ.source) (w : E) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      HasCompactSupport X ∧ tsupport X ⊆ Ψ '' tsupport φ ∧
      (∀ z ∈ Ψ.source,
        X (Ψ z) = (φ z / orthonormalParamDensity g Ψ b z) •
          mfderiv 𝓘(ℝ, E) I Ψ z w) ∧ tsupport X ⊆ Ψ.target := by
  obtain ⟨h, hh, hhc, hval, hts, hsource, _hzero⟩ :=
    exists_compact_parametric_density_weight g Ψ b hφ hcφ hsφ
  let V : ∀ q : M, TangentSpace I q :=
    _root_.VectorField.mpullback I 𝓘(ℝ, E) Ψ.symm (fun _ => w)
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun z => (⟨z, w⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := w) (x := z) (I := 𝓘(ℝ, E)) (n := ∞))
  have hV : ContMDiffOn I I.tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle I M)) Ψ.target :=
    VectorField.contMDiffOn_mpullback_partialDiffeomorph Ψ.symm
      (by simp) hw.contMDiffOn
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun q => h q • V q,
      hh.contMDiffOn.smul_section_of_tsupport Ψ.open_target hsource hV⟩
  have hXh : tsupport X ⊆ tsupport h := tsupport_smul_subset_left h V
  refine ⟨X, hhc.of_isClosed_subset (isClosed_tsupport _) hXh,
    hts ▸ hXh, ?_, hXh.trans hsource⟩
  intro z hz
  change h (Ψ z) • V (Ψ z) = _
  rw [hval z hz]
  congr 1
  exact VectorField.mpullback_symm_partialDiffeomorph_apply Ψ
    (by norm_num) (fun _ => w) hz

end DifferentialGeometry.Integral.Measure
end
