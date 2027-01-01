/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.UniversalNormalizedRegularity
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling

/-!
# Entropy regularity at arbitrary physical times and scales

The normalized constant is chosen before the original manifold, time
domain, flow, kernel, spatial pole and physical scale. The proof rescales
the same actual kernel on the entire original inverse-affine domain.
The exact original curvature radius is multiplied back in `ENNReal`,
including when that radius is infinite.

This is the physical scaling step for Bamler I Theorem 10.2,
arXiv:2008.07093v3. The manifold model and universe remain fixed.
No dimension-only or disconnected-manifold extension is asserted here.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- One positive constant controls the original two-sided curvature radius
at every pole, physical time and positive spatial scale in the fixed model.
The Nash entropy uses the same full original kernel and reference time
`t - r²`. The hypothesis admits the past interval without truncating the
domain used to define the conclusion's curvature radius. -/
theorem exists_entropy_regularity_scale :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uH} I D)
        [CompactSpace F.M] [ConnectedSpace F.M],
        OrdConnected D.carrier →
        interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier →
        ∀ K : KernelFunction F.M,
          IsEvolvingHeatKernelOn F.S.base.metric D.carrier K →
          ∀ (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            ∀ p : F.M,
              -ε ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
              ENNReal.ofReal (ε * r) ≤ curvatureRadius F.S p t := by
  obtain ⟨ε, hε, hnormalized⟩ :=
    exists_normalized_entropy_regularity_scale.{u, uE, uH} (I := I)
  refine ⟨ε, hε, ?_⟩
  intro D F _ _ hinterval hregular hflow K hK t r hr hwindow p hN
  let τ := t - r ^ 2
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hr)
  have hτt : τ < t := by dsimp only [τ]; nlinarith [sq_pos_of_pos hr]
  have hτ : τ ∈ D.carrier := hwindow ⟨le_rfl, hτt.le⟩
  let Dhat := parabolicInterval D τ c hτ
  let Fhat := F.parabolicAt p τ c hc hτ
  let : CompactSpace Fhat.M := inferInstanceAs (CompactSpace F.M)
  let : ConnectedSpace Fhat.M := inferInstanceAs (ConnectedSpace F.M)
  let Khat := rescaledKernel (Module.finrank ℝ E) K c τ
  have htime : τ + 1 / c = t := by
    dsimp only [τ, c]
    rw [div_inv_eq_mul, one_mul]
    ring
  have hwindowhat : Icc (0 : ℝ) 1 ⊆ Dhat.carrier := by
    apply parabolicInterval_Icc_subset_carrier τ c hc hτ
    simpa only [zero_div, add_zero, htime] using hwindow
  have hKhat : IsEvolvingHeatKernelOn Fhat.S.base.metric Dhat.carrier Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc τ
  have hzero : c * (τ - τ) = 0 := by ring
  have hone : c * (t - τ) = 1 := by
    dsimp only [c, τ]
    rw [sub_sub_cancel, inv_mul_cancel₀ (sq_pos_of_pos hr).ne']
  have hentropy :
      pointedNashEntropy Fhat.S.base.metric Khat 0 1 Fhat.basepoint =
        pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p := by
    simpa only [hzero, hone] using! pointedNashEntropy_parabolic_rescale
      (hK τ t hτt hwindow) le_rfl hτt le_rfl c hc τ p
  have hnormalizedRadius := hnormalized Dhat Fhat
    (parabolicInterval_ordConnected hinterval τ c hc hτ)
    (parabolicInterval_interior_subset_regular hregular τ c hc hτ)
    (F.parabolicAt_isRicciFlowOn p hflow τ c hc hτ)
    hwindowhat Khat hKhat (hentropy.symm ▸ hN)
  have hsqrt : Real.sqrt c = r⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hradius :
      curvatureRadius Fhat.S Fhat.basepoint 1 =
        ENNReal.ofReal (r⁻¹) * curvatureRadius F.S p t := by
    change curvatureRadius (parabolicSolution F.S τ c hc hτ) p 1 = _
    rw [curvatureRadius_parabolicSolution, hsqrt]
    simp only [parabolicTime, htime]
  rw [hradius] at hnormalizedRadius
  calc
    ENNReal.ofReal (ε * r) = ENNReal.ofReal r * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul hr.le]
      congr 1
      ring
    _ ≤ ENNReal.ofReal r *
        (ENNReal.ofReal (r⁻¹) * curvatureRadius F.S p t) :=
      mul_le_mul_right hnormalizedRadius _
    _ = curvatureRadius F.S p t := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]

end RicciFlow.Bamler.Regularity
