/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import FactorChartInputs
import DifferentialGeometry.Analysis.Integration.Measure.NullImage

/-! # Construct component charts from local factorizations and rank drop -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

/-- Nullity in the original reference volume, allowing an arbitrary
ambient model E. A component which is inactive has no zero here. -/
theorem factor_positive {ι : Type*} {d : ℕ} (h : SmoothRiemannianMetric I G)
    {A : Form E G 2} {t : ι → Sc} (dim : Module.finrank ℂ E = d + 2)
    (data : ∀ p, nativeDiscFactorData (fun x i => t i x) A d p) (i : ι) :
    ∀ᵐ x ∂vol h, 0 < t i x := by
  classical
  let e : E ≃L[ℂ] Model (d + 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa [Model] using dim)
  rw [ae_iff]
  have op := isOpen_lt (continuous_const (y := (0 : ℝ))) (t i).contMDiff.continuous
  apply op.isClosed_compl.isCompact.measure_zero_of_nhdsWithin
  intro p _
  obtain ⟨c, a, ha, hp, h0, sub, _, inv, s, j, u, _, _, pos, fact, off, _⟩ := data p
  let f : E →ₗ[ℝ] ℂ :=
    ((coord d (j i)).toLinearMap.comp e.toLinearEquiv.toLinearMap).restrictScalars ℝ
  have proper : LinearMap.ker f ≠ ⊤ := by
    intro hh
    have he : e.symm (EuclideanSpace.single (j i) 1) ∈ LinearMap.ker f := by
      rw [hh]
      exact Submodule.mem_top
    change e (e.symm (EuclideanSpace.single (j i) 1)) (j i) = 0 at he
    simp at he
  let S := (e ⁻¹' Metric.ball 0 (2 * a)) ∩ (LinearMap.ker f : Set E)
  have null : modelHaar (E := E) S = 0 :=
    measure_mono_null inter_subset_right (Measure.addHaar_submodule _ _ proper)
  have diff : MDifferentiableOn I I (c.symm ∘ e) S := by
    intro x hx
    have hm := inv.contMDiffAt (c.open_target.mem_nhds (sub hx.1))
    exact (ComplexManifold.mdifferentiableAt_real_of_complex
      ((hm.mdifferentiableAt (by simp)).comp x (e.differentiable x).mdifferentiableAt)
      ).mdifferentiableWithinAt
  refine ⟨(c.symm ∘ e) '' S, ?_,
    riemannianVolumeMeasure_image_eq_zero_of_mdifferentiableOn h diff null⟩
  have ball : ∀ᶠ y in 𝓝 p, c y ∈ Metric.ball 0 (2 * a) :=
    (c.continuousAt hp).eventually (Metric.isOpen_ball.mem_nhds (by
      rw [h0]; exact Metric.mem_ball_self (by positivity)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ball,
    mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hp)] with y bad hy hs
  refine ⟨e.symm (c y), ⟨show e (e.symm (c y)) ∈ _ by rwa [e.apply_symm_apply], ?_⟩, by
    rw [Function.comp_apply, e.apply_symm_apply, c.left_inv hs]⟩
  change coord d (j i) (e (e.symm (c y))) = 0
  rw [e.apply_symm_apply]
  by_contra hn
  apply bad
  change 0 < t i y
  rw [← c.left_inv hs]
  dsimp only at fact off
  by_cases hi : i ∈ s
  · rw [fact i hi _ hy]
    exact mul_pos (pos i _ hy) (pow_pos (norm_pos_iff.mpr hn) 2)
  · rw [off i hi _ hy]
    exact pos i _ hy

end MMPCheck.Projective
end
