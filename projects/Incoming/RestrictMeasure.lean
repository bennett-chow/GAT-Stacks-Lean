/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PulledRatio
import OpenMeasure
import AtlasVolumes

/-! # Restrict the original adapted measure and all of its density tests -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
universe u
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type u} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

variable [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace U := borel U
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : BorelSpace V := ⟨rfl⟩

private theorem pull_adapted (b : V ≃ₘ⟮II, II⟯ U) (h : SmoothRiemannianMetric II U)
    (R : U → ℝ) (hc : Continuous R) :
    adaptedVolume (Diffeomorph.pullbackMetricCross h b) (R ∘ b) =
      (adaptedVolume h R).comap b := by
  have hb : MeasurableEmbedding (b : V → U) := b.toHomeomorph.measurableEmbedding
  have eq : (R ∘ b) ∘ b.symm = R := funext fun y => congrArg R (b.apply_symm_apply y)
  have hh := atlas_adapted_map b h (R ∘ b) (hc.comp b.continuous)
  rw [eq] at hh
  rw [← hh, hb.comap_map]

private theorem pull_open (D : TopologicalSpace.Opens U) [SigmaCompactSpace D]
    (b : V ≃ₘ⟮II, II⟯ D) (h : SmoothRiemannianMetric II U) (R : U → ℝ) (hc : Continuous R) :
    adaptedVolume (Diffeomorph.pullbackMetricCross (h.restrictOpen D) b)
        (R ∘ (Subtype.val : D → U) ∘ b) =
      (adaptedVolume h R).comap ((Subtype.val : D → U) ∘ b) := by
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  have hb : MeasurableEmbedding (b : V → D) := b.toHomeomorph.measurableEmbedding
  have hj : MeasurableEmbedding (Subtype.val : D → U) :=
    D.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have ho := open_measure D h R MeasurableEmbedding.id (adaptedVolume h R)
    (Measure.comap_id _).symm
  exact (pull_adapted b (h.restrictOpen D) (R ∘ Subtype.val)
    (hc.comp continuous_subtype_val)).trans ((congrArg (Measure.comap b) ho).trans
      (Measure.comap_comap (fun _ hs => hb.measurableSet_image.mpr hs) hj.injective
        (fun _ hs => hj.measurableSet_image.mpr hs) _))

omit [SigmaCompactSpace U] [SigmaCompactSpace V] in
private theorem pull_inner (D : TopologicalSpace.Opens U)
    (b : V ≃ₘ⟮II, II⟯ D) (h : SmoothRiemannianMetric II U) :
    nativeDiscPointIsometry (Diffeomorph.pullbackMetricCross (h.restrictOpen D) b)
      h ((Subtype.val : D → U) ∘ b) := by
  have hj : ContMDiff II II ∞ (Subtype.val : D → U) := contMDiff_subtype_val
  intro x v w
  rw [mfderiv_comp x (hj.mdifferentiable (by simp) _) (b.contMDiff.mdifferentiable (by simp) x),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply,
    mfderiv_subtype_val_apply, Diffeomorph.pullbackMetricCross_inner]
  rfl

/-- Simultaneous pullback of the metric, the all-chart law and the
factorial-normalized Borel measure. -/
theorem ratio_restriction : RatioRestriction X F U V := by
  intro j hj r Q E ℓ W d H C h R hs hℓ hp hr hc
  obtain ⟨_, D, e, _, he⟩ := hj
  let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II D.isOpen)
  let b : V ≃ₘ⟮II, II⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  have eq : (Subtype.val : D → U) ∘ b = j := funext he
  rw [← eq]
  refine ⟨_, pull_inner D b h, ?_, pull_open D b h R hc⟩
  have hv : ContMDiff IC IC ∞ (Subtype.val : D → U) := contMDiff_subtype_val
  exact pulled_ratio b e.contMDiff e.symm.contMDiff (r := r ∘ (Subtype.val : D → U))
    (sections_comp hs hv) hℓ (fun i x => hp i x.val) (open_ratio D hs hr)

end MMPCheck
end
