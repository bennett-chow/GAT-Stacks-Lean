/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.CubicalFaces
import HarmonicMaps.MeasureTheory.FacePyramidIntegral
import HarmonicMaps.MeasureTheory.CubicalFaceTrace
import HarmonicMaps.Analysis.Normed.CoordinateBounded

/-!
# Target preservation and outer traces of the literal cubical radial map

The actual pyramid Jacobian transfers face null sets. Signed inward slices
have the expected L2 limit on each fixed trimmed face. These measure facts
need no Sobolev witness or assumed edge compatibility.

Source: Chow--Jiang--Naber, Chapter3, V143 working revision,
`c:minimizing:cubical_radial_vector` and `e:minimizing:cubical_radial_outer_trace`.
-/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace DeGiorgi

/-- Face-a.e. target membership gives cube-a.e. target membership for the literal
radial representative. This is independent of Sobolev compatibility and uses
actual pyramid measure transfer. The target need not be measurable or closed. -/
theorem ae_cubeRadial_target_of_ae_faces {n : ℕ} {h : ℝ} (hh : 0 < h)
    {F : Type*} (Φ : EuclideanSpace ℝ (Fin (n + 2)) → F) (K : Set F)
    (hK : ∀ f : Fin (n + 2) × Bool,
      ∀ᵐ y ∂volume.restrict {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h},
        Φ ((fixedSignedFaceChart f.1 f.2).symm
          ((finSuccEquivProd (n + 1)).symm (h, y))) ∈ K) :
    ∀ᵐ x ∂volume.restrict {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h},
      Φ (cubeRadialProjection h x) ∈ K := by
  rw [← Measure.restrict_congr_set (iUnion_signedFacePyramid_ae_eq_openCube (n := n) h)]
  apply (ae_restrict_iUnion_iff (signedFacePyramid h) _).mpr
  intro f
  let C := {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}
  let e := finSuccEquivProd (n + 1)
  let A := fixedSignedFaceChart f.1 f.2
  let S := e ⁻¹' facePyramid h C
  have hC : MeasurableSet C := (isOpen_coordinateCube h (n + 1)).measurableSet
  have he : MeasurePreserving e (volume.restrict S)
      ((volume.prod volume).restrict (facePyramid h C)) := by
    simpa only [Measure.volume_eq_prod] using
      (measurePreserving_finSuccEquivProd (n + 1)).restrict_preimage_emb
        e.toHomeomorph.measurableEmbedding (facePyramid h C)
  have hp := (quasiMeasurePreserving_facePyramid_projection volume hh hC).ae (hK f)
  have hpE := he.quasiMeasurePreserving.ae hp
  have hA := A.measurePreserving.restrict_preimage_emb
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding S
  have hdom : A ⁻¹' S = signedFacePyramid h f :=
    preimage_facePyramid_fixedSignedFaceChart hh f
  rw [hdom] at hA
  have hAx := hA.quasiMeasurePreserving.ae hpE
  filter_upwards [hAx, ae_restrict_mem (isOpen_signedFacePyramid h f).measurableSet]
    with x hx hxS
  have hpoint : A.symm (e.symm (h, faceProjection h (A x))) =
      cubeRadialProjection h x := by
    ext i
    exact fixedSignedFace_radial_agreement hh f (fun z => z i) hxS
  change Φ (A.symm (e.symm (h, faceProjection h (A x)))) ∈ K at hx
  rwa [hpoint] at hx

end DeGiorgi
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-- Actual signed outer-face inward normal traces of the literal vector or
scalar radial representative, derived solely from the corresponding face L2 data. -/
theorem tendsto_eLpNorm_cubeRadial_signed_normal_slice_sub
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h)
    (Φ : EuclideanSpace ℝ (Fin (n + 2)) → F) (f : Fin (n + 2) × Bool)
    (hf : MemLp (fun y => Φ ((fixedSignedFaceChart f.1 f.2).symm
      ((finSuccEquivProd (n + 1)).symm (h, y)))) 2
      (volume.restrict {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h})) :
    Tendsto (fun s : ℝ => eLpNorm
      (fun y => Φ (cubeRadialProjection h ((fixedSignedFaceChart f.1 f.2).symm
        ((finSuccEquivProd (n + 1)).symm (h - s, y)))) -
        Φ ((fixedSignedFaceChart f.1 f.2).symm
          ((finSuccEquivProd (n + 1)).symm (h, y)))) 2
      (volume.restrict {y : EuclideanSpace ℝ (Fin (n + 1)) | ‖y.ofLp‖ ≤ h - δ}))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcube : {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h} =
      {y | ‖y.ofLp‖ < h} := by
    ext y
    simpa only [mem_ofPred_eq, Real.norm_eq_abs] using (pi_norm_lt_iff (x := y.ofLp) hh).symm
  rw [hcube] at hf
  have hlim := tendsto_eLpNorm_face_normal_slice_sub hh hδ hδh hf
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with s hs hsδ
  change 0 < s at hs
  apply eLpNorm_congr_ae
  have htrim : MeasurableSet
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ‖y.ofLp‖ ≤ h - δ} :=
    (isClosed_le (PiLp.continuous_ofLp 2 _).norm continuous_const).measurableSet
  filter_upwards [ae_restrict_mem htrim] with y hy
  rw [cubeRadialProjection_signed_normal_slice hh hδh hs hsδ f y hy]

end MeasureTheory
end
