/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.MetricChartDifferential
import HarmonicMaps.Analysis.InnerProductSpace.TangentCoordinates
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # One tangent inverse with old and updated original-distance bounds

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- One actual tangent-coordinate inverse simultaneously gives an ambient
projection with arbitrarily small metric loss and the sharp local parameter
speed of a second physical map. The branch is the original image of the
source restriction of this same inverse, not a newly chosen graph. -/
theorem exists_tangent_coordinates_original_distance_bounds_with_old_speed [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f h : P → M} {a : P}
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hh : ContMDiffAt 𝓘(ℝ, P) I 1 h a)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    {L K C : ℝ≥0} (hLK : L < K) (hC : 1 < C)
    (hbound : ∀ v : P,
      Real.sqrt (g.inner (h a) (mfderiv 𝓘(ℝ, P) I h a v)
        (mfderiv 𝓘(ℝ, P) I h a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v))) :
    let chi : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun q => metricChartEuclideanEquiv g (f a) (extChartAt I (f a) q)
    let F : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := chi ∘ f
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      (fderiv ℝ F a).toLinearMap.range
    let pi : M → T := fun q => T.orthogonalProjectionOnto (chi q - chi (f a))
    ∃ e : OpenPartialHomeomorph P T,
      (∀ x, e x = pi (f x)) ∧ a ∈ e.source ∧ (0 : T) ∈ e.target ∧
      e.symm 0 = a ∧ ContDiffAt ℝ 1 e.symm 0 ∧
      HasFDerivAt (fun v => F (e.symm v)) T.subtypeL 0 ∧
      ∃ U : Set T, IsOpen U ∧ (0 : T) ∈ U ∧ U ⊆ e.target ∧
        ∃ W : TopologicalSpace.Opens M,
          f a ∈ W ∧ (W : Set M) ⊆ (chartAt H (f a)).source ∧
          (∀ x ∈ W, ∀ y ∈ W,
            edist (pi x) (pi y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
          (∀ v ∈ U, f (e.symm v) ∈ W ∧ pi (f (e.symm v)) = v) ∧
          (∀ v ∈ U, ∀ w ∈ U,
            riemannianEDistOf g (h (e.symm v)) (h (e.symm w)) ≤
              (K : ℝ≥0∞) * edist v w) ∧
          (∀ v ∈ U, ∀ w ∈ U,
            riemannianEDistOf g (f (e.symm v)) (f (e.symm w)) ≤
              ((2 * C : ℝ≥0) : ℝ≥0∞) * edist v w) ∧
          f '' (e.source ∩ e ⁻¹' U) = (fun v => f (e.symm v)) '' U := by
  let chi : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun q => metricChartEuclideanEquiv g (f a) (extChartAt I (f a) q)
  let F : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := chi ∘ f
  let G : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun x => metricChartEuclideanEquiv g (h a) (extChartAt I (h a) (h x))
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fderiv ℝ F a).toLinearMap.range
  let pi : M → T := fun q => T.orthogonalProjectionOnto (chi q - chi (f a))
  have hFC : ContDiffAt ℝ 1 F a := by
    exact ((metricChartEuclideanEquiv g (f a)).contDiff.contMDiff.contMDiffAt.comp a
      (contMDiffAt_extChartAt.comp a hf)).contDiffAt
  have hGC : ContDiffAt ℝ 1 G a := by
    exact ((metricChartEuclideanEquiv g (h a)).contDiff.contMDiff.contMDiffAt.comp a
      (contMDiffAt_extChartAt.comp a hh)).contDiffAt
  have hFapply (v : P) : fderiv ℝ F a v =
      (metricEuclideanFrame g (f a)).symm (mfderiv 𝓘(ℝ, P) I f a v) :=
    fderiv_metricChartEuclideanEquiv_comp_apply g hf v
  have hGapply (v : P) : fderiv ℝ G a v =
      (metricEuclideanFrame g (h a)).symm (mfderiv 𝓘(ℝ, P) I h a v) :=
    fderiv_metricChartEuclideanEquiv_comp_apply g hh v
  have hFi : Function.Injective (fderiv ℝ F a) := by
    intro v w hvw
    apply hfi
    apply (metricEuclideanFrame g (f a)).symm.injective
    rw [← hFapply v, ← hFapply w]
    exact hvw
  have hFG : ∀ v : P, ‖fderiv ℝ G a v‖ ≤ (L : ℝ) * ‖fderiv ℝ F a v‖ := by
    intro v
    rw [hGapply, hFapply, metricEuclideanFrame_symm_norm,
      metricEuclideanFrame_symm_norm]
    exact hbound v
  obtain ⟨e, he, ha, hz, hbase, hiC, hleft, hFRC, hFRD, hnormFR⟩ :=
    InnerProductSpace.exists_tangentProjection_coordinates hFC hFi
  have hFRbound : ‖fderiv ℝ (fun v => F (e.symm v)) 0‖ ≤ (1 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul] using (hnormFR v).le
  have hFRnorm : ‖fderiv ℝ (fun v => F (e.symm v)) 0‖₊ < (2 : ℝ≥0) := by
    exact_mod_cast (lt_of_le_of_lt hFRbound (by norm_num : (1 : ℝ) < 2))
  obtain ⟨Vold, hVold, hVoldLip⟩ :=
    hFRC.exists_lipschitzOnWith_of_nnnorm_lt 2 hFRnorm
  have hGC' : ContDiffAt ℝ 1 G (e.symm 0) := by rw [hbase]; exact hGC
  have hFD : HasFDerivAt F (fderiv ℝ F a) (e.symm 0) := by
    rw [hbase]
    exact (hFC.differentiableAt one_ne_zero).hasFDerivAt
  have hGD : HasFDerivAt G (fderiv ℝ G a) (e.symm 0) := by
    rw [hbase]
    exact (hGC.differentiableAt one_ne_zero).hasFDerivAt
  have hiD := (hiC.differentiableAt one_ne_zero).hasFDerivAt
  have hchain : (fderiv ℝ F a).comp (fderiv ℝ e.symm 0) = T.subtypeL :=
    (hFD.comp 0 hiD).unique hFRD
  have hGRD : HasFDerivAt (fun v => G (e.symm v))
      ((fderiv ℝ G a).comp (fderiv ℝ e.symm 0)) 0 := hGD.comp 0 hiD
  have hGRbound : ‖fderiv ℝ (fun v => G (e.symm v)) 0‖ ≤ (L : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
    intro v
    rw [hGRD.fderiv]
    change ‖fderiv ℝ G a (fderiv ℝ e.symm 0 v)‖ ≤ (L : ℝ) * ‖v‖
    have hv := hFG (fderiv ℝ e.symm 0 v)
    have hnorm : ‖fderiv ℝ F a (fderiv ℝ e.symm 0 v)‖ = ‖v‖ := by
      change ‖((fderiv ℝ F a).comp (fderiv ℝ e.symm 0)) v‖ = ‖v‖
      rw [hchain]
      rfl
    simpa only [hnorm] using hv
  obtain ⟨D, hLD, hDK⟩ := exists_between hLK
  have hD : 0 < (D : ℝ) := lt_of_le_of_lt L.coe_nonneg hLD
  have hDnorm : ‖fderiv ℝ (fun v => G (e.symm v)) 0‖₊ < D := by
    exact_mod_cast (lt_of_le_of_lt hGRbound hLD)
  obtain ⟨V, hV, hVLip⟩ :=
    (hGC'.comp 0 hiC).exists_lipschitzOnWith_of_nnnorm_lt D hDnorm
  let C' : ℝ := (K : ℝ) / D
  have hC' : 1 < C' := (lt_div_iff₀ hD).mpr (by simpa using hDK)
  have hC'0 : 0 ≤ C' := (zero_lt_one.trans hC').le
  have hC'D : ENNReal.ofReal C' * (D : ℝ≥0∞) = (K : ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal (C' * (D : ℝ)) := by
        rw [ENNReal.ofReal_mul hC'0, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal (K : ℝ) := by
        dsimp only [C']
        rw [div_mul_cancel₀ _ hD.ne']
      _ = _ := ENNReal.ofReal_coe_nnreal
  obtain ⟨W, hpW, hWchart, hWcomp⟩ :=
    exists_open_riemannianEDistOf_comparison g (f a) (show (1 : ℝ) < C from hC)
  obtain ⟨Wh, hpWh, _hWhchart, hWhcomp⟩ :=
    exists_open_riemannianEDistOf_comparison g (h a) hC'
  have hfR : ContinuousAt (fun v => f (e.symm v)) 0 :=
    (show ContinuousAt f (e.symm 0) by rw [hbase]; exact hf.continuousAt).comp
      hiC.continuousAt
  have hhR : ContinuousAt (fun v => h (e.symm v)) 0 :=
    (show ContinuousAt h (e.symm 0) by rw [hbase]; exact hh.continuousAt).comp
      hiC.continuousAt
  have hpreW : (fun v => f (e.symm v)) ⁻¹' (W : Set M) ∈ 𝓝 0 :=
    hfR.preimage_mem_nhds (by rw [hbase]; exact W.isOpen.mem_nhds hpW)
  have hpreWh : (fun v => h (e.symm v)) ⁻¹' (Wh : Set M) ∈ 𝓝 0 :=
    hhR.preimage_mem_nhds (by rw [hbase]; exact Wh.isOpen.mem_nhds hpWh)
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hV hVold)
      (inter_mem (e.open_target.mem_nhds hz) (inter_mem hpreW hpreWh)))
  have hUt : U ⊆ e.target := fun v hv => (hUsub hv).2.1
  refine ⟨e, he, ha, hz, hbase, hiC, hFRD, U, hUopen, h0U, hUt,
    W, hpW, hWchart, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hproj := T.lipschitzWith_orthogonalProjectionOnto
      (chi x - chi (f a)) (chi y - chi (f a))
    have hsub : (chi x - chi (f a)) - (chi y - chi (f a)) = chi x - chi y := by
      abel
    have hcoord : edist (chi x) (chi y) ≤
        (C : ℝ≥0∞) * riemannianEDistOf g x y := by
      rw [edist_metricChartEuclideanEquiv]
      simpa only [ENNReal.ofReal_coe_nnreal] using (hWcomp x hx y hy).1
    have hp : edist (pi x) (pi y) ≤ edist (chi x) (chi y) := by
      dsimp only [pi]
      simpa only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, hsub] using hproj
    exact hp.trans hcoord
  · intro v hv
    exact ⟨(hUsub hv).2.2.1, hleft v (hUt hv)⟩
  · intro v hv w hw
    have hcomp : riemannianEDistOf g (h (e.symm v)) (h (e.symm w)) ≤
        ENNReal.ofReal C' * edist (G (e.symm v)) (G (e.symm w)) := by
      rw [edist_metricChartEuclideanEquiv]
      exact (hWhcomp _ (hUsub hv).2.2.2 _ (hUsub hw).2.2.2).2
    calc
      _ ≤ ENNReal.ofReal C' * edist (G (e.symm v)) (G (e.symm w)) := hcomp
      _ ≤ ENNReal.ofReal C' * ((D : ℝ≥0∞) * edist v w) :=
        mul_right_mono (hVLip (hUsub hv).1.1 (hUsub hw).1.1)
      _ = (K : ℝ≥0∞) * edist v w := by rw [← mul_assoc, hC'D]
  · intro v hv w hw
    have hcomp : riemannianEDistOf g (f (e.symm v)) (f (e.symm w)) ≤
        (C : ℝ≥0∞) * edist (F (e.symm v)) (F (e.symm w)) := by
      change riemannianEDistOf g (f (e.symm v)) (f (e.symm w)) ≤
        (C : ℝ≥0∞) * edist
          (metricChartEuclideanEquiv g (f a) (extChartAt I (f a) (f (e.symm v))))
          (metricChartEuclideanEquiv g (f a) (extChartAt I (f a) (f (e.symm w))))
      rw [edist_metricChartEuclideanEquiv]
      simpa only [ENNReal.ofReal_coe_nnreal] using
        (hWcomp _ (hUsub hv).2.2.1 _ (hUsub hw).2.2.1).2
    calc
      _ ≤ (C : ℝ≥0∞) * edist (F (e.symm v)) (F (e.symm w)) := hcomp
      _ ≤ (C : ℝ≥0∞) * ((2 : ℝ≥0∞) * edist v w) :=
        mul_right_mono (hVoldLip (hUsub hv).1.2 (hUsub hw).1.2)
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * edist v w := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring
  · rw [← e.symm_image_eq_source_inter_preimage hUt, image_image]

/-- The original tangent-coordinate interface is the projection of the
same construction that also controls the old-map parameter speed. -/
theorem exists_tangent_coordinates_original_distance_bounds [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f h : P → M} {a : P}
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hh : ContMDiffAt 𝓘(ℝ, P) I 1 h a)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    {L K C : ℝ≥0} (hLK : L < K) (hC : 1 < C)
    (hbound : ∀ v : P,
      Real.sqrt (g.inner (h a) (mfderiv 𝓘(ℝ, P) I h a v)
        (mfderiv 𝓘(ℝ, P) I h a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v))) :
    let chi : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun q => metricChartEuclideanEquiv g (f a) (extChartAt I (f a) q)
    let F : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := chi ∘ f
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      (fderiv ℝ F a).toLinearMap.range
    let pi : M → T := fun q => T.orthogonalProjectionOnto (chi q - chi (f a))
    ∃ e : OpenPartialHomeomorph P T,
      (∀ x, e x = pi (f x)) ∧ a ∈ e.source ∧ (0 : T) ∈ e.target ∧
      e.symm 0 = a ∧ ContDiffAt ℝ 1 e.symm 0 ∧
      HasFDerivAt (fun v => F (e.symm v)) T.subtypeL 0 ∧
      ∃ U : Set T, IsOpen U ∧ (0 : T) ∈ U ∧ U ⊆ e.target ∧
        ∃ W : TopologicalSpace.Opens M,
          f a ∈ W ∧ (W : Set M) ⊆ (chartAt H (f a)).source ∧
          (∀ x ∈ W, ∀ y ∈ W,
            edist (pi x) (pi y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
          (∀ v ∈ U, f (e.symm v) ∈ W ∧ pi (f (e.symm v)) = v) ∧
          (∀ v ∈ U, ∀ w ∈ U,
            riemannianEDistOf g (h (e.symm v)) (h (e.symm w)) ≤
              (K : ℝ≥0∞) * edist v w) ∧
          f '' (e.source ∩ e ⁻¹' U) = (fun v => f (e.symm v)) '' U := by
  obtain ⟨e, he, ha, hz, hbase, hiC, hFRD, U, hU, h0U, hUt,
    W, hpW, hWchart, hpi, hleft, hout, _hold, himage⟩ :=
    exists_tangent_coordinates_original_distance_bounds_with_old_speed
      g hf hh hfi hLK hC hbound
  exact ⟨e, he, ha, hz, hbase, hiC, hFRD, U, hU, h0U, hUt,
    W, hpW, hWchart, hpi, hleft, hout, himage⟩

end DifferentialGeometry.Geometry.Metric

end
