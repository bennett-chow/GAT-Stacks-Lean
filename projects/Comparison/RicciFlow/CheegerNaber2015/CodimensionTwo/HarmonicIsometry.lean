import RicciFlow.CheegerNaber2015.HarmonicRadius.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalIsometry

/-! The printed harmonic radius is preserved by genuine smooth Riemannian isometries. -/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection HarmonicRadius

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private theorem uniformNormOn_congr {X : Type*} {U : Set X} {f h : X → ℝ}
    (he : EqOn f h U) : uniformNormOn U f = uniformNormOn U h := by
  apply iSup_congr
  intro z
  rw [he z.property]

/-- Composing the forward harmonic chart with a smooth Riemannian isometry
transports the inverse harmonic functions, metric coefficients and derivative suprema. -/
theorem HarmonicRadius.IsChart.trans_isometry
    {g : SmoothRiemannianMetric (𝓡 n) M} {h : SmoothRiemannianMetric (𝓡 n) N}
    (J : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hJ : Diffeomorph.pullbackMetricCross h J = g)
    {x : M} {r : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M} (hc : IsChart g x r φ) :
    IsChart h (J x) r (φ.transHomeomorph J.toHomeomorph) := by
  let U := Metric.ball (0 : Coordinates n) r
  let ψ := φ.transHomeomorph J.toHomeomorph
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ U := J.contMDiff.comp_contMDiffOn hc.smooth
  have himg : ψ '' U = J '' (φ '' U) := by rw [image_image]; rfl
  have hsInv : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ.symm (ψ '' U) := by
    apply hc.smooth_inverse.comp J.symm.contMDiff.contMDiffOn
    rintro _ ⟨z, hz, rfl⟩
    change J.symm (J (φ z)) ∈ φ '' U
    rw [J.symm_apply_apply]
    exact mem_image_of_mem φ hz
  have hmet (y : M) (v w : TangentSpace (𝓡 n) y) :
      g.inner y v w = h.inner (J y) (mfderiv (𝓡 n) (𝓡 n) J y v) (mfderiv (𝓡 n) (𝓡 n) J y w) := by
    rw [← hJ, Diffeomorph.pullbackMetricCross_inner]
  have hcoeff (i j : Fin n) : EqOn (coefficient h ψ i j) (coefficient g φ i j) U := by
    intro z hz
    have hd := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n) z
      (J.mdifferentiable (by simp) (φ z))
      ((hc.smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    change h.inner (J (φ z)) (mfderiv _ _ (J ∘ φ) z _) (mfderiv _ _ (J ∘ φ) z _) = _
    rw [hd]
    exact (hmet (φ z) _ _).symm
  refine ⟨hc.radius_pos, hc.source_subset, congrArg J hc.center, hs, hsInv, ?_, ?_⟩
  · intro i y hy
    obtain ⟨z, hz, rfl⟩ := hy
    let f := fun w => ψ.symm w i
    have hV : IsOpen (ψ '' U) := by
      rw [himg]
      exact J.toHomeomorph.isOpenMap _ (φ.isOpen_image_of_subset_source Metric.isOpen_ball
        hc.source_subset)
    have hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (ψ '' U) :=
      (EuclideanSpace.proj i : Coordinates n →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hsInv
    have hnat := laplacian_comp_of_local_isometry_on g h isOpen_univ
      (J.isLocalDiffeomorph.isLocalDiffeomorphOn univ) (fun y _ => hmet y) hV hf
      (x := φ z) (mem_univ _)
      (show J (φ z) ∈ ψ '' U from mem_image_of_mem ψ hz)
    have he (w : M) : (f ∘ J) w = φ.symm w i := by
      change φ.symm (J.symm (J w)) i = _
      rw [J.symm_apply_apply]
    rw [funext he] at hnat
    exact hnat.symm.trans (hc.harmonic i _ (mem_image_of_mem φ hz))
  · intro i j k
    change uniformNormOn U (fun z => coefficient h ψ i j z - _) +
      ENNReal.ofReal r * uniformNormOn U (fun z => fderiv ℝ (coefficient h ψ i j) z _) ≤ _
    have h0 := uniformNormOn_congr (U := U)
      (f := fun z => coefficient h ψ i j z - if i = j then 1 else 0)
      (h := fun z => coefficient g φ i j z - if i = j then 1 else 0)
      (fun z hz => congrArg (· - if i = j then 1 else 0) (hcoeff i j hz))
    have h1 := uniformNormOn_congr (U := U)
      (f := fun z => fderiv ℝ (coefficient h ψ i j) z (EuclideanSpace.single k 1))
      (h := fun z => fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1))
      (fun z hz => congrArg (fun L : Coordinates n →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
        ((hcoeff i j).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).fderiv_eq)
    rw [h0, h1]
    exact hc.metric_bound i j k

/-- Isometric diffeomorphisms preserve the uncapped harmonic radius exactly. -/
theorem harmonicRadius_eq_of_isometric_diffeomorph
    {g : SmoothRiemannianMetric (𝓡 n) M} {h : SmoothRiemannianMetric (𝓡 n) N}
    (J : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hJ : Diffeomorph.pullbackMetricCross h J = g) (x : M) :
    harmonicRadius h (J x) = harmonicRadius g x := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨r, φ, hc⟩
    have hs := hc.trans_isometry J.symm (Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr hJ)
    rw [J.symm_apply_apply] at hs
    exact (show HasChart g x r from ⟨_, hs⟩).le_harmonicRadius
  · apply iSup_le
    rintro ⟨r, φ, hc⟩
    exact (show HasChart h (J x) r from ⟨_, hc.trans_isometry J hJ⟩).le_harmonicRadius

/-- A manifold globally smoothly isometric to Euclidean space has infinite
harmonic radius everywhere. -/
theorem harmonicRadius_eq_top_of_euclidean_diffeomorph
    (g : SmoothRiemannianMetric (𝓡 n) M)
    (J : Diffeomorph (𝓡 n) (𝓡 n) (Coordinates n) M ∞)
    (hJ : Diffeomorph.pullbackMetricCross g J = euclideanMetric) (x : M) :
    harmonicRadius g x = ⊤ := by
  have h := harmonicRadius_eq_of_isometric_diffeomorph J hJ (J.symm x)
  simpa only [J.apply_symm_apply, harmonicRadius_euclidean] using h

end DifferentialGeometry
