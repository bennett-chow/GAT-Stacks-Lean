/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.RegularRegion
import DifferentialGeometry.Topology.Manifold.SubmersionFiber

/-! Surjectivity of the joint level differential at every point away from the cone axis. -/
noncomputable section
open Metric Manifold Set Filter WithLp IsManifold
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Recover the angular coordinate of each positive-radius point in the model. -/
theorem exists_annularDirection (x : positiveRegion k Z) :
    ∃ z : Z, annularCoordinates (levelParameters x.val, z) = x.val := by
  let s := levelParameters x.val
  have hs : ‖s.1‖ ^ 2 < s.2 := x.property
  have H := (bijOn_annularCoordinates (Z := Z) {s} (by simpa using hs)).surjOn
  obtain ⟨⟨t, z⟩, ht, he⟩ := H (show x.val ∈ levelParameters ⁻¹' {s} from rfl)
  have ht' : t = s := ht.1
  subst t
  exact ⟨z, he⟩

/-- Every off-axis joint level is regular for the actual smooth structure of the
distance charts. Its derivative has a right inverse along a fixed angular sheet. -/
theorem surjective_mfderiv_positiveRegion_levelParameters
    [NeZero (Module.finrank ℝ (Euc n))]
    (A : ∀ p : positiveRegion k Z, RiemannianModelChart n (p : SplitCone k Z))
    (x : positiveRegion k Z) :
    letI := riemannianModelChartedSpace (fun p => (A p).onOpen _ p)
    Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Axes × ℝ)
      (fun q : positiveRegion k Z => levelParameters q.val) x) := by
  let B := fun p => (A p).onOpen _ p
  let := riemannianModelChartedSpace B
  let := riemannianModelChartedSpace_isManifold B
  let f := fun q : positiveRegion k Z => levelParameters q.val
  let s := f x
  have hs : ‖s.1‖ ^ 2 < s.2 := x.property
  obtain ⟨z, hz⟩ := exists_annularDirection x
  let L (y : Axes × ℝ) := annularCoordinates (y, z)
  have hL : Continuous L :=
    continuous_annularCoordinates.comp (continuous_id.prodMk continuous_const)
  have hLx : L s = x.val := hz
  have hC : ContDiffAt ℝ ∞ ((A x).chart ∘ L) s :=
    (A x).contDiffAt_comp_of_sq_dist hL.continuousAt hLx
      (Eventually.of_forall (contDiffAt_sq_dist_annularCoordinates hs z))
  let F := (B x).chart.symm ∘ ((A x).chart ∘ L)
  have hFs : F s = x := by
    change (B x).chart.symm ((A x).chart (L s)) = x
    rw [hLx]
    exact (B x).chart.left_inv (B x).mem_source
  have hi : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (B x).chart.symm ((A x).chart (L s)) := by
    rw [hLx]
    apply contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
    exact (B x).chart.map_source (B x).mem_source
  have hF := hi.comp s hC.contMDiffAt
  have hsrc := hL.continuousAt.preimage_mem_nhds (show (A x).chart.source ∈ 𝓝 (L s) by
    rw [hLx]; exact (A x).chart.open_source.mem_nhds (A x).mem_source)
  have hu := hL.continuousAt.preimage_mem_nhds (show (positiveRegion k Z : Set _) ∈ 𝓝 (L s) by
    rw [hLx]; exact (positiveRegion k Z).isOpen.mem_nhds x.property)
  have hpar : ∀ᶠ y : Axes × ℝ in 𝓝 s, ‖y.1‖ ^ 2 < y.2 :=
    (isOpen_lt (continuous_fst.norm.pow 2) continuous_snd).mem_nhds hs
  have he : f ∘ F =ᶠ[𝓝 s] id := by
    filter_upwards [hsrc, hu, hpar] with y hy hyU hyP
    let q : positiveRegion k Z := ⟨L y, hyU⟩
    have hq : q ∈ (B x).chart.source := ⟨mem_univ _, hy⟩
    change f ((B x).chart.symm ((B x).chart q)) = y
    rw [(B x).chart.left_inv hq]
    exact levelParameters_annularCoordinates y z hyP.le
  have hf := (contMDiff_positiveRegion_levelParameters A (F s)).mdifferentiableAt (by simp)
  have H := mfderiv_comp s hf (hF.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id, hFs] at H
  intro v
  exact ⟨mfderiv 𝓘(ℝ, Axes × ℝ) (𝓡 n) F s v, (DFunLike.congr_fun H v).symm⟩

end Metric.SplitCone
