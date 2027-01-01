/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

/-! A smooth locally isometric map preserves the original pairwise distances in a neighborhood. -/
noncomputable section
open Set Manifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [RegularSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [RegularSpace N]

/-- This is a two-point distance identity on the same neighborhood, measured before
restricting either original metric. It also applies to finite-sheeted local isometries. -/
theorem exists_local_distance_of_isometric_differential
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hiso : ∀ x v w,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w) (x : M) :
    ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B, riemannianEDistOf g y z = riemannianEDistOf h (f y) (f z) := by
  obtain ⟨Φ, hx, he⟩ := hf x
  let U : Opens M := ⟨Φ.source, Φ.open_source⟩
  let V : Opens N := ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ Subset.rfl⟩
  let e : U ≃ₘ⟮I, J⟯ V := PartialDiffeomorph.toOpensDiffeo Φ Subset.rfl
  let x' : U := ⟨x, hx⟩
  have metric : Diffeomorph.pullbackMetricCross (h.restrictOpen V) e = g.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have her : f =ᶠ[𝓝 (y : M)] (Φ : M → N) :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds y.property) he
    have hh := hiso (y : M) v w
    rw [her.eq_of_nhds, her.mfderiv_eq] at hh
    change h.inner (Φ y.val) (mfderiv I J Φ y.val v) (mfderiv I J Φ y.val w) = _ at hh
    exact (congrArg₂ (fun v' w' => h.inner (Φ y.val) v' w')
      (PartialDiffeomorph.mfderiv_toOpensDiffeo Φ Subset.rfl y v)
      (PartialDiffeomorph.mfderiv_toOpensDiffeo Φ Subset.rfl y w)).trans hh
  obtain ⟨A, hA, ha⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U x'
  obtain ⟨B, hB, hb⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq h V (e x')
  have hfn : ContinuousAt f x := (hf.contMDiff x).continuousAt
  have he₀ : f x = (e x').val := he hx
  refine ⟨A ∩ (U : Set M) ∩ f ⁻¹' B, inter_mem (inter_mem hA (U.isOpen.mem_nhds hx))
    (hfn.preimage_mem_nhds (he₀ ▸ hB)), ?_⟩
  intro y hy z hz
  let y' : U := ⟨y, hy.1.2⟩
  let z' : U := ⟨z, hz.1.2⟩
  have hye : (e y').val = f y := (he hy.1.2).symm
  have hze : (e z').val = f z := (he hz.1.2).symm
  rw [← ha y' z' hy.1.1 hz.1.1, ← metric, riemannianEDistOf_pullbackMetricCross,
    hb _ _ (hye ▸ hy.2) (hze ▸ hz.2), hye, hze]

end DifferentialGeometry.FourManifold
