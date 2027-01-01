import IndexTheory.Integration.TimeFirstOrientation
import DifferentialGeometry.Topology.Manifold.Sigma

/-! # Time-first orientation compatibility on component collars -/

noncomputable section
open Set Manifold Module DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {ι : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
  [∀ i, IsManifold (𝓡 3) ∞ (X i)]

/-- The time-first orientation of a disjoint union restricts to the component
orientation, independently of the metrics chosen on either manifold. -/
theorem timeFirstOrientation_sigma
    (g : SmoothRiemannianMetric (𝓡 3) (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric (𝓡 3) (X i))
    (o : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3)
    (i : ι) (x : X i) (t : ℝ) :
    (timeFirstOrientation g (Topology.manifoldOrientationUnion (by simp) o)).orientation
      (Sigma.mk i x,t) = (timeFirstOrientation (q i) (o i)).orientation (x,t) :=
  timeFirstOrientation_orientation_eq_of_eq g (q i) _ (o i) (Sigma.mk i x) x t t rfl

-- This is the chart computation in the pinned SigmaOrientation source; its
-- heavyweight orientation-composition imports are not needed here.
omit [∀ i, IsManifold (𝓡 3) ∞ (X i)] in
private theorem sigmaMk_derivative (i : ι) (x : X i) :
    mfderiv (𝓡 3) (𝓡 3) (Sigma.mk i : X i → Σ j, X j) x =
      ContinuousLinearMap.id ℝ E3 := by
  have hchart : writtenInExtChartAt (𝓡 3) (𝓡 3) x
      (Sigma.mk i : X i → Σ j, X j) =ᶠ[𝓝[range (𝓡 3)] (extChartAt (𝓡 3) x x)] id := by
    have hmem : (𝓡 3).symm ⁻¹' (chartAt E3 x).target ∩ range (𝓡 3) ∈
        𝓝[range (𝓡 3)] (extChartAt (𝓡 3) x x) := by
      rw [← (𝓡 3).image_eq (chartAt E3 x).target]
      exact (chartAt E3 x).extend_image_target_mem_nhds (mem_chart_source E3 x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT,⟨z,rfl⟩⟩
    simp [writtenInExtChartAt,extChartAt,Topology.sigmaChartedSpace_chartAt,
      sigma_mk_injective.extend_apply (chartAt E3 x),
      (chartAt E3 x).right_inv (by simpa [Set.mem_preimage,(𝓡 3).left_inv] using hyT)]
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (Sigma.mk i : X i → Σ j, X j) x
      (ContinuousLinearMap.id ℝ E3) := by
    refine ⟨continuous_sigmaMk.continuousAt,?_⟩
    exact (hasFDerivWithinAt_id _ (range (𝓡 3))).congr_of_eventuallyEq hchart
      (by simp [writtenInExtChartAt,extChartAt,Topology.sigmaChartedSpace_chartAt,
        sigma_mk_injective.extend_apply (chartAt E3 x)])
  exact hd.mfderiv

/-- Positivity of the actual component charts gives positivity of their
assembled cylinder chart. No compatibility of the auxiliary metrics is needed. -/
theorem sigma_collar_preserves_timeFirstOrientation
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
    (p : PartialDiffeomorph IR (𝓡 4) ((Σ i, X i) × ℝ) M ∞)
    (q : ∀ i, PartialDiffeomorph IR (𝓡 4) (X i × ℝ) M ∞)
    (hp : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hq : ∀ i, (q i).source = univ ×ˢ Ioi (0 : ℝ))
    (hmap : ∀ i (x : X i) (t : ℝ), p (Sigma.mk i x,t) = q i (x,t))
    (g : SmoothRiemannianMetric (𝓡 3) (Σ i, X i))
    (gX : ∀ i, SmoothRiemannianMetric (𝓡 3) (X i))
    (oX : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ i (x : X i) (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      (((q i).isLocalDiffeomorphAt IR (𝓡 4) ∞
        (by rw [hq]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (gX i) (oX i)).orientation (x,t)) = o.orientation (q i (x,t))) :
    ∀ (x : Σ i, X i) (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt IR (𝓡 4) ∞
        (by rw [hp]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation g (Topology.manifoldOrientationUnion (by simp) oX)).orientation (x,t)) =
          o.orientation (p (x,t)) := by
  rintro ⟨i,x⟩ t ht
  let c : X i × ℝ → (Σ j, X j) × ℝ := fun z => (Sigma.mk i z.1,z.2)
  have hs : (Sigma.mk i x,t) ∈ p.source := by rw [hp]; exact ⟨mem_univ _,ht⟩
  have hs' : (x,t) ∈ (q i).source := by rw [hq]; exact ⟨mem_univ _,ht⟩
  have hc : MDifferentiableAt IR IR c (x,t) :=
    (((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞) i).contMDiff.mdifferentiableAt
      (by simp)).comp (x,t) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hdc : mfderiv IR IR c (x,t) = ContinuousLinearMap.id ℝ (E3 × ℝ) := by
    change mfderiv IR IR (Prod.map (Sigma.mk i) id) (x,t) = _
    rw [mfderiv_prodMap
      ((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞) i).contMDiff.mdifferentiableAt
        (by simp)) mdifferentiableAt_id,sigmaMk_derivative,mfderiv_id]
    ext v <;> rfl
  have he : p ∘ c = q i := by funext z; exact hmap i z.1 z.2
  have hd := mfderiv_comp (x,t) (p.mdifferentiableAt (by simp) hs) hc
  rw [he,hdc] at hd
  erw [ContinuousLinearMap.comp_id] at hd
  have hD : ((p.isLocalDiffeomorphAt IR (𝓡 4) ∞ hs).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv =
      (((q i).isLocalDiffeomorphAt IR (𝓡 4) ∞ hs').mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv := by
    ext v
    exact congrArg (fun L => L v) hd.symm
  rw [hD,timeFirstOrientation_sigma g gX oX i x t,hmap]
  exact hpos i x t ht

end IndexTheory
