/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocality

/-! # Gluing the axial flux on an unoriented line atlas

Local unit eigenvectors may reverse sign on overlaps. Their rank-one tensors
are glued first; the flux is then produced from that tensor alone.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Compatible local lowered line projectors glue to a genuine smooth tensor.
This produces the global object, rather than assuming a global orientation. -/
theorem exists_axial_global_line_tensor {ι : Type*}
    (g : SmoothRiemannianMetric I M) (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x) :
    ∃ P : Tensor0SField (I := I) (M := M) ∞ 2,
      ∀ i x, x ∈ U i → P x = bianchiLineTensor g (n i) x := by
  classical
  let pick := fun x => (hcover x).choose
  have hpick x : x ∈ U (pick x) := (hcover x).choose_spec
  let raw := fun x => bianchiLineTensor g (n (pick x)) x
  have hraw i x (hx : x ∈ U i) : raw x = bianchiLineTensor g (n i) x :=
    hcompat (pick x) i x (hpick x) hx
  let _ := tensor0SBundleTopology (I := I) (M := M) 2
  have hsmooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞ (T% raw) := by
    intro x
    have heq : ∀ᶠ y in 𝓝 x, raw y = bianchiLineTensor g (n (pick x)) y :=
      Filter.eventually_of_mem ((hU (pick x)).mem_nhds (hpick x)) (hraw (pick x))
    have htotal : (T% raw) =ᶠ[𝓝 x] (T% fun y => bianchiLineTensor g (n (pick x)) y) := by
      filter_upwards [heq] with y hy
      exact congrArg (fun v => TotalSpace.mk y v) hy
    exact (bianchiLineTensor g (n (pick x))).contMDiff.contMDiffAt.congr_of_eventuallyEq htotal
  exact ⟨⟨raw, hsmooth⟩, hraw⟩

/-- One smooth invariant flux is produced on any compatible local unit-line
atlas, including one with no global unit eigenvector. -/
theorem exists_axial_global_invariant_flux {ι : Type*}
    (g : SmoothRiemannianMetric I M) (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x)
    (hunit : ∀ i x, x ∈ U i → g.inner x (n i x) (n i x) = 1) :
    ∃ X : SmoothTangentField (I := I) (M := M),
      ∀ i x, x ∈ U i → X x = axialYanoFlux g (n i) x := by
  obtain ⟨P,hP⟩ := exists_axial_global_line_tensor g U hU hcover n hcompat
  refine ⟨axialInvariantLineFlux g P, ?_⟩
  intro i x hx
  exact axialInvariantLineFlux_eq_of_local_representation g P (n i) x
    (Filter.eventually_of_mem ((hU i).mem_nhds hx) (hP i))
    (Filter.eventually_of_mem ((hU i).mem_nhds hx) (hunit i))

end RicciFlow.VolumeDichotomy
