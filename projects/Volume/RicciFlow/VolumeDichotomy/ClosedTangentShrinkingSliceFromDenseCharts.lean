/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.ClosedShrinkerOnDenseSlice
import RicciFlow.VolumeDichotomy.TangentGoodSlice
import RicciFlow.VolumeDichotomy.TangentSliceTopology

/-! # A global shrinking realization of a regular intrinsic tangent slice -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The potential is computed from the chosen distinguished probability. Its identity on
a dense set suffices on an entirely regular intrinsic slice of positive age. -/
theorem shrinkingSliceRealization_of_dense_distinguished_soliton_equation {I : Set ℝ}
    (Q : MetricFlowPair.{u} I) (hI : Q.times.OrdConnected) (hIn : Q.times.Nontrivial)
    {t : ℝ} (ht : t ∈ interior Q.times) (n : ℕ) (q : Q.flow.Slice ⟨t, interior_subset ht⟩)
    (dim : ∀ x : Q.flow.Slice ⟨t, interior_subset ht⟩,
      Q.flow.HasLocalDimension ⟨⟨t, interior_subset ht⟩,x⟩ n)
    (intrinsic : Q.flow.IsIntrinsicAt ⟨t, interior_subset ht⟩) {τ : ℝ} (age : 0 < τ)
    {U : Set (SliceManifold Q.flow t n)} (dense : Dense U) :
    let g := SliceManifold.metric Q.flow t n
    let f (x : SliceManifold Q.flow t n) := -Real.log (nonterminalDensity hI Q.conjugate
      (x : Q.flow.regularPart)) - (n : ℝ)/2 * Real.log (4*Real.pi*τ)
    (∀ x ∈ U, metricRicciAt g x + hessTensorAt g f x = (1/(2*τ)) • metricTensor0S g x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 n) (Q.flow.Slice ⟨t, interior_subset ht⟩)) := by
  intro g f localEq
  let : SigmaCompactSpace (SliceManifold Q.flow t n) := SliceManifold.sigmaCompactSpace hI hIn
  let R := goodSliceRealization Q.flow hI hIn (interior_subset ht) n q dim intrinsic
  let : ConnectedSpace R.model.M := R.connectedSpace intrinsic
  have sf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f :=
    (nativeSlice_distinguished_density_positive_and_smooth Q hI ht n).2.2.sub contMDiff_const
  let potential : C^∞⟮𝓡 n, R.model.M; ℝ⟯ := ⟨f, sf⟩
  exact ⟨{ toRiemannianSliceRealization := R
           potential := potential
           sigma := 1/τ
           sigma_pos := one_div_pos.mpr age
           soliton := gradientRicciSoliton_of_dense_tensor_equation g ⟨f,sf⟩ τ dense localEq }⟩

end RicciFlow.VolumeDichotomy
