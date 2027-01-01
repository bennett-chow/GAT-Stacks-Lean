import Continuation.SignatureLeadingJets.All
/-! Consumers of the actual weighted leading jets, frame invariance and source regularity. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry IndexTheory
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

section Radial
variable [I.Boundaryless]

-- The entire first derivative vanishes, not only one component.
example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    (LeviCivita g).alternating k (radialHeatLeadingSection g p a) p = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  exact radialHeatLeadingSection_nabla_center_zero g p a X

-- Antisymmetrizing the full mixed Hessian recovers the actual induced curvature action.
example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X Y : TangentSpace I p) :
    ((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialHeatLeadingSection g p a) p X Y -
      ((LeviCivita g).alternating k).hessian (LeviCivita g)
        (radialHeatLeadingSection g p a) p Y X =
      riemannOp ((LeviCivita g).alternating k) p X Y a := by
  rw [radialHeatLeadingSection_hessian_center, radialHeatLeadingSection_hessian_center,
    ricciTensor_symm g p Y X, riemannOp_swap ((LeviCivita g).alternating k) p Y X a]
  module

-- The first transport source has the scalar-curvature-minus-potential sign.
example (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a) p -
      metricTwoFormCurvaturePotential g p (radialHeatLeadingSection g p a p) =
        ((1 / 6 : ℝ) * metricScalarAt g p) • a - metricTwoFormCurvaturePotential g p a := by
  rw [rawBundleConnLap_radialHeatLeadingSection_center, radialHeatLeadingSection_center]

-- Base dimension zero is included for every form degree.
example [Subsingleton E] (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating k) (radialHeatLeadingSection g p a) p = 0 := by
  have hdim : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  rw [rawBundleConnLap_def]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val < Module.finrank ℝ E := i.isLt
  exact (Nat.not_lt_zero i.val (hi.trans_eq hdim)).elim

-- One common neighborhood works for sums of sources with arbitrary initial two-forms.
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ a b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y,
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (radialHeatLeadingSection g p a) y -
              metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)) +
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (radialHeatLeadingSection g p b) y -
              metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p b y))⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  exact ⟨U, hU, hpU, fun a b => (hs a).add_section (hs b)⟩

end Radial

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

-- Arbitrary orthonormal frames compute the same raw operator.
example (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (e f : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0) :
    (∑ i, cov.hessian (LeviCivita g) σ x (e i) (e i)) =
      ∑ i, cov.hessian (LeviCivita g) σ x (f i) (f i) :=
  (rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov hDσ e he).symm.trans
    (rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov hDσ f hf)

-- Smoothness requires neither finite-dimensional fibers nor boundarylessness of the base.
example (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) {x : M} (hx : x ∈ U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% (rawBundleConnLap g cov σ)) x :=
  (contMDiffOn_rawBundleConnLap g cov hcov hU hσ).contMDiffAt (hU.mem_nhds hx)

end General
