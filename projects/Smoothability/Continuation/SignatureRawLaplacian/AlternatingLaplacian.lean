import Continuation.SignatureRawLaplacian.MultilinearLaplacian

/-! Forgetting alternation intertwines the actual original raw connection Laplacians. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Forgetting alternation intertwines the connection Laplacians of the induced
connections on alternating forms and on multilinear forms. -/
theorem rawBundleConnLap_alternating_toContinuousMultilinearMap
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (k : ℕ)
    (a : Cₛ^∞⟮I; F [⋀^Fin k]→L[ℝ] ℝ,
      Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)⟯)
    (x : M) :
    (rawBundleConnLap g (cov.alternating k) (fun y => a y) x).toContinuousMultilinearMap =
      rawBundleConnLap g (cov.multilinear k)
        (fun y => (a y).toContinuousMultilinearMap) x := by
  let D := cov.alternating k
  have ha : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      ((∞ : WithTop ℕ∞) + 1)
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) := by
    simpa only [ENat.coe_top_add_one] using a.contMDiff
  apply ContinuousMultilinearMap.ext
  intro v
  change (∑ i : Fin (Module.finrank ℝ E),
      (D (covApply D (smoothOrthoFrame g x i) (fun y => a y)) x (smoothOrthoFrame g x i x) -
        D (fun y => a y) x
          ((LeviCivita g) (smoothOrthoFrame g x i) x (smoothOrthoFrame g x i x)))) v =
    (∑ i : Fin (Module.finrank ℝ E),
      ((cov.multilinear k) (covApply (cov.multilinear k) (smoothOrthoFrame g x i)
          (fun y => (a y).toContinuousMultilinearMap)) x (smoothOrthoFrame g x i x) -
        (cov.multilinear k) (fun y => (a y).toContinuousMultilinearMap) x
          ((LeviCivita g) (smoothOrthoFrame g x i) x (smoothOrthoFrame g x i x)))) v
  rw [ContinuousAlternatingMap.sum_apply, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  have hX := covApply_mdifferentiableAt (cov := D) (smoothOrthoFrame_smooth g x i) ha (x := x)
  have hDX : (fun y => (covApply D (smoothOrthoFrame g x i)
      (fun z => a z) y).toContinuousMultilinearMap) =
      covApply (cov.multilinear k) (smoothOrthoFrame g x i)
        (fun y => (a y).toContinuousMultilinearMap) := by
    funext y
    exact CovariantDerivative.alternating_toMultilinear cov k a.mdifferentiableAt
      (smoothOrthoFrame g x i y)
  change (D (covApply D (smoothOrthoFrame g x i) (fun y => a y)) x
        (smoothOrthoFrame g x i x)).toContinuousMultilinearMap v -
      (D (fun y => a y) x ((LeviCivita g) (smoothOrthoFrame g x i) x
        (smoothOrthoFrame g x i x))).toContinuousMultilinearMap v = _
  rw [CovariantDerivative.alternating_toMultilinear cov k hX,
    CovariantDerivative.alternating_toMultilinear cov k a.mdifferentiableAt, hDX]
  rfl

end DifferentialGeometry.Geometry.Connection

