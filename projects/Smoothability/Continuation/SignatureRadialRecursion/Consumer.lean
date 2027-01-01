import Continuation.SignatureRadialRecursion.All
import Continuation.SignatureIntrinsicDensity.All
/-! Consumers of the actual recursive coefficients and both radial endpoints. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory CurvatureCoordinates4 MetricCurvature4
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- One open set controls every initial form and every coefficient up to an arbitrary finite order.
example (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ n ≤ N, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialHeatCoefficientSection g p n a y⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U, hU, hpU, -, h⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U, hU, hpU, fun n hn => by simpa only [Nat.le_zero.mp hn] using h⟩
  | succ N ih =>
    obtain ⟨U, hU, hpU, h⟩ := ih
    obtain ⟨V, hV, hpV, -, hh⟩ := radialHeatCoefficientSection_contMDiffOn g p (N + 1)
    refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun n hn a => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact (hh a).mono inter_subset_right
    · exact (h n (Nat.le_of_lt_succ hn) a).mono inter_subset_left

-- At the initial endpoint the actual transport equation loses both time-derivative terms.
example (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : TangentSpace I p), ‖(v : E)‖ < r →
      normalJacobian g p (0 : E) •
        (((n : ℝ) + 1) • radialHeatCoefficientSection g p (n + 1) a
          (expMap g p ((0 : ℝ) • v))) =
      normalJacobian g p (0 : E) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g p n a) (expMap g p ((0 : ℝ) • v)) -
        metricTwoFormCurvaturePotential g (expMap g p ((0 : ℝ) • v))
          (radialHeatCoefficientSection g p n a (expMap g p ((0 : ℝ) • v)))) := by
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_transport g p n
  refine ⟨r, hr, fun a v hv => ?_⟩
  have h0 := h a v hv 0 (by norm_num)
  simp only [zero_smul, zero_mul, zero_div, zero_add, add_zero] at h0
  exact h0

-- The terminal endpoint retains the derivative within the full closed segment.
example (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : TangentSpace I p), ‖(v : E)‖ < r →
      normalJacobian g p (v : E) •
        (((LeviCivita g).alternating 2).derivAlongWithin
          (fun s => expMap g p (s • v))
          (fun s => radialHeatCoefficientSection g p (n + 1) a (expMap g p (s • v)))
          (Icc (0 : ℝ) 1) 1 +
          ((n : ℝ) + 1) • radialHeatCoefficientSection g p (n + 1) a (expMap g p ((1 : ℝ) • v))) +
        (derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
          (Icc (0 : ℝ) 1) 1 / 2) •
          radialHeatCoefficientSection g p (n + 1) a (expMap g p ((1 : ℝ) • v)) =
        normalJacobian g p (v : E) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatCoefficientSection g p n a) (expMap g p ((1 : ℝ) • v)) -
          metricTwoFormCurvaturePotential g (expMap g p ((1 : ℝ) • v))
            (radialHeatCoefficientSection g p n a (expMap g p ((1 : ℝ) • v)))) := by
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_transport g p n
  refine ⟨r, hr, fun a v hv => ?_⟩
  simpa only [one_smul, one_mul] using h a v hv 1 (by norm_num)

-- The all-order center formula has the negative sign of the original Laplace-type operator.
example (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ((n : ℝ) + 1) • radialHeatCoefficientSection g p (n + 1) a p =
      -(-rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g p n a) p +
        metricTwoFormCurvaturePotential g p (radialHeatCoefficientSection g p n a p)) := by
  rw [radialHeatCoefficientSection_succ_center, smul_smul,
    mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0), one_smul]
  abel

-- Degree-zero forms are included in the variable-input endpoint derivative law.
example (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {a : ℝ → TangentSpace I p [⋀^Fin 0]→L[ℝ] ℝ}
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) 1) :
    ((LeviCivita g).alternating 0).derivAlongWithin
      (fun s => expMap g p (s • v))
      (fun s => radialTransportAlternatingSection g p (a s) (expMap g p (s • v)))
      (Icc (0 : ℝ) 1) 1 =
      radialTransportAlternatingSection g p (derivWithin a (Icc (0 : ℝ) 1) 1)
        (expMap g p ((1 : ℝ) • v)) := by
  simpa only [one_smul] using
    radialTransportAlternatingSection_derivAlongWithin_variable g p hv (by norm_num) ha
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The recursive order two is exactly the coefficient yielding the intrinsic signature density.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) * (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatCoefficientSection g p 2
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) = metricSignatureDensity4 g o p := by
  simp only [radialHeatCoefficientSection_two]
  exact radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hb hbo
end Four
