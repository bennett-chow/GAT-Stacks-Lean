import Continuation.SignatureResidualGraphDuhamel.Cutoff
import Continuation.SignatureResidualGraphDuhamel.Domain
import Continuation.SignatureResidualGraphDuhamel.Interval
import Continuation.SignatureResidualGraphDuhamel.Integral
import Continuation.SignatureForcingNorm.NativeForcing

/-! Graph-Duhamel control for any one supplied true cutoff column and its pointwise bounds. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

open MeasureTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Apply the graph-Duhamel estimate to a supplied order-six Gaussian column.
Its geometric data and pointwise bounds stay fixed in the conclusion, allowing the same
cutoff and exponential chart to be used for an independent initial-mass computation. -/
theorem cutoff_twoFormGaussian_graph_duhamel_of_pointwise_bounds
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {U : Set M} (hU : IsOpen U) {φ η : M → ℝ}
    (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U) (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hsupp : tsupport η ⊆ U) (a : ℕ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : ∀ k ≤ 6, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) y (a k y)) U)
    (hQ : ∀ t : ℝ, ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) y
        (η y • bundleGaussianPolynomial (Module.finrank ℝ E) φ a 6 t y)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ k ≤ 2, ∀ y,
      let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a 6 t x
      let v := ((L^[k]) (fun x => deriv (fun t => Q t x) s - L (Q s) x)) y
      (twoFormMetricData g y).inner v v ≤ B * s ^ (8 - 4 * k)) :
    ∃ P F : ℝ → DifferentialForm I M 2,
      (∀ t y, P t y = η y •
        bundleGaussianPolynomial (Module.finrank ℝ E) φ a 6 t y) ∧
      (∀ t > 0, ∀ y, F t y = deriv (fun u => P u y) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun x => P t x) y -
          metricTwoFormCurvaturePotential g y (P t y))) ∧
      let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
      let j := smoothFormToAlternatingL2 g 2
      let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ k ≤ 2, ‖j ((metricHodgeLaplacianTwoForm g o ^ k) (F s))‖ ≤
        A * s ^ (4 - 2 * k)) ∧
      ∀ ε t : ℝ, 0 < ε → ε ≤ t → t ≤ 1 →
        ∃ z : (tensorL2AlternatingProjection g 2).range,
          (twoFormCurvatureShiftedResolvent g ^ 2) z =
            twoFormHeatSemigroup g o (t - ε) (j (P ε)) - j (P t) ∧
          (twoFormCurvatureShiftedResolvent g ^ 2) z =
            -(∫ s in ε..t, twoFormHeatSemigroup g o (t - s) (j (F s))) ∧
          ‖z‖ ≤ (A * (1 + 2 * |b| + b ^ 2)) * (t - ε) ∧
          ∃ u v : (hodgeLaplacianTwoFormL2 g).domain,
            u.val = twoFormHeatSemigroup g o (t - ε) (j (P ε)) - j (P t) ∧
            v.val = hodgeLaplacianTwoFormL2 g u + b • u.val ∧
            hodgeLaplacianTwoFormL2 g v + b • v.val = z := by
  let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a 6 t x
  let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
    metricTwoFormCurvaturePotential g x (ψ x)
  let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hR (t : Ioi (0 : ℝ)) :
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y
          (deriv (fun u => Q u y) t - L (Q t) y)) :=
    contMDiff_iterate_cutoff_twoFormGaussianResidual g
      hU hφ hη hsupp 6 0 ha t.property
  let P : ℝ → DifferentialForm I M 2 := fun t => ⟨Q t, hQ t⟩
  let F : ℝ → DifferentialForm I M 2 := fun t =>
    if ht : 0 < t then ⟨fun y => deriv (fun u => Q u y) t - L (Q t) y, hR ⟨t, ht⟩⟩ else 0
  have he (t : ℝ) (ht : 0 < t) (y : M) :
      F t y = deriv (fun u => Q u y) t - L (Q t) y := by
    exact congrArg (fun A : DifferentialForm I M 2 => A y)
      (dite_eq_left ht : F t = ⟨_, hR ⟨t, ht⟩⟩)
  refine ⟨P, F, fun _ _ => rfl, he, ?_⟩
  let j := smoothFormToAlternatingL2 g 2
  let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let Δ := metricHodgeLaplacianTwoForm g o
  have hp (s : ℝ) (ht : s ∈ Ioc (0 : ℝ) 1) (k : ℕ) (hk : k ≤ 2) :
      ‖j ((Δ ^ k) (F s))‖ ≤ A * s ^ (4 - 2 * k) := by
    apply norm_smoothFormToAlternatingL2_hodge_pow_le_of_pointwise g o k (4 - 2 * k)
      (F s) hB ht.1.le
    dsimp only
    intro y
    have hb := hbound s ht k hk y
    have hexp : 8 - 4 * k = 2 * (4 - 2 * k) := by omega
    rw [hexp] at hb
    have hFs : (fun x => F s x) = (fun x => deriv (fun u => Q u x) s - L (Q s) x) :=
      funext (he s ht.1)
    let energy := fun (ψ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =>
      (twoFormMetricData g y).inner (((L^[k]) ψ) y) (((L^[k]) ψ) y)
    exact (congrArg energy hFs).le.trans hb
  refine ⟨hp, ?_⟩
  intro ε t hε hεt ht1
  obtain ⟨hderiv, hFc, hBc⟩ := cutoff_twoFormGaussian_l2_evolution
    g o hU hφ hη hsupp 6 ha P F (fun _ _ => rfl) he
  let D : Module.End ℝ (DifferentialForm I M 2) := Δ + b • LinearMap.id
  have hbound (s : ℝ) (hs : s ∈ Icc ε t) : ‖j ((D ^ 2) (F s))‖ ≤
      A * (1 + 2 * |b| + b ^ 2) := by
    have hst : s ∈ Ioc (0 : ℝ) 1 := ⟨hε.trans_le hs.1, hs.2.trans ht1⟩
    have hn (k : ℕ) (hk : k ≤ 2) : ‖j ((Δ ^ k) (F s))‖ ≤ A :=
      (hp s hst k hk).trans (mul_le_of_le_one_right hA (pow_le_one₀ hst.1.le hst.2))
    have h0 : ‖j (F s)‖ ≤ A := by simpa only [pow_zero, Module.End.one_apply] using hn 0 (by omega)
    have h1 : ‖j (Δ (F s))‖ ≤ A := by simpa only [pow_one] using hn 1 (by omega)
    calc
      _ ≤ ‖j ((Δ ^ 2) (F s))‖ + 2 * |b| * ‖j (Δ (F s))‖ + b ^ 2 * ‖j (F s)‖ :=
        LinearMap.norm_map_shifted_sq_le Δ j b (F s)
      _ ≤ A + 2 * |b| * A + b ^ 2 * A := add_le_add (add_le_add (hn 2 le_rfl)
        (mul_le_mul_of_nonneg_left h1 (by positivity))) (mul_le_mul_of_nonneg_left h0 (sq_nonneg b))
      _ = _ := by ring
  obtain ⟨z, hz, hzbound⟩ := exists_resolvent_sq_preimage_neg_heat_integral g o F hεt
    (hBc.mono (fun _ hs => hε.trans_le hs.1)) hbound
  have herr := twoFormHeatSemigroup_sub_smoothTrajectory_eq_integral_from g o P F hε hεt hFc hderiv
  obtain ⟨u, v, hu, hv, heq⟩ := twoFormCurvatureShiftedResolvent_sq_graph g z
  exact ⟨z, hz.trans herr.symm, hz, hzbound, u, v, hu.trans (hz.trans herr.symm), hv, heq⟩

end IndexTheory.Analysis
