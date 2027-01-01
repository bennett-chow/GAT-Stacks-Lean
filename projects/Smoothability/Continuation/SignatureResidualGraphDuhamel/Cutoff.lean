import Continuation.SignatureResidualIntegral.ForcingRegularity
import Continuation.SignatureForcingNorm.HodgePower
import Continuation.SignaturePotentialResolvent.Potential
import Continuation.SignatureResidualGraphDuhamel.TimeFamily

/-! Positive-time L² regularity of actual cutoff Gaussian columns and their forcing. -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

local notation "Alt" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Sec" => (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The time derivative of the actual cutoff Gaussian section is smooth in positive time
and the spatial variable when the coefficient data are smooth on the cutoff support. -/
theorem contMDiffOn_deriv_cutoff_twoFormGaussian {U : Set M} (hU : IsOpen U)
    {φ η : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ U)
    {a : ℕ → ∀ x, Sec x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn I (I.prod 𝓘(ℝ, Alt)) ∞
      (fun x => TotalSpace.mk' Alt (E := Sec) x (a k x)) U) :
    let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t x
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Alt)) ∞
      (fun z : ℝ × M =>
      TotalSpace.mk' Alt (E := Sec) z.2 (deriv (fun u => Q u z.2) z.1))
      (Ioi (0 : ℝ) ×ˢ (univ : Set M)) := by
  have hφ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => φ z.2)
      (Ioi (0 : ℝ) ×ˢ U) := hφ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hs' : tsupport (fun z : ℝ × M => η z.2) ∩ (Ioi (0 : ℝ) ×ˢ (univ : Set M)) ⊆
      Ioi (0 : ℝ) ×ˢ U := by
    intro z hz
    refine ⟨hz.2.1, hs ?_⟩
    by_contra h
    have he := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (continuous_snd.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz.1
  have h := (hη.comp contMDiff_snd).contMDiffOn.smul_totalSpace_of_tsupport_inter
    (contMDiffOn_deriv_bundleGaussianPolynomial (Module.finrank ℝ E)
      (e := fun _ => φ) (τ := id) hφ' contMDiffOn_fst (fun _ hz => hz.1) N
      (a := fun k _ => a k) (fun k hk => (ha k hk).comp contMDiffOn_snd (fun _ hz => hz.2)))
    (isOpen_Ioi.prod hU) hs' contMDiff_snd.contMDiffOn
  apply h.congr
  intro z _
  exact congrArg (TotalSpace.mk' Alt (E := Sec) z.2)
    (deriv_fun_const_smul_field (x := z.1) (η z.2)
      (fun t : ℝ => bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t z.2))

variable [CompactSpace M] [BoundarylessManifold I M]

/-- On the true cutoff column the native L² time derivative is the embedded residual minus
the actual closed Hodge action. Its shifted-square residual curve is continuous on positive time. -/
theorem cutoff_twoFormGaussian_l2_evolution (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {U : Set M} (hU : IsOpen U)
    {φ η : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ U)
    {a : ℕ → ∀ x, Sec x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn I (I.prod 𝓘(ℝ, Alt)) ∞
      (fun x => TotalSpace.mk' Alt (E := Sec) x (a k x)) U)
    (P F : ℝ → DifferentialForm I M 2)
    (hP : ∀ t x, P t x = η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t x)
    (hF : ∀ t > 0, ∀ x, F t x = deriv (fun u => P u x) t -
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => P t y) x -
        metricTwoFormCurvaturePotential g x (P t x))) :
    let j := smoothFormToAlternatingL2 g 2
    let B := metricHodgeLaplacianTwoForm g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • LinearMap.id
    (∀ t > 0, HasDerivAt (fun s => j (P s))
      (j (F t) - j (metricHodgeLaplacianTwoForm g o (P t))) t) ∧
      ContinuousOn (fun s => j (F s)) (Ioi 0) ∧
      ContinuousOn (fun s => j ((B ^ 2) (F s))) (Ioi 0) := by
  let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t x
  let L := fun (ψ : ∀ x, Sec x) x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
    metricTwoFormCurvaturePotential g x (ψ x)
  have heq (t : ℝ) : (fun y => P t y) = Q t := funext (hP t)
  have htime (x : M) : (fun t => P t x) = (fun t => Q t x) := funext fun t => hP t x
  let J := fun t => F t - metricHodgeLaplacianTwoForm g o (P t)
  have hJ (t : ℝ) (ht : 0 < t) (x : M) : J t x = deriv (fun u => Q u x) t := by
    change F t x - metricHodgeLaplacianTwoForm g o (P t) x = _
    rw [hF t ht x, metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, htime x]
    abel
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Alt)) ∞
      (fun z : ℝ × M => TotalSpace.mk' Alt (E := Sec) z.2 (J z.1 z.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set M)) :=
    (contMDiffOn_deriv_cutoff_twoFormGaussian hU hφ hη hs N ha).congr
      (fun z hz => congrArg (TotalSpace.mk' Alt z.2) (hJ z.1 hz.1 z.2))
  have hd (t : ℝ) (ht : 0 < t) (y : M) : HasDerivAt (fun s => P s y) (J t y) t := by
    rw [htime y, hJ t ht y]
    exact ((hasDerivAt_bundleGaussianPolynomial (Module.finrank ℝ E) φ a N y ht).const_smul
      (η y)).differentiableAt.hasDerivAt
  have hL (k : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Alt)) ∞
      (fun z : ℝ × M =>
      TotalSpace.mk' Alt (E := Sec) z.2 (((L^[k]) (fun y => F z.1 y)) z.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set M)) := by
    apply (contMDiffOn_iterate_cutoff_twoFormGaussianResidual_positive_time g hU hφ hη hs
      N k ha).congr
    intro z hz
    have hr : (fun y => F z.1 y) = (fun y => deriv (fun t => Q t y) z.1 - L (Q z.1) y) := by
      funext y
      rw [hF z.1 hz.1 y, htime y, heq, hP z.1 y]
    rw [hr]
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hsq := ((hL 2).add_bundle ((contMDiffOn_const (c := -(2 * c))).smul_totalSpace
    (hL 1))).add_bundle ((contMDiffOn_const (c := c ^ 2)).smul_totalSpace (hL 0))
  refine ⟨fun t ht => ?_, continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g F isOpen_Ioi
    (hL 0), continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g _ isOpen_Ioi ?_⟩
  · simpa only [J, map_sub] using!
      hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn g P J isOpen_Ioi hj hd ht
  · apply hsq.congr
    intro z _
    congr 1
    rw [metricHodgeLaplacianTwoForm_add_smul_sq_apply]
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, neg_smul, sub_eq_add_neg]
    rfl

end IndexTheory.Analysis
