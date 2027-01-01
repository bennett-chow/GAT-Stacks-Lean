import Continuation.SignatureCutoffResidual.Regularity
import Continuation.SignatureCutoffResidual.Support
import Continuation.SignatureCutoffResidual.GlobalBound

/-! Joint and fixed-time smoothness of the literal original two-form cutoff residual. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The literal cutoff residual and every finite original heat-operator power are jointly
smooth in positive time and the endpoint, without global regularity of the totalized phase. -/
theorem contMDiffOn_iterate_cutoff_twoFormGaussianResidual_positive_time
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {φ η : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ U)
    {a : ℕ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N j : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (a k x)) U) :
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    let Q := fun t x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N t x
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2
        (((L^[j]) (fun x => deriv (fun u => Q u x) z.1 - L (Q z.1) x)) z.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => φ z.2)
      (Ioi (0 : ℝ) ×ˢ U) := hφ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hsupport : tsupport (fun z : ℝ × M => η z.2) ∩ (Ioi (0 : ℝ) ×ˢ univ) ⊆
      Ioi (0 : ℝ) ×ˢ U := by
    intro z hz
    refine ⟨hz.2.1, hs ?_⟩
    by_contra h
    have heq := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (continuous_snd.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hz.1
  exact contMDiffOn_iterate_bundleCutoffGaussianResidual_partial g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff
    (Module.finrank ℝ E) (isOpen_Ioi.prod hU) (isOpen_Ioi.prod isOpen_univ)
    (e := fun _ => φ) (τ := id) he contMDiffOn_fst (fun _ hz => hz.1)
    (η := fun z => η z.2) (hη.comp contMDiff_snd).contMDiffOn hsupport
    (a := fun k _ => a k) N (fun k hk =>
      (ha k hk).comp contMDiffOn_snd (fun _ hz => hz.2)) j

/-- At each positive time, every finite power of the original heat operator applied to
the literal cutoff residual is a globally smooth original two-form section. -/
theorem contMDiff_iterate_cutoff_twoFormGaussianResidual
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {φ η : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U)
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ U)
    {a : ℕ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N j : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (a k x)) U)
    {t : ℝ} (ht : 0 < t) :
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    let Q := fun u x => η x • bundleGaussianPolynomial (Module.finrank ℝ E) φ a N u x
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x
        (((L^[j]) (fun x => deriv (fun u => Q u x) t - L (Q t) x)) x)) := by
  have h := contMDiffOn_iterate_cutoff_twoFormGaussianResidual_positive_time
    g hU hφ hη hs N j ha
  apply contMDiffOn_univ.mp
  exact h.comp (f := fun x : M => (t, x))
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩)

end IndexTheory
