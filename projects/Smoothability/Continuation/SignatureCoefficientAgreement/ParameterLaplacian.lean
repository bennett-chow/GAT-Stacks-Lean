import Continuation.SignatureLeadingJets.Regularity
import Continuation.DiracPartialConnection.BundleOperations
import Continuation.DiracPartialConnection.PartialConnection
import TauCeti.Geometry.Manifold.VectorBundle.Scalar


/-! # Parameter regularity of the connection Laplacian -/
noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The actual connection Laplacian in the spatial variable preserves joint
smoothness with an arbitrary manifold parameter on an open product-domain set.
In particular, the domain need not be a product and the parameter space need
not be compact or finite dimensional. -/
theorem contMDiffOn_rawBundleConnLap_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, rawBundleConnLap g cov (σ z.1) z.2⟩ : TotalSpace F V)) U := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (p : P) (y : M) : rawBundleConnLap g cov (σ p) y = 0 := by
      simp [rawBundleConnLap, hdim]
    have hzero : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : P × M => (⟨z.2, (0 : V z.2)⟩ : TotalSpace F V)) U :=
      contMDiffOn_snd.zero_bundle
    simpa only [hz] using hzero
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hD : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun z => (⟨z.2, cov (σ z.1) z.2⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) U := by
    intro z hz
    exact (hcov.contMDiffAt_partial (m := ⊤) (n := ∞) (hσ.contMDiffAt (hU.mem_nhds hz))
      (by simp)).contMDiffWithinAt
  intro z hz
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g z.2 i
  have he (i) : ContMDiff I I.tangent ∞ (T% (e i)) := smoothOrthoFrame_smooth g z.2 i
  have heP (i) : ContMDiff (IP.prod I) I.tangent ∞
      (fun q : P × M => (⟨q.2, e i q.2⟩ : TangentBundle I M)) :=
    (he i).comp contMDiff_snd
  have hfirst (i) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q.2, cov (σ q.1) q.2 (e i q.2)⟩ : TotalSpace F V)) U :=
    hD.clm_bundle_apply (heP i).contMDiffOn
  have hsecond (i) : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q.2, cov (fun y => cov (σ q.1) y (e i y)) q.2 (e i q.2)⟩ :
        TotalSpace F V)) z :=
    (hcov.contMDiffAt_partial (m := ⊤) (n := ∞)
      (σ := fun p y => cov (σ p) y (e i y)) ((hfirst i).contMDiffAt (hU.mem_nhds hz))
      (by simp)).clm_bundle_apply (heP i z)
  have hbase (i) : ContMDiffAt (IP.prod I) I.tangent ∞
      (fun q : P × M => (⟨q.2, LeviCivita g (e i) q.2 (e i q.2)⟩ :
        TangentBundle I M)) z := by
    have h := ((show ContMDiffCovariantDerivative (LeviCivita g) ∞ from inferInstance).contMDiffAt
      (he i z.2) (by simp)).clm_bundle_apply (he i z.2)
    exact h.comp z contMDiffAt_snd
  have hsum : ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun q => (⟨q.2, ∑ i, (cov (fun y => cov (σ q.1) y (e i y)) q.2 (e i q.2) -
        cov (σ q.1) q.2 (LeviCivita g (e i) q.2 (e i q.2)))⟩ : TotalSpace F V)) z := by
    apply contMDiffAt_snd.sum_bundle Finset.univ
    intro i _
    have hneg := (contMDiffAt_const (c := (-1 : ℝ))).smul_totalSpace
      ((hD.contMDiffAt (hU.mem_nhds hz)).clm_bundle_apply (hbase i))
    simpa only [neg_one_smul, sub_eq_add_neg] using (hsecond i).add_bundle hneg
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz,
    continuousAt_snd.eventually (smoothOrthoFrameNeighborhood_mem_nhds (I := I) z.2)]
    with q hq hqframe
  congr 1
  have hslice : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, cov (σ q.1) y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) q.2 :=
    (hD.contMDiffAt (hU.mem_nhds hq)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
  exact rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal g cov
    (σ := σ q.1) (x := q.2)
    (by simpa only [Function.comp_apply, id_eq] using hslice.mdifferentiableAt (by simp)) e
    (fun i j => smoothOrthoFrame_orthonormal g z.2 hqframe i j)
    (fun i => (he i q.2).mdifferentiableAt (by simp))

end DifferentialGeometry.Geometry.Connection
