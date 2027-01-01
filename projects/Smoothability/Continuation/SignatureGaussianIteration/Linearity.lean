import Continuation.SignatureGaussianIteration.Regularity
import Continuation.SignatureCoefficientAgreement.Locality

/-! Local scalar linearity of finite powers of a connection Laplacian with potential. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x


variable (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (K : ∀ x, V x →L[ℝ] V x)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
include hK

private theorem generator_smooth_on
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (rawBundleConnLap (F := F) (V := V)
        g cov σ x -
        K x (σ x))) U := by
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => TotalSpace.mk' F z.2 (σ z.2)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_rawBundleConnLap_partial (IP := 𝓘(ℝ, ℝ)) g cov hc
    (isOpen_univ.prod hU) (σ := fun _ => σ) hσP
  have hraw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (rawBundleConnLap g cov σ x)) U :=
    h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
      (fun _ hx => ⟨mem_univ _, hx⟩)
  have hpot := hK.contMDiffOn.clm_bundle_apply hσ
  have hneg := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot
  simpa only [neg_one_smul, sub_eq_add_neg] using hraw.add_bundle hneg

/-- The actual heat operator preserves smoothness under each finite local iterate. -/
theorem contMDiffOn_iterate_bundleLaplacian_sub_potential
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (σ x)) U) (j : ℕ) :
    let L := fun ψ x => rawBundleConnLap g cov ψ x -
      K x (ψ x)
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x ((L^[j]) σ x)) U := by
  dsimp only
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using! generator_smooth_on g cov K hK hU ih

/-- Constant real scalar multiplication commutes with every finite power of the original
heat operator on a smooth section germ. No smoothness outside the open domain is needed. -/
theorem bundleLaplacian_sub_potential_iterate_const_smul
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (σ x)) U)
    (c : ℝ) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun ψ x => rawBundleConnLap g cov ψ x -
      K x (ψ x)
    ((L^[j]) (fun x => c • σ x)) q = c • ((L^[j]) σ) q := by
  let L := fun ψ x => rawBundleConnLap g cov ψ x -
    K x (ψ x)
  have hcs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (c • σ x)) U := contMDiffOn_const.smul_totalSpace hσ
  have hLs := contMDiffOn_iterate_bundleLaplacian_sub_potential g cov K hK hU hσ
  have hLcs := contMDiffOn_iterate_bundleLaplacian_sub_potential g cov K hK hU hcs
  change ((L^[j]) (fun x => c • σ x)) q = c • ((L^[j]) σ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ x in 𝓝 q, ((L^[j]) (fun y => c • σ y)) x = c • ((L^[j]) σ) x := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact ih hx
    have hraw := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hLcs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    have hLc : L ((L^[j]) (fun x => c • σ x)) q =
        L (fun x => c • ((L^[j]) σ) x) q := by
      simpa only [L] using! congrArg₂
        (fun a b : V q => a - K q b) hraw (ih hq)
    have hsc : L (fun x => c • ((L^[j]) σ) x) q = c • L ((L^[j]) σ) q := by
      have hcst := rawBundleConnLap_const_smul_at g cov
        hc
        (((hLs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) c
      simpa only [L, Pi.smul_apply, map_smul, smul_sub] using! congrArg
        (fun v => v - c • K q (((L^[j]) σ) q)) hcst
    simpa only [Function.iterate_succ_apply'] using hLc.trans hsc

end DifferentialGeometry.Geometry.Connection
