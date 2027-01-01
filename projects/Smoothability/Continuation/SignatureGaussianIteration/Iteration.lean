import Continuation.SignatureGaussianIteration.Linearity
import Continuation.SignatureCoefficientAgreement.Locality

/-! Iterated Gaussian conjugation for the original connection Laplacian with potential. -/
noncomputable section
open Bundle Set Filter TauCeti.Manifold DifferentialGeometry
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

private theorem conjugate_smooth_on
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, V x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U) (t : ℝ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x
        (eikonalGaussianConnLap g cov
          K e t σ x)) U := by
  have heP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => e z.2) (univ ×ˢ U) :=
    he.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => TotalSpace.mk' F z.2 (σ z.2)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_eikonalGaussianConnLap_partial (IP := 𝓘(ℝ, ℝ)) g cov K hK
    (isOpen_univ.prod hU) (e := fun _ => e) (τ := fun _ => t) heP contMDiffOn_const
    (σ := fun _ => σ) hσP
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)

/-- Every power of the original heat operator has the exact Gaussian rescaling on
an open eikonal domain. The same polynomial operator is composed in its original order. -/
theorem eikonalGaussianConnLap_iterate_eq
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, V x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x ∈ U, g.inner x (mgradient I e x) (mgradient I e x) = 2 * e x) →
    ∀ {t : ℝ}, t ≠ 0 → ∀ (r : ℕ) {q : M}, q ∈ U →
      let L := fun ψ x => rawBundleConnLap g cov ψ x -
        K x (ψ x)
      t ^ (2 * r) • ((L^[r]) (fun y => Real.exp (-e y / (2 * t)) • σ y)) q =
        Real.exp (-e q / (2 * t)) •
          ((eikonalGaussianConnLap g cov K
            e t)^[r]) σ q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik t ht r q hq
  let L := fun ψ x => rawBundleConnLap g cov ψ x -
    K x (ψ x)
  let B := eikonalGaussianConnLap g cov K e t
  let G := fun y => Real.exp (-e y / (2 * t))
  let w := fun y => G y • σ y
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * t))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (w y)) U := hG.smul_totalSpace hσ
  have hLs := contMDiffOn_iterate_bundleLaplacian_sub_potential g cov K hK hU hw
  have hBs (n : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (((B^[n]) σ) y)) U := by
    induction n with
    | zero => exact hσ
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', B] using! conjugate_smooth_on g cov K hK hU he ih t
  change t ^ (2 * r) • ((L^[r]) w) q = G q • ((B^[r]) σ) q
  induction r generalizing q with
  | zero => simp [w]
  | succ r ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((t ^ (2 * r)) • ((L^[r]) w)) y =
        G y • ((B^[r]) σ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hleft : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
        (fun y => TotalSpace.mk' F y (t ^ (2 * r) • ((L^[r]) w) y)) q :=
      contMDiffAt_const.smul_section (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc hleft heq
    have hL : L ((t ^ (2 * r)) • ((L^[r]) w)) q = L (fun y => G y • ((B^[r]) σ) y) q := by
      simpa only [L] using! congrArg₂
        (fun a b : V q => a - K q b) hlap (ih hq)
    have hcst : L ((t ^ (2 * r)) • ((L^[r]) w)) q =
        t ^ (2 * r) • L ((L^[r]) w) q := by
      dsimp only [L]
      rw [rawBundleConnLap_const_smul_at g cov hc
        (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))]
      simp only [Pi.smul_apply, map_smul, smul_sub]
    have h := eikonalGaussianConnLap_eq g cov K
      ((he.contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((hBs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) (heik q hq) ht
    change t ^ 2 • L (fun y => G y • ((B^[r]) σ) y) q = G q • B ((B^[r]) σ) q at h
    rw [← hL, hcst, ← mul_smul, ← pow_add] at h
    simpa only [Function.iterate_succ_apply', show 2 * (r + 1) = 2 + 2 * r by omega] using h

end DifferentialGeometry.Geometry.Connection
