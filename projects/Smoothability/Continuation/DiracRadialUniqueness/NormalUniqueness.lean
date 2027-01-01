import Continuation.DiracRadialUniqueness.BundleUniqueness
import Continuation.DiracNormalPhase.Gradient

/-! Uniqueness for weighted radial transport along the original normal-phase gradient. -/
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry IndexTheory.Index TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The original normal phase determines a unique smooth weighted radial section germ
from its value at the center, for a C1 scalar weight vanishing there. -/
theorem eventually_eq_of_covariantDerivative_normalPhase
    (cov : CovariantDerivative I F B) [cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (he : p ∈ e.baseSet)
    {σ τ : ∀ y, B y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) p)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) p)
    (hστ : σ p = τ p) {b : M → ℝ}
    (hb : ContMDiffAt I 𝓘(ℝ, ℝ) 1 b p) (hb₀ : b p = 0)
    (hrσ : ∀ᶠ q in 𝓝 p,
      cov σ q (mgradient I (normalPhase p U) q) + b q • σ q = 0)
    (hrτ : ∀ᶠ q in 𝓝 p,
      cov τ q (mgradient I (normalPhase p U) q) + b q • τ q = 0) :
    ∀ᶠ q in 𝓝 p, σ q = τ q := by
  let f := riemannianExp I M p
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    (contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain (I := I) (M := M) p).mem_nhds (hU.subset_expDomain hU.zero_mem))
  have hft : Tendsto f (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt, hf₀] using hf.continuousAt
  have hbe : ContDiffAt ℝ 1 (fun v => b (f v)) 0 :=
    ((hf₀.symm ▸ hb).comp 0 (hf.of_le (by simp))).contDiffAt
  have hbe₀ : b (f 0) = 0 := by rw [hf₀, hb₀]
  have hrσe : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), cov σ (f v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I f v
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, TangentSpace I p)) v).symm v)) + b (f v) • σ (f v) = 0 := by
    filter_upwards [hft.eventually hrσ, hU.isOpen.mem_nhds hU.zero_mem] with v hv hvU
    rw [Smoothability.mgradient_normalPhase_riemannianExp hU hvU] at hv
    exact hv
  have hrτe : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), cov τ (f v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I f v
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, TangentSpace I p)) v).symm v)) + b (f v) • τ (f v) = 0 := by
    filter_upwards [hft.eventually hrτ, hU.isOpen.mem_nhds hU.zero_mem] with v hv hvU
    rw [Smoothability.mgradient_normalPhase_riemannianExp hU hvU] at hv
    exact hv
  have heq := eventually_eq_of_covariantDerivative_radial cov e hf (hf₀.symm ▸ he)
    (hf₀.symm ▸ hσ) (hf₀.symm ▸ hτ) (hf₀.symm ▸ hστ) hbe hbe₀ hrσe hrτe
  have hlog : Tendsto (riemannianLog I M p U) (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt, hU.riemannianLog_self] using
      (hU.mdifferentiableAt_riemannianLog hU.self_mem_image).continuousAt
  filter_upwards [hlog.eventually heq, hU.isOpen_image.mem_nhds hU.self_mem_image]
    with q hq hqU
  change σ (f (riemannianLog I M p U q)) = τ (f (riemannianLog I M p U q)) at hq
  dsimp only [f] at hq
  rw [hU.riemannianExp_riemannianLog hqU] at hq
  exact hq

/-- Finite-dimensional families satisfying the same original weighted transport
have one common neighborhood on which the actual linear maps agree. -/
theorem eventually_eq_of_covariantDerivative_normalPhase_family
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (cov : CovariantDerivative I F B) [cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (he : p ∈ e.baseSet)
    {R T : ∀ y, G →L[ℝ] B y}
    (hR : ∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, R y u⟩ : TotalSpace F B)) p)
    (hT : ∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, T y u⟩ : TotalSpace F B)) p)
    (hRT : R p = T p) {b : M → ℝ}
    (hb : ContMDiffAt I 𝓘(ℝ, ℝ) 1 b p) (hb₀ : b p = 0)
    (hrR : ∀ u, ∀ᶠ q in 𝓝 p,
      cov (fun y => R y u) q (mgradient I (normalPhase p U) q) + b q • R q u = 0)
    (hrT : ∀ u, ∀ᶠ q in 𝓝 p,
      cov (fun y => T y u) q (mgradient I (normalPhase p U) q) + b q • T q u = 0) :
    ∀ᶠ q in 𝓝 p, R q = T q := by
  let basis := Module.finBasis ℝ G
  have h (i : Fin (Module.finrank ℝ G)) : ∀ᶠ q in 𝓝 p, R q (basis i) = T q (basis i) :=
    eventually_eq_of_covariantDerivative_normalPhase cov e hU he (hR _) (hT _)
      (congrArg (fun L : G →L[ℝ] B p => L (basis i)) hRT) hb hb₀ (hrR _) (hrT _)
  filter_upwards [Filter.eventually_all.mpr h] with q hq
  have hlin : (R q).toLinearMap = (T q).toLinearMap := basis.ext hq
  exact ContinuousLinearMap.ext (fun u => LinearMap.congr_fun hlin u)

end DifferentialGeometry.Geometry.Connection
