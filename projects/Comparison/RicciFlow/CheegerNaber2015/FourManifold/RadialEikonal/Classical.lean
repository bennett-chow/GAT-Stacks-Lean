import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.WeakPoisson
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Pointwise identification of the smooth radial fourth-moment equation. -/
noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Integral.Measure Integral.L2 Integral.DivergenceTheorem Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's second identity and compact test separation recover the classical pointwise
Laplacian from a signed weak identity, with a continuous spatially varying forcing. -/
theorem pointwise_of_smooth_distributional_laplacian (g : SmoothRiemannianMetric I M)
    {W F : M → ℝ} (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hF : Continuous F)
    (he : ∀ P : compactlySupportedSmoothFunctions I M,
      (∫ x, F x * P.val x ∂riemannianVolumeMeasure I M g) +
      (∫ x, W x * laplacian (LeviCivita g) g P.val x ∂riemannianVolumeMeasure I M g)/2 = 0) :
    ∀ x, F x + laplacian (LeviCivita g) g W x / 2 = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let L := laplacian (LeviCivita g) g
  let Q x := F x + L W x / 2
  have hL : Continuous (L W) := (contMDiff_laplacian_leviCivita g hW).continuous
  have hQ : Continuous Q := hF.add (hL.div_const 2)
  have hzero : Q =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hQ.locallyIntegrable
    intro u hu huc
    let P : compactlySupportedSmoothFunctions I M := ⟨⟨u,hu⟩,huc⟩
    have hLu : HasCompactSupport (L u) := by
      apply HasCompactSupport.of_support_subset_isCompact huc
      intro x hx
      by_contra hn
      have hz := laplacian_congr_of_eventuallyEq (LeviCivita g) g (hu x) contMDiffAt_const
        (notMem_tsupport_iff_eventuallyEq.mp hn)
      exact hx (hz.trans (laplacian_const ..))
    have h₁ : Integrable (fun x => W x * L u x) μ :=
      (hW.continuous.mul (contMDiff_laplacian_leviCivita g hu).continuous
        ).integrable_of_hasCompactSupport hLu.mul_left
    have h₂ : Integrable (fun x => u x * L W x) μ :=
      (hu.continuous.mul hL).integrable_of_hasCompactSupport huc.mul_right
    have h₃ : Integrable (fun x => F x * u x) μ :=
      (hF.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
    have hg := green_second_identity_of_hasCompactSupport g hW hu (Or.inr huc)
    have hgs : (∫ x, W x * L u x - u x * L W x ∂μ) = 0 := by
      simpa only [L,laplacian_levi_eq g hW,laplacian_levi_eq g hu] using hg
    rw [integral_sub h₁ h₂] at hgs
    have hp := he P
    change (∫ x, F x * u x ∂μ) + (∫ x, W x * L u x ∂μ)/2 = 0 at hp
    calc
      _ = ∫ x, F x * u x + (u x * L W x)/2 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by change u x * (F x + L W x/2) = _; ring
      _ = 0 := by rw [integral_add h₃ (h₂.div_const 2),integral_div]; linarith
  have hsame : EqOn Q (fun _ => 0) univ := μ.eqOn_open_of_ae_eq (ae_restrict_of_ae hzero)
    isOpen_univ hQ.continuousOn continuousOn_const
  exact fun x => hsame (mem_univ x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Combining the classical Laplace equations of the squared distance and its squared
tent gives the full pointwise eikonal identity, including zero values of the distance. -/
theorem normGradSq_eq_of_fourth_moment (g : SmoothRiemannianMetric I M)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hΔ : ∀ x, laplacian (LeviCivita g) g b x = 8)
    (R : ℝ) (h₄ : ∀ x, (12 * (R ^ 2 - b x) - 4 * R ^ 2) +
      laplacian (LeviCivita g) g (fun z => (R ^ 2 - b z) ^ 2) x / 2 = 0) :
    ∀ x, normGradSqFun g b x = 4 * b x := by
  let f y := b y - R ^ 2
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hb.sub contMDiff_const
  have he : (fun z => (R ^ 2 - b z) ^ 2) = (fun z => f z * f z) := funext fun z => by
    dsimp [f]
    ring
  intro x
  have h := h₄ x
  rw [he] at h
  have hc := half_laplacian_mul_self (LeviCivita g) g (hf.mdifferentiable (by simp))
    (hf.mdifferentiable (by simp) x) ((gradientFun_smooth g hf).mdifferentiable (by simp) x)
    ((hf.smul_section (gradientFun_smooth g hf)).mdifferentiable (by simp) x)
  have hgf : gradientFun g f x = gradientFun g b x := by
    rw [show gradientFun g f x = _ from gradientFun_sub g (hb.mdifferentiable (by simp) x)
      (mdifferentiableAt_const (c := R ^ 2)),gradientFun_const,sub_zero]
  have hl : laplacian (LeviCivita g) g f x = 8 :=
    (laplacian_sub_const (LeviCivita g) g (R ^ 2) (hb.mdifferentiable (by simp)) x).trans (hΔ x)
  rw [hl,hgf] at hc
  dsimp only [f] at hc
  change g.inner x (gradientFun g b x) (gradientFun g b x) = _
  linarith

end DifferentialGeometry
