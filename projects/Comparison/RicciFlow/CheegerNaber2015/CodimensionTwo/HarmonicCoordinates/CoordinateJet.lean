import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.FirstJetApproximation
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! Compactly supported scalar Poisson jets realizing the coordinate cotangent basis. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.L2
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

private theorem exists_compact_smooth_germ {f : M → ℝ} {U : Set M} {p : M}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ F : compactlySupportedSmoothFunctions (𝓡 n) M, (F.val : M → ℝ) =ᶠ[𝓝 p] f := by
  obtain ⟨F, hF, hloc⟩ := exists_smooth_germ hU hp hf
  obtain ⟨χ, _, _⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.mp
      (show (Set.univ : Set M) ∈ 𝓝 p from univ_mem)
  refine ⟨⟨⟨fun z => χ z * F z, χ.contMDiff.of_le (by exact_mod_cast le_top) |>.mul hF⟩,
    χ.hasCompactSupport.mul_right⟩, ?_⟩
  filter_upwards [χ.eventuallyEq_one, hloc] with z hz hFz
  change χ z * F z = f z
  rw [show (χ z) = 1 from hz, one_mul, hFz]

private theorem exists_compact_centered_coordinate (p : M) (i : Fin n) :
    ∃ F : compactlySupportedSmoothFunctions (𝓡 n) M, F.val p = 0 ∧
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F.val p = (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ) := by
  let χ := extChartAt (𝓡 n) p
  let P := (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ)
  have hp : p ∈ χ.source := mem_extChartAt_source p
  have hχ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 n) (x := p) (n := ∞))
  have hD := P.contDiff.contMDiff.comp_contMDiffOn hχ
  obtain ⟨F, hF⟩ := exists_compact_smooth_germ
    (f := fun z => P (χ z) - P (χ p)) (isOpen_extChartAt_source (I := 𝓡 n) p) hp
    (hD.sub contMDiffOn_const)
  refine ⟨F, by simpa using hF.self_of_nhds, ?_⟩
  have hch := hχ.contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds hp)
  have hchain := P.hasFDerivAt.hasMFDerivAt.comp p (hch.mdifferentiableAt (by simp)).hasMFDerivAt
  have hsub := hchain.sub (hasMFDerivAt_const (I := 𝓡 n) (P (χ p)) p)
  ext v
  rw [Filter.EventuallyEq.mfderiv_eq hF]
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z => P (χ z) - P (χ p)) p v = P v
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((P ∘ χ) - fun _ => P (χ p)) p v = _
  rw [hsub.mfderiv]
  change P (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) p v) - 0 = P v
  rw [mfderiv_extChartAt_self]; exact sub_zero _

/-- The coordinate covectors at a chosen point are realized by compact smooth
functions whose Laplacian vanishes at that point. -/
theorem exists_laplacian_zero_coordinate_jet (g : SmoothRiemannianMetric (𝓡 n) M)
    (p : M) (i : Fin n) :
    ∃ F : compactlySupportedSmoothFunctions (𝓡 n) M, F.val p = 0 ∧
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F.val p = (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ) ∧
      laplacian (LeviCivita g) g F.val p = 0 := by
  obtain ⟨f, hzero, hdf⟩ := exists_compact_centered_coordinate p i
  let u : M → ℝ := f.val
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := f.val.contMDiff
  let e := normGradSqFun g u p
  have he : e ≠ 0 := by
    intro h
    have hD := normGradSqFun_eq_zero_iff.mp h
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f.val p = 0 at hD
    rw [hdf] at hD
    have := DFunLike.congr_fun hD (EuclideanSpace.single i (1 : ℝ))
    change (EuclideanSpace.single i (1 : ℝ)) i = 0 at this
    simp at this
  let a := laplacian (LeviCivita g) g u p / (2 * e)
  let P : M → ℝ := fun z => u z * u z
  have hP : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ P := hu.mul hu
  have haP : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (a • P) := (contMDiff_const (c := a)).mul hP
  have huc : HasCompactSupport u := f.property
  have hPc : HasCompactSupport P := huc.mul_right
  let F : compactlySupportedSmoothFunctions (𝓡 n) M :=
    ⟨⟨fun z => u z - (a • P) z, hu.sub haP⟩, huc.sub (hPc.mul_left (f := fun _ : M => a))⟩
  have h₀ : u p = 0 := hzero
  have hmd := hu.mdifferentiable (by simp)
  refine ⟨F, by change u p - a * (u p * u p) = 0; rw [h₀]; ring, ?_, ?_⟩
  · ext v
    change mvfderiv (𝓡 n) (u - a • P) p v = _
    rw [_root_.mvfderiv_sub (hmd p) (haP.mdifferentiable (by simp) p)]
    change mvfderiv (𝓡 n) u p v - mvfderiv (𝓡 n) (fun z => a * P z) p v = _
    rw [mvfderiv_const_mul_apply a v (hP.mdifferentiable (by simp) p)]
    change mvfderiv (𝓡 n) u p v - a * mvfderiv (𝓡 n) (fun z => u z * u z) p v = _
    rw [Geometry.Operator.mvfderiv_mul v (hmd p) (hmd p), h₀]
    simp only [zero_mul, mul_zero, add_zero, sub_zero]
    exact DFunLike.congr_fun hdf v
  have hgrad := (gradientFun_contMDiffAt g (x₀ := p) hu.contMDiffAt).mdifferentiableAt (by simp)
  have hΔP : laplacian (LeviCivita g) g P p = 2 * e := by
    rw [show P = _ from rfl, laplacian_mul_at (LeviCivita g) g (Eventually.of_forall hmd)
      (Eventually.of_forall hmd) hgrad hgrad, h₀, zero_mul, zero_add]
    rw [zero_add]; rfl
  change laplacian (LeviCivita g) g (fun z => u z - (a • P) z) p = 0
  rw [laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hu.contMDiffAt haP.contMDiffAt,
    laplacian_const_smul (LeviCivita g) g a (hP.mdifferentiable (by simp))
      ((gradientFun_contMDiffAt g hP.contMDiffAt).mdifferentiableAt (by simp)), hΔP]
  change _ - (_ / (2 * e)) * (2 * e) = 0
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) he), sub_self]

end DifferentialGeometry
