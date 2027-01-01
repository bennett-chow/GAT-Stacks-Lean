/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Cover
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.RoundBand

/-! Cartesian parameters on the canonical covering of a punctured round quotient. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- The constant Euclidean metric as a real bilinear operator. -/
abbrev cartesianFlatMetric : V₄ →L[ℝ] V₄ →L[ℝ] ℝ := innerSL ℝ

private abbrev polar := roundPolarFour (Diffeomorph.refl (𝓡 3) S³ ∞)
private abbrev ray (Q : RoundSphereQuotient V₄ 3) := rayCover Q (Diffeomorph.refl (𝓡 3) Q.Q ∞)

/-- Cartesian covering parameters on the punctured Euclidean space, extended at zero to
make ordinary Fréchet derivatives available at every nonzero point. -/
def roundShellCover (Q : RoundSphereQuotient V₄ 3) : V₄ → positiveRadius × Q.Q :=
  Subtype.val.extend (ray Q ∘ polar.symm)
    (fun _ => Classical.choose (roundShell_nonempty Q zero_lt_one (b := 1) le_rfl))

private theorem roundShellCover_restrict (Q : RoundSphereQuotient V₄ 3) :
    roundShellCover Q ∘ (Subtype.val : puncturedFourSpace → V₄) = ray Q ∘ polar.symm :=
  Function.extend_comp Subtype.val_injective ..

private theorem ray_smooth (Q : RoundSphereQuotient V₄ 3) : ContMDiff J J ∞ (ray Q) :=
  (isLocalDiffeomorph_rayCover Q _).contMDiff

theorem roundShellCover_smooth (Q : RoundSphereQuotient V₄ 3) :
    ContMDiffOn (𝓡 4) J ∞ (roundShellCover Q) puncturedFourSpace := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [← contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : puncturedFourSpace))]
  change ContMDiffAt (𝓡 4) J ∞ (roundShellCover Q ∘ Subtype.val) _
  rw [roundShellCover_restrict]
  exact ((ray_smooth Q).comp polar.symm.contMDiff).contMDiffAt

theorem roundShellCover_radius (Q : RoundSphereQuotient V₄ 3) (x : V₄) (hx : x ≠ 0) :
    (roundShellCover Q x).1.val = ‖x‖ := by
  let y : puncturedFourSpace := ⟨x,hx⟩
  have h := congrFun (roundShellCover_restrict Q) y
  change roundShellCover Q x = ray Q (polar.symm y) at h
  rw [h]
  change (polar.symm y).1.val = ‖x‖
  have hr := congrArg (fun t : puncturedFourSpace => ‖(t : V₄)‖) (polar.apply_symm_apply y)
  have hp : 0 < (polar.symm y).1.val := (polar.symm y).1.property
  change ‖(polar.symm y).1.val • ((polar.symm y).2 : V₄)‖ = ‖x‖ at hr
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_eq_of_mem_sphere,mul_one] using hr

private theorem inner_polar_symm (x : puncturedFourSpace) (v w : V₄) :
    (smoothConeMetric (roundMetric (E := V₄) (n := 3))).inner (polar.symm x)
      (mfderiv (𝓡 4) J polar.symm x v) (mfderiv (𝓡 4) J polar.symm x w) = ⟪v,w⟫_ℝ := by
  let s := Diffeomorph.refl (𝓡 3) S³ ∞
  let q := roundMetric (E := V₄) (n := 3)
  have hs (z : S³) (u t : TangentSpace (𝓡 3) z) :
      q.inner (s z) (mfderiv (𝓡 3) (𝓡 3) s z u) (mfderiv (𝓡 3) (𝓡 3) s z t) =
        q.inner z u t := by
    change q.inner z (mfderiv (𝓡 3) (𝓡 3) id z u) (mfderiv (𝓡 3) (𝓡 3) id z t) = _
    rw [mfderiv_id]; rfl
  have hp := Diffeomorph.pullbackMetricCross_symm_eq_iff.mp (pullback_roundPolarFour q s hs)
  exact congrArg (fun G : SmoothRiemannianMetric (𝓡 4) puncturedFourSpace => G.inner x v w) hp

/-- In the canonical Cartesian lift the exact quotient cone coefficients are the constant
Euclidean inner product. In particular every Cartesian derivative of the metric vanishes. -/
theorem pullbackMetricCoefficients_roundShellCover (Q : RoundSphereQuotient V₄ 3)
    {x : V₄} (hx : x ≠ 0) :
    pullbackMetricCoefficients (smoothConeMetric Q.gQuot) (roundShellCover Q) x =
      cartesianFlatMetric := by
  let y : puncturedFourSpace := ⟨x,hx⟩
  let π := roundShellCover Q
  have hπ := ((roundShellCover_smooth Q).contMDiffAt (puncturedFourSpace.isOpen.mem_nhds
    y.property)).mdifferentiableAt (by simp)
  have hr (u : V₄) : mfderiv (𝓡 4) J π x u =
      mfderiv J J (ray Q) (polar.symm y) (mfderiv (𝓡 4) J polar.symm y u) := by
    have h₁ := mfderiv_comp_apply y hπ ((contMDiff_subtype_val
      (I := 𝓡 4) (U := puncturedFourSpace) (n := ∞)).mdifferentiableAt (by simp)) u
    rw [roundShellCover_restrict, mfderiv_subtype_val (I := 𝓡 4) puncturedFourSpace y] at h₁
    exact h₁.symm.trans (mfderiv_comp_apply _ ((ray_smooth Q).mdifferentiableAt (by simp))
      (polar.symm.contMDiff.mdifferentiableAt (by simp)) u)
  ext v w
  rw [pullbackMetricCoefficients_apply]
  let e := Diffeomorph.refl (𝓡 3) Q.Q ∞
  have he : Diffeomorph.pullbackMetricCross Q.gQuot e = Q.gQuot :=
    Diffeomorph.pullbackMetricCross_refl _
  have h₀ := congrFun (roundShellCover_restrict Q) y
  change π x = ray Q (polar.symm y) at h₀
  change (smoothConeMetric Q.gQuot).inner (π x) (mfderiv (𝓡 4) J π x v)
    (mfderiv (𝓡 4) J π x w) = _
  rw [hr,hr,h₀,inner_rayCover Q e Q.gQuot he]
  exact inner_polar_symm y v w

theorem fderiv_pullbackMetricCoefficients_roundShellCover (Q : RoundSphereQuotient V₄ 3)
    {x : V₄} (hx : x ≠ 0) :
    fderiv ℝ (pullbackMetricCoefficients (smoothConeMetric Q.gQuot) (roundShellCover Q)) x = 0 := by
  have he : pullbackMetricCoefficients (smoothConeMetric Q.gQuot) (roundShellCover Q)
      =ᶠ[𝓝 x] fun _ : V₄ => cartesianFlatMetric := by
    filter_upwards [puncturedFourSpace.isOpen.mem_nhds (show x ∈ puncturedFourSpace from hx)]
      with z hz using pullbackMetricCoefficients_roundShellCover Q hz
  rw [he.fderiv_eq]
  exact fderiv_const_apply ..

end DifferentialGeometry.FourManifold
