/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParam

/-! # Isometric transport of the coordinate length distance and the centre energy

Hamilton 1995, *A compactness property for solutions of the Ricci flow*, §4 (the centre of
mass is intrinsic); used by the centre-of-mass gluing `LimitRowGlueCenterStatement` (Bamler II,
arXiv v2, Theorem 9.31) to compare the centres of mass that G2
(`ParamCenterOfMassConvergenceStatement`) produces in two different charts.

* `coordEDist_le_of_isometricOn`: a `C¹` map `χ` from an open `U` into `V` whose differential
  carries the quadratic form of `g` to that of `h` does not increase `coordEDist`: it maps each
  admissible path of `U` to an admissible path of `V` of the same length.
* `coordEDist_eq_of_isometricOn`: with a `C¹` isometric inverse `χ'`, equality.
* `coordCenterEnergy_eq_of_isometricOn`: hence the centre energies agree,
  `E_V(χ y; χ ∘ p) = E_U(y; p)` for `y` and all points in `U`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology ENNReal Manifold

namespace RicciFlow.Analysis.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Isometric maps do not increase the coordinate length distance.** If `χ` is `C¹` on an open
`U`, maps `U` into `V`, and `h (χ z) (Dχ v) (Dχ v) = g z v v` on `U`, then
`coordEDist V h (χ x) (χ y) ≤ coordEDist U g x y`. -/
theorem coordEDist_le_of_isometricOn {U : Set E} {V : Set F} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {h : F → F →L[ℝ] F →L[ℝ] ℝ} {χ : E → F} (hU : IsOpen U) (hχ : ContDiffOn ℝ 1 χ U)
    (hmaps : MapsTo χ U V)
    (hiso : ∀ z ∈ U, ∀ v : E, h (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z v) = g z v v)
    (x y : E) : coordEDist V h (χ x) (χ y) ≤ coordEDist U g x y := by
  unfold coordEDist
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun hγU => ?_
  have hcont : Continuous fun t => χ (γ t) :=
    hχ.continuousOn.comp_continuous γ.continuous hγU
  let η : Path (χ x) (χ y) := ⟨⟨fun t => χ (γ t), hcont⟩, by simp, by simp⟩
  have hfun : (η : unitInterval → F) = χ ∘ (γ : unitInterval → E) := rfl
  have hχat : ∀ t, ContDiffAt ℝ 1 χ (γ t) := fun t => hχ.contDiffAt (hU.mem_nhds (hγU t))
  have hη : CMDiff 1 η := by
    rw [hfun]
    intro t
    exact (hχat t).contMDiffAt.comp t (hγ t)
  refine iInf_le_of_le η (iInf_le_of_le hη (iInf_le_of_le (fun t => hmaps (hγU t)) ?_))
  refine le_of_eq (lintegral_congr fun t => ?_)
  have hχd : MDiffAt χ (γ t) := (hχat t).contMDiffAt.mdifferentiableAt one_ne_zero
  have hγd : MDiffAt (γ : unitInterval → E) t := (hγ t).mdifferentiableAt one_ne_zero
  have key : mfderiv% (η : unitInterval → F) t 1 =
      fderiv ℝ χ (γ t) (mfderiv% γ t 1 : E) := by
    rw [hfun, mfderiv_comp_apply t hχd hγd, mfderiv_eq_fderiv]
    rfl
  rw [key]
  change ENNReal.ofReal (Real.sqrt (h (χ (γ t)) _ _)) = _
  exact congrArg (fun r => ENNReal.ofReal (Real.sqrt r)) (hiso _ (hγU t) _)

/-- **Isometric diffeomorphisms preserve the coordinate length distance.** With `χ : U → V` and
`χ' : V → U` both `C¹`, mutually inverse on `U`, `V` open and isometric for `g`, `h`, the
distance `coordEDist` is preserved for points of `U`. -/
theorem coordEDist_eq_of_isometricOn {U : Set E} {V : Set F} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {h : F → F →L[ℝ] F →L[ℝ] ℝ} {χ : E → F} {χ' : F → E} (hU : IsOpen U) (hV : IsOpen V)
    (hχ : ContDiffOn ℝ 1 χ U) (hχ' : ContDiffOn ℝ 1 χ' V) (hmaps : MapsTo χ U V)
    (hmaps' : MapsTo χ' V U) (hleft : ∀ z ∈ U, χ' (χ z) = z)
    (hiso : ∀ z ∈ U, ∀ v : E, h (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z v) = g z v v)
    (hiso' : ∀ w ∈ V, ∀ v : F, g (χ' w) (fderiv ℝ χ' w v) (fderiv ℝ χ' w v) = h w v v)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    coordEDist V h (χ x) (χ y) = coordEDist U g x y := by
  refine le_antisymm (coordEDist_le_of_isometricOn hU hχ hmaps hiso x y) ?_
  have h2 := coordEDist_le_of_isometricOn hV hχ' hmaps' hiso' (χ x) (χ y)
  rwa [hleft x hx, hleft y hy] at h2

/-- **Isometric transport of the centre energy.** Under the hypotheses of
`coordEDist_eq_of_isometricOn`, for `y` and all points `p i` in `U`, the energy of the image
configuration at `χ y` for `h` on `V` equals the energy of `p` at `y` for `g` on `U`. -/
theorem coordCenterEnergy_eq_of_isometricOn {ι : Type*} {U : Set E} {V : Set F}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ} {χ : E → F} {χ' : F → E}
    (hU : IsOpen U) (hV : IsOpen V) (hχ : ContDiffOn ℝ 1 χ U) (hχ' : ContDiffOn ℝ 1 χ' V)
    (hmaps : MapsTo χ U V) (hmaps' : MapsTo χ' V U) (hleft : ∀ z ∈ U, χ' (χ z) = z)
    (hiso : ∀ z ∈ U, ∀ v : E, h (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z v) = g z v v)
    (hiso' : ∀ w ∈ V, ∀ v : F, g (χ' w) (fderiv ℝ χ' w v) (fderiv ℝ χ' w v) = h w v v)
    (w : ι → ℝ) {p : ι → E} (hp : ∀ i, p i ∈ U) {y : E} (hy : y ∈ U) :
    coordCenterEnergy V h w (fun i => χ (p i)) (χ y) = coordCenterEnergy U g w p y := by
  unfold coordCenterEnergy
  congr 1
  refine finsum_congr fun i => ?_
  rw [coordEDist_eq_of_isometricOn hU hV hχ hχ' hmaps hmaps' hleft hiso hiso' hy (hp i)]

end RicciFlow.Analysis.Manifold
