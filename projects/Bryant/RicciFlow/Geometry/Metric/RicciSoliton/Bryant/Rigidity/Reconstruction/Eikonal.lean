/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Reconstruction.Isometry
import DifferentialGeometry.Geometry.Operator.Pullback
import Mathlib.Topology.DiscreteSubset

/-! # The eikonal radius in Euclidean coordinates after mass rigidity -/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => DifferentialGeometry.euclideanMetric (E := Euc 4)

/-- Identify the geometric gradient in the constant metric with the Hilbert-space gradient. -/
theorem euclidean_gradFun (t : Euc 4 → ℝ) (x : Euc 4) :
    gradFun δ t x = gradient t x := by
  apply ext_inner_right (E := Euc 4) ℝ
  intro v
  rw [inner_gradient_left]
  have he := inner_gradFun δ t x v
  rw [mfderiv_eq_fderiv] at he
  exact he

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]

/-- Squared Euclidean gradient norm pulled back by the specific mass-theorem diffeomorphism. -/
theorem gradSq_euclidean_pullback (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4) (t : Euc 4 → ℝ) (p : M)
    (ht : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) t (E p)) :
    let g := Diffeomorph.pullbackMetricCross δ E
    g.inner p (gradFun g (t ∘ E) p) (gradFun g (t ∘ E) p) = ‖gradient t (E p)‖ ^ 2 := by
  dsimp only
  have h := gradientFun_pullbackCross δ E t p ht
  change gradFun _ (t ∘ E) p =
    (E.mfderivToContinuousLinearEquiv (by simp) p).symm (gradFun δ t (E p)) at h
  rw [Diffeomorph.pullbackMetricCross_inner, h,
    ← E.mfderivToContinuousLinearEquiv_coe (by simp), euclideanMetric_inner]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change @inner ℝ (Euc 4) _ (gradFun δ t (E p) : Euc 4) (gradFun δ t (E p)) = _
  calc
    _ = @inner ℝ (Euc 4) _ (gradient t (E p)) (gradient t (E p)) := by rw [euclidean_gradFun]
    _ = _ := real_inner_self_eq_norm_sq _

variable [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

omit [SigmaCompactSpace M] [T3Space M] in
/-- The Bryant polar change of variable has unit gradient in the conformally flat metric
wherever the potential is positive. -/
theorem radial_eikonal_of_energy
    {φ ρ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : M) (hB : B (f p) < 1)
    (hsq : g.inner p (gradFun g f p) (gradFun g f p) = 1 - B (f p))
    (hρ' : HasDerivAt ρ (Real.exp (φ (f p)) / Real.sqrt (1 - B (f p))) (f p)) :
    let ghat := conformalMetricOfContDiff g (fun y => φ (f y)) (hφ.contMDiff.comp f.contMDiff)
    ghat.inner p (gradFun ghat (fun y => ρ (f y)) p) (gradFun ghat (fun y => ρ (f y)) p) = 1 := by
  dsimp only
  have hgrad := gradFun_comp g hρ'.differentiableAt (f.contMDiff.mdifferentiable (by simp) p)
  have hpos : 0 < 1 - B (f p) := sub_pos.mpr hB
  have hscale : Real.exp (2 * φ (f p)) = Real.exp (φ (f p)) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [conformalMetricOfContDiff_inner, gradFun_conformalMetricOfContDiff, hgrad, hρ'.deriv]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hsq, Real.exp_neg, hscale]
  have ha := Real.exp_ne_zero (φ (f p))
  have hb := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  nlinarith [Real.sq_sqrt hpos.le]

/-- The Bryant polar change of variable has unit gradient in the conformally flat metric
wherever the potential is positive. -/
theorem NormalizedSmoothSoliton.radial_eikonal (hs : NormalizedSmoothSoliton g f)
    {φ ρ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : M) (hB : B (f p) < 1)
    (hR : metricScalarAt g p = B (f p))
    (hρ' : HasDerivAt ρ (Real.exp (φ (f p)) / Real.sqrt (1 - B (f p))) (f p)) :
    let ghat := conformalMetricOfContDiff g (fun y => φ (f y)) (hφ.contMDiff.comp f.contMDiff)
    ghat.inner p (gradFun ghat (fun y => ρ (f y)) p) (gradFun ghat (fun y => ρ (f y)) p) = 1 := by
  apply radial_eikonal_of_energy hφ p hB _ hρ'
  have hnorm := (hs.2.2.2.2.2.2.2 p).2
  linarith

omit [SigmaCompactSpace M] in
/-- The potential in Euclidean coordinates is radial about one center. The radius needs
to be smooth only above zero, and each zero of the potential may initially be isolated
independently of the others. -/
theorem exists_center_of_flattening_energy (hnonneg : ∀ p, 0 ≤ f p) (hmin : ∃ p, f p = 0)
    {φ ρ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hρ₀ : ρ 0 = 0)
    (hρct : ContinuousOn ρ (Ici 0)) (hρpos : ∀ z > 0, 0 < ρ z)
    (hρsmooth : ContDiffOn ℝ 2 ρ (Ioi 0))
    (hρ' : ∀ z > 0, HasDerivAt ρ (Real.exp (φ z) / Real.sqrt (1 - B z)) z)
    (hB : ∀ z > 0, B z < 1)
    (henergy : ∀ p, g.inner p (gradFun g f p) (gradFun g f p) = 1 - B (f p))
    (hdiscrete : IsDiscrete {p : M | f p = 0})
    (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4) (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p)) (hφ.contMDiff.comp f.contMDiff)) :
    ∃ a : Euc 4, ∀ p, ρ (f p) = dist (E p) a := by
  let F := fun x : Euc 4 => f (E.symm x)
  let t := fun x : Euc 4 => ρ (F x)
  have hF : ContDiff ℝ ∞ F := (f.contMDiff.comp E.symm.contMDiff).contDiff
  have hn (x : Euc 4) : 0 ≤ F x := hnonneg _
  have hzp {x : Euc 4} : t x = 0 ↔ F x = 0 := by
    rcases (hn x).eq_or_lt with hx | hx
    · simp [t, hx.symm, hρ₀]
    · exact iff_of_false (hρpos _ hx).ne' hx.ne'
  have hpos {x : Euc 4} : 0 < t x ↔ 0 < F x := by
    rcases (hn x).eq_or_lt with hx | hx
    · simp [t, hx.symm, hρ₀]
    · exact iff_of_true (hρpos _ hx) hx
  have htct : Continuous t := hρct.comp_continuous hF.continuous hn
  have htn (x : Euc 4) : 0 ≤ t x := by
    rcases (hn x).eq_or_lt with hx | hx
    · exact (hzp.mpr hx.symm).ge
    · exact (hpos.mpr hx).le
  have htzero : {x : Euc 4 | t x = 0} = E '' {p : M | f p = 0} := by
    ext x
    change t x = 0 ↔ ∃ p, f p = 0 ∧ E p = x
    rw [hzp]
    constructor
    · exact fun hx => ⟨E.symm x, hx, E.apply_symm_apply x⟩
    · rintro ⟨p, hp, rfl⟩
      simpa [F] using hp
  have hd : DiscreteTopology {x : Euc 4 // t x = 0} := by
    apply isDiscrete_iff_discreteTopology.mp
    change IsDiscrete {x : Euc 4 | t x = 0}
    rw [htzero]
    exact hdiscrete.image E.toHomeomorph.isInducing
  have htreg : ContDiffOn ℝ 2 t {x | 0 < t x} :=
    hρsmooth.comp ((hF.of_le (by decide)).contDiffOn) (fun _ hx => hpos.mp hx)
  have hne : ∃ x, t x = 0 := by
    obtain ⟨p, hp⟩ := hmin
    exact ⟨E p, hzp.mpr (by simpa [F] using hp)⟩
  have hgrad (x : Euc 4) (hx : 0 < t x) : ‖gradient t x‖ = 1 := by
    let p := E.symm x
    have he : E p = x := E.apply_symm_apply x
    have hfp : 0 < f p := hpos.mp hx
    have htx : DifferentiableAt ℝ t x :=
      (htreg.contDiffAt ((isOpen_lt continuous_const htct).mem_nhds hx)).differentiableAt
        (by decide)
    have hnorm := gradSq_euclidean_pullback E t p (he ▸ htx.mdifferentiableAt)
    have hcomp : t ∘ E = fun y => ρ (f y) := by
      funext y
      simp [t, F]
    dsimp only at hnorm
    rw [hcomp, hE, radial_eikonal_of_energy hφ p (hB _ hfp) (henergy p) (hρ' _ hfp), he] at hnorm
    nlinarith [norm_nonneg (gradient t x)]
  obtain ⟨a, ⟨_, ha⟩, _⟩ := eikonalDistance 4 t htct htn hne hd htreg hgrad
  exact ⟨a, fun p => by simpa [t, F] using ha (E p)⟩

/-- The potential in Euclidean coordinates is radial about one center. The radius needs
to be smooth only above zero, and each zero of the potential may initially be isolated
independently of the others. -/
theorem NormalizedSmoothSoliton.exists_center_of_flattening (hs : NormalizedSmoothSoliton g f)
    {φ ρ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hρ₀ : ρ 0 = 0)
    (hρct : ContinuousOn ρ (Ici 0)) (hρpos : ∀ z > 0, 0 < ρ z)
    (hρsmooth : ContDiffOn ℝ 2 ρ (Ioi 0))
    (hρ' : ∀ z > 0, HasDerivAt ρ (Real.exp (φ z) / Real.sqrt (1 - B z)) z)
    (hB : ∀ z > 0, B z < 1) (hR : ∀ p, metricScalarAt g p = B (f p))
    (hdiscrete : IsDiscrete {p : M | f p = 0})
    (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4) (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p)) (hφ.contMDiff.comp f.contMDiff)) :
    ∃ a : Euc 4, ∀ p, ρ (f p) = dist (E p) a := by
  apply exists_center_of_flattening_energy hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hφ hρ₀ hρct
    hρpos hρsmooth hρ' hB _ hdiscrete E hE
  intro p
  have hnorm := (hs.2.2.2.2.2.2.2 p).2
  linarith only [hnorm, hR p]

end BryantBlueprint
