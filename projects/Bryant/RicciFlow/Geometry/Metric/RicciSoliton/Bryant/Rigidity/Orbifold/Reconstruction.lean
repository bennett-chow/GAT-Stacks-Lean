/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Flat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Reconstruction.Eikonal

/-! # Identification of both orbifold tensors after mass rigidity

The reference polar coordinate becomes distance to one Euclidean center. The same
map to the Bryant model pulls back the metric and the normalized soliton potential.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  {gB : SmoothRiemannianMetric model N} {fB : C^∞⟮model, N; ℝ⟯}

local notation "δ" => euclideanMetric (E := V)

/-- An explicit Riemannian identification with a smooth model in all original
orbifold charts, preserving the very same normalized potential. -/
structure ModelIsometry (g : RiemannianMetric A) (f : SmoothFunction A)
    (gB : SmoothRiemannianMetric model N) (fB : C^∞⟮model, N; ℝ⟯) where
  map : X ≃ₜ N
  trivial : ∀ x, A.Regular x
  smooth_lift : ∀ p, IsLocalDiffeomorph model model ∞ (map ∘ (A.chart p).project)
  isometric_lift : ∀ p (z : (A.chart p).Domain) (v w : TangentSpace model z),
    let D := mfderiv model model (map ∘ (A.chart p).project) z
    (g.lift p).inner z v w = gB.inner (map ((A.chart p).project z)) (D v) (D w)
  potential : ∀ x, fB (map x) = f x

/-- Pull the smooth model identification in mass coordinates back to the original
orbifold atlas. This verifies both differential slots and the potential. -/
def EuclideanIsometry.identifies (exponent : SmoothFunction A)
    (e : EuclideanIsometry (g.conformal exponent)) (T : V ≃ₘ⟮model, model⟯ N)
    (hT : Diffeomorph.pullbackMetricCross gB T = e.originalMetric exponent)
    (hpotential : ∀ y, fB (T y) = e.euclideanFunction f y) : ModelIsometry g f gB fB where
  map := e.map.trans T.toHomeomorph
  trivial := e.trivial
  smooth_lift p z := (e.smooth_lift p z).comp model N (T.isLocalDiffeomorph _)
  isometric_lift p z v w := by
    have h := e.originalMetric_pullback exponent p z v w
    dsimp only at h
    rw [← hT] at h
    erw [Diffeomorph.pullbackMetricCross_inner] at h
    change (g.lift p).inner z v w = gB.inner _ (mfderiv model model
      (T ∘ (e.map ∘ (A.chart p).project)) z v) (mfderiv model model
      (T ∘ (e.map ∘ (A.chart p).project)) z w)
    rw [mfderiv_comp z (T.mdifferentiable (by simp) _)
      ((e.smooth_lift p z).mdifferentiableAt (by simp))]
    exact h
  potential x := (hpotential (e.map x)).trans (e.euclideanFunction_apply f x)

/-- The post-mass reconstruction for a specified spherical Bryant reference. -/
theorem identifies_of_flattening [T3Space N] (hs : SolitonEquations g f)
    (hmin : ∃ p, f p = 0) {φ B ρ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hBs : ContDiff ℝ ∞ B)
    (hB₀ : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ z > 0, B z < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c)
    (e₁ : EuclideanIsometry (g.conformal (f.profile (fun z => φ (z + c))
      (hφ.comp (contDiff_id.add contDiff_const)))))
    (hρ₀ : ρ 0 = 0) (hρmono : StrictMonoOn ρ (Ici 0))
    (hρct : ContinuousOn ρ (Ici 0)) (hρsmooth : ContDiffOn ℝ 2 ρ (Ioi 0))
    (hρ' : ∀ z > 0, HasDerivAt ρ (Real.exp (φ z) / Real.sqrt (1 - B z)) z)
    (hfB : ∀ q, 0 ≤ fB q) (D : N ≃ₘ⟮model, model⟯ V)
    (hD : Diffeomorph.pullbackMetricCross δ D =
      conformalMetricOfContDiff gB (fun q => φ (fB q)) (hφ.contMDiff.comp fB.contMDiff))
    (hrad : ∀ q, ρ (fB q) = ‖D q‖) : Nonempty (ModelIsometry g f gB fB) := by
  obtain ⟨rfl, hR⟩ := hs.phase_zero_of_flattening hmin hφ hB₀ hB' hB hflat hc e₁
  let exponent := f.profile φ hφ
  have e : EuclideanIsometry (g.conformal exponent) := by simpa only [add_zero] using e₁
  let F := e.euclideanFunction f
  let q := e.originalMetric exponent
  let E := Diffeomorph.refl model V ∞
  have hn (y : V) : 0 ≤ F y := hs.potential_nonneg (e.map.symm y)
  have hzero : ∃ y, F y = 0 := by
    obtain ⟨p, hp⟩ := hmin
    exact ⟨e.map p, (e.euclideanFunction_apply f p).trans hp⟩
  have hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff q (fun y => φ (F y)) (hφ.contMDiff.comp F.contMDiff) := by
    rw [Diffeomorph.pullbackMetricCross_refl]
    exact e.conformal_originalMetric φ hφ
  have henergy (y : V) : q.inner y (gradFun q F y) (gradFun q F y) = 1 - B (F y) := by
    obtain ⟨p, rfl⟩ := e.map.surjective y
    change normGradSqFun q F (e.map p) = 1 - B (e.euclideanFunction f (e.map p))
    rw [e.euclideanFunction_apply, e.originalMetric_energy exponent f p]
    have hHam := (hs p).hamilton (A.chart p).origin
    change g.scalar p + g.energy f p = 1 at hHam
    rw [hR] at hHam
    linarith
  have hdisc : IsDiscrete {y : V | F y = 0} := by
    have h := discrete_zero_set hs hBs hB₀ hB'.deriv (fun p => (hR p).ge)
    have hZ : {y : V | F y = 0} = e.map '' {p : X | f p = 0} := by
      ext y
      obtain ⟨p, rfl⟩ := e.map.surjective y
      change e.euclideanFunction f (e.map p) = 0 ↔ e.map p ∈ e.map '' {x | f x = 0}
      rw [e.euclideanFunction_apply]
      constructor
      · exact fun hp => ⟨p, hp, rfl⟩
      · rintro ⟨q, hq, heq⟩
        exact e.map.injective heq ▸ hq
    rw [hZ]
    exact h.image e.map.isInducing
  have hρpos (z : ℝ) (hz : 0 < z) : 0 < ρ z := hρ₀ ▸ hρmono self_mem_Ici hz.le hz
  obtain ⟨a, ha⟩ := exists_center_of_flattening_energy hn hzero hφ hρ₀ hρct hρpos
    hρsmooth hρ' hB henergy hdisc E hE
  obtain ⟨T, hT, hfT⟩ := identifies_of_euclidean_radii hφ hρmono.injOn hn hfB E D a hE hD ha hrad
  exact ⟨e.identifies exponent T hT hfT⟩

end BryantOrbifold
