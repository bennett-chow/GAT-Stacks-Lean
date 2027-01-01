/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import LeviMatrix
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartAnalytic

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

open DifferentialGeometry.PDE.RicciFlow Matrix
open scoped ComplexOrder Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Use any complex frame of the ambient tangent coordinates. The
composition law for the Levi form applies also to a noninvertible map. -/
theorem levi_local {g : E → F} {P : F → ℝ} {a : E}
    (hd : ∀ᶠ z in 𝓝 a, ContDiffAt ℂ ∞ g z ∧ ContDiffAt ℝ ∞ P (g z) ∧
      ∀ w, w ≠ 0 → 0 < nativeDiscLevi P (g z) w) :
    ∃ (m : ℕ) (u : Fin m → E → ℂ) (H : E → Matrix (Fin m) (Fin m) ℂ),
      ContinuousAt H a ∧ ∀ᶠ z in 𝓝 a, (∀ i, AnalyticAt ℂ (u i) z) ∧ (H z).PosDef ∧
        let A := fderiv ℂ (fun y i => u i y) z
        ∀ w, nativeDiscLevi (P ∘ g) z w = (star (A w) ⬝ᵥ H z *ᵥ A w).re := by
  let m := Module.finrank ℂ F
  let e : F ≃L[ℂ] (Fin m → ℂ) := (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv
  let u := e ∘ g
  let Q := P ∘ e.symm
  have eq : Q ∘ u = P ∘ g := by ext y; simp [Q, u]
  have hq : ∀ᶠ z in 𝓝 a, ContDiffAt ℂ ∞ u z ∧ ContDiffAt ℝ ∞ Q (u z) ∧
      ∀ w, w ≠ 0 → 0 < nativeDiscLevi Q (u z) w := by
    filter_upwards [hd] with z hz
    have h : e.symm (u z) = g z := e.symm_apply_apply _
    have hp : ContDiffAt ℝ ∞ P (e.symm (u z)) := h.symm ▸ hz.2.1
    refine ⟨e.contDiff.contDiffAt.comp z hz.1,
      hp.comp _ (e.symm.contDiff.contDiffAt.restrict_scalars ℝ), fun w hw => ?_⟩
    rw [show Q = P ∘ e.symm from rfl, (native_disc_pullback e.symm P (u z)
      e.symm.contDiff.contDiffAt (hp.of_le (by simp))).2 w, h,
      show fderiv ℂ e.symm (u z) = e.symm.toContinuousLinearMap from
        e.symm.toContinuousLinearMap.hasFDerivAt.fderiv]
    exact hz.2.2 (e.symm w) (fun he => hw (e.symm.injective (he.trans (map_zero _).symm)))
  have ca := hq.self_of_nhds
  refine ⟨m, fun i z => u z i, leviMatrix Q ∘ u,
    (levi_matrix ca.2.1 ca.2.2).1.comp ca.1.continuousAt, ?_⟩
  obtain ⟨U, sub, ho, ha⟩ := mem_nhds_iff.mp hq
  have au := native_disc_chart_analytic u U ho fun z hz => (sub hz).1
  filter_upwards [ho.eventually_mem ha] with z hz
  obtain ⟨hu, hp, pos⟩ := sub hz
  obtain ⟨_, hH, hform⟩ := levi_matrix hp pos
  refine ⟨fun i => ((ContinuousLinearMap.proj i :
    (Fin m → ℂ) →L[ℂ] ℂ).analyticAt _).comp (au z hz), hH, ?_⟩
  intro A w
  rw [← eq, (native_disc_pullback u Q z (hu.of_le (by simp)) (hp.of_le (by simp))).2 w]
  exact hform _

end MMPCheck
end
