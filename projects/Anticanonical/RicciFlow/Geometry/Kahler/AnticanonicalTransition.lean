/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalFrames
import RicciFlow.Geometry.Kahler.ComplexBundleReal

/-! # Regularity of the determinant transition function -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication of complex numbers is smooth over the real base field. -/
theorem realSmoothComplexMul {n : ℕ∞ω} : ContMDiffMul 𝓘(ℝ, ℂ) n ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨continuous_mul, fun x y => ?_⟩
    simp only [mfld_simps]
    rw [contDiffOn_univ]
    exact contDiff_mul

/-- Scalar transition taking coefficients in the frame at `q` to those in the frame at `p`. -/
def anticanonicalTransition (q p x : M) : ℂ :=
  LinearMap.det (complexTangentTransition (E := E) q p x).toLinearEquiv.toLinearMap

omit [FiniteDimensional ℂ E] in
theorem anticanonicalTransition_ne_zero (q p x : M) :
    anticanonicalTransition (E := E) q p x ≠ 0 :=
  (complexTangentTransition (E := E) q p x).toLinearEquiv.isUnit_det'.ne_zero

theorem anticanonicalTransition_contMDiffAt (q p : M) {x : M}
    (hq : x ∈ (chartAt E q).source) (hp : x ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (anticanonicalTransition (E := E) q p) x := by
  let _ : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := realSmoothComplexMul
  let e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) q
  let e' := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p
  let b := Module.finBasis ℂ E
  have hT := contMDiffOn_complexToReal
    (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := ∞) e e')
  have hx : x ∈ e.baseSet ∩ e'.baseSet := ⟨by simpa [e] using hq, by simpa [e'] using hp⟩
  have h := hT.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds hx)
  let A := fun y => (complexTangentTransition (E := E) q p y).toContinuousLinearMap
  have hentry (i j : Fin (Module.finrank ℂ E)) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => b.coord i (A y (b j))) x := by
    let ev := (ContinuousLinearMap.apply ℂ E (b j)).restrictScalars ℝ
    let c := (b.coord i).toContinuousLinearMap.restrictScalars ℝ
    exact c.contMDiff.contMDiffAt.comp x (ev.contMDiff.contMDiffAt.comp x h)
  have heq (y : M) : anticanonicalTransition (E := E) q p y =
      (LinearMap.toMatrix b b (A y).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [show anticanonicalTransition (E := E) q p = _ from funext heq]
  simp only [Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContMDiffAt.sum
  intro σ _
  apply ContMDiffAt.mul contMDiffAt_const
  apply ContMDiffAt.prod
  intro j _
  exact hentry _ _

end RicciFlow.Geometry.Kahler
