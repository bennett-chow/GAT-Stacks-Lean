import IndexTheory.SpinCIndex.Applications.IntegralParamOrientation

/-!
# Nonzero original integral local orientation classes

The actual coefficient map and smooth relative comparison transfer the
existing nonzero smooth model-simplex class back to the ORIGINAL integral
class. This uses Ayush's local bump/Stokes nonvanishing proof, but no global
integration calibration or index theorem. Nonvanishing does NOT establish
integral primitivity. The coherent local class is consequently nonzero at
every point, without a global nonemptiness or connectedness premise.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralOrientedClassNonzero
open IntegralModelSimplex IntegralParamOrientation OrientedBallLocalHomology LocalHomologyTransition
open IntegralSmoothRelativeSimplex IntegralRealRelativeHomology SmoothRealRelativeHomology

theorem integralModelSimplex_ne_zero (m : ℕ) : integralModelSimplex m ≠ 0 := by
  let U : Opens (Fin (m + 1) → ℝ) := ⟨({0}ᶜ : Set _), isClosed_singleton.isOpen_compl⟩
  have hfaces : ∀ (i : Fin (m + 2)) x, ((tauSimplex (m + 1)).face i).1 x ∈ U :=
    tauFace_mem_punctured m
  have h := coefficientRelativeHomology_integralSmoothRelativeClass
    (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := Fin (m + 1) → ℝ) m U
    (tauSimplex (m + 1)) hfaces
  intro hz
  have hz' := congrArg (coefficientRelativeHomology (m + 1) (U : Set (Fin (m + 1) → ℝ))) hz
  have hz0 := (coefficientRelativeHomology (m + 1) (U : Set (Fin (m + 1) → ℝ))).map_zero
  have hz'' := hz'.trans hz0
  apply locRelClass_tau_ne_zero_punctured m
  apply (localSmoothToRealHomology_bijective 𝓘(ℝ, Fin (m + 1) → ℝ) U (m + 1)).injective
  rw [map_zero]
  exact h.symm.trans hz''

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ}

theorem orientedModelLocalClass_ne_zero (o : ManifoldOrientation I M (m + 1)) (x : M) :
    orientedModelLocalClass o x ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o x
  have hx : x ∈ ψ.imageOpens :=
    ⟨0, ψ.closedBall_subset (Metric.mem_closedBall_self (by norm_num)), hψ⟩
  intro hzero
  have h := orientedModelLocalClass_normalized o ψ x hx
  rw [hzero, map_zero] at h
  exact integralModelSimplex_ne_zero m h.symm

end IndexTheory.SpinCIndex.IntegralOrientedClassNonzero
