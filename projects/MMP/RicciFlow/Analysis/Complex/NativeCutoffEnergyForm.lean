/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CompactCutoffEnergy
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

/-!
# Original pointwise cutoff energy normalization

The gradient is the actual metric gradient on the original tangent bundle.
Native mixed trace identifies the exact top form, including all factorials.
No compactness or Kahler closedness is needed for the pointwise identity.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace ComplexManifold.NativeCutoffEnergyForm
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Operator
open PotentialCurrent

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem cutoff_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] =
      (mvfderiv 𝓘(ℝ, E) u x w * mvfderiv 𝓘(ℝ, E) u x (J x v) -
        mvfderiv 𝓘(ℝ, E) u x v * mvfderiv 𝓘(ℝ, E) u x (J x w)) / 2 := by
  rw [differentialWedge_apply, Fin.sum_univ_two]
  simp [manifoldDc_apply, show Fin.removeNth (1 : Fin 2) ![v, w] (0 : Fin 1) = v from rfl]
  ring

private theorem cutoff_invariant (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∀ x v w, differentialWedge u (manifoldDc J u u.contMDiff) x ![J x v, J x w] =
      differentialWedge u (manifoldDc J u u.contMDiff) x ![v, w] := by
  intro x v w
  rw [cutoff_apply, cutoff_apply]
  simp only [J, canonicalRealTangentJ_sq, map_neg]
  ring

omit [FiniteDimensional ℂ E] in
private theorem power_apply (A : Form E M 2) (x : M) (p : ℕ) :
    (formWedgePow A p x : E [⋀^Fin (2 * p)]→L[ℝ] ℝ) =
      MixedTrace.exteriorPower (A x) p := by
  induction p with
  | zero => ext v; rfl
  | succ p ih =>
    change ContinuousAlternatingMap.domDomCongr (finCongr _)
      ((A x : E [⋀^Fin 2]→L[ℝ] ℝ) ∧[ℝ] (formWedgePow A p x)) = _
    rw [ih]
    rfl

private theorem energy_assoc {n : ℕ} (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (T : Form E M (2 * n)) :
    castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
      (differentialWedge u (wedge (manifoldDc J u u.contMDiff) T)) =
    castForm (by omega : 2 + 2 * n = 2 * (n + 1))
      (wedge (differentialWedge u (manifoldDc J u u.contMDiff)) T) := by
  let du := exteriorDerivative (ofFunctionMap u)
  change castForm _ (castForm (by omega) (wedge du (wedge (manifoldDc J u u.contMDiff) T))) =
    castForm _ (wedge (castForm (by omega) (wedge du (manifoldDc J u u.contMDiff))) T)
  rw [castForm_wedge_left, castForm_castForm, castForm_castForm]
  have he := wedge_assoc du (manifoldDc J u u.contMDiff) T
  change castForm (by omega : 1 + (1 + 2 * n) = 1 + 1 + 2 * n)
    (wedge du (wedge (manifoldDc J u u.contMDiff) T)) =
    wedge (wedge du (manifoldDc J u u.contMDiff)) T at he
  rw [← he, castForm_castForm]


/-- The original complex trace of du wedge dCu is half the actual squared
metric-gradient length, with the canonical dC=-du(Jv)/2 convention. -/
theorem complexTrace_cutoff {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    MixedTrace.complexTrace g (differentialWedge u (manifoldDc J u u.contMDiff)) x =
      (1 / 2 : ℝ) * g.inner x (gradFun g u x) (gradFun g u x) := by
  obtain ⟨e, hJ, he⟩ := MixedTrace.exists_normalizingFrame hd g hg x
  rw [MixedTrace.complexTrace_eq_normalizedSum g _ (cutoff_invariant u) x e hJ he]
  let z := e (gradFun g u x)
  have hdu (v : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) u x v = inner ℝ z (e v) :=
    (inner_gradFun g u x v).symm.trans (he _ _)
  have hr (i : Fin (n + 1)) : mvfderiv 𝓘(ℝ, E) u x (e.symm (basisVector (n + 1) i)) =
      (z i).re := by
    rw [hdu, e.apply_symm_apply]
    simp [basisVector, PiLp.inner_apply, apply_ite]
  have hi (i : Fin (n + 1)) :
      mvfderiv 𝓘(ℝ, E) u x (J x (e.symm (basisVector (n + 1) i))) = (z i).im := by
    rw [hdu, hJ, e.apply_symm_apply]
    simp [basisVector, PiLp.inner_apply, apply_ite]
  have hn : g.inner x (gradFun g u x) (gradFun g u x) =
      ∑ i : Fin (n + 1), ((z i).re ^ 2 + (z i).im ^ 2) := by
    rw [he]
    change inner ℝ z z = _
    have hcoords (v w : Model (n + 1)) : inner ℝ v w =
        ∑ i : Fin (n + 1), ((v i).re * (w i).re + (v i).im * (w i).im) := by
      simp [PiLp.inner_apply, Complex.inner, mul_comm]
    rw [hcoords]
    simp only [pow_two]
  rw [hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cutoff_apply]
  simp only [J, canonicalRealTangentJ_sq, map_neg]
  rw [hr i, hi i]
  ring

/-- Exact pointwise energy/volume identity on the original tangent fibre.
In complex dimension n+1 the multiplier on du wedge dCu wedge omega^n is 2/n!. -/
theorem cutoff_energy_form {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    g.inner x (gradFun g u x) (gradFun g u x) •
      (((n + 1).factorial : ℝ)⁻¹ • (formWedgePow (canonicalFundamentalForm g) (n + 1) x)) =
    (2 / (n.factorial : ℝ)) •
      ((castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
        (differentialWedge u (wedge (manifoldDc J u u.contMDiff)
          (formWedgePow (canonicalFundamentalForm g) n)))) x) := by
  have h := MixedTrace.complexTrace_smul_volumeForm hd g
    (differentialWedge u (manifoldDc J u u.contMDiff)) hg (cutoff_invariant u) x
  rw [complexTrace_cutoff hd g hg u x, ← power_apply (canonicalFundamentalForm g)] at h
  have hright : MixedTrace.mixedTop n
      (differentialWedge u (manifoldDc J u u.contMDiff) x) (canonicalFundamentalForm g x) =
      (n.factorial : ℝ)⁻¹ • ((castForm (by omega)
        (differentialWedge u (wedge (manifoldDc J u u.contMDiff)
          (formWedgePow (canonicalFundamentalForm g) n)))) x) := by
    rw [energy_assoc u (formWedgePow (canonicalFundamentalForm g) n)]
    change (n.factorial : ℝ)⁻¹ • ContinuousAlternatingMap.domDomCongr (finCongr _)
      ((differentialWedge u (manifoldDc J u u.contMDiff) x) ∧[ℝ]
        MixedTrace.exteriorPower (canonicalFundamentalForm g x) n) = _
    rw [← power_apply (canonicalFundamentalForm g) x n]
    rfl
  rw [hright] at h
  let V : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ :=
    formWedgePow (canonicalFundamentalForm g) (n + 1) x
  let F : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ :=
    (castForm (by omega) (differentialWedge u (wedge (manifoldDc J u u.contMDiff)
      (formWedgePow (canonicalFundamentalForm g) n)))) x
  have h' : ((1 / 2 : ℝ) * g.inner x (gradFun g u x) (gradFun g u x)) •
      (((n + 1).factorial : ℝ)⁻¹ • V) = (n.factorial : ℝ)⁻¹ • F := h
  change g.inner x (gradFun g u x) (gradFun g u x) •
    (((n + 1).factorial : ℝ)⁻¹ • V) = (2 / (n.factorial : ℝ)) • F
  have hh := congrArg (fun a : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ => (2 : ℝ) • a) h'
  simp only [smul_smul] at hh ⊢
  convert hh using 1 <;> congr 1
  all_goals ring

end ComplexManifold.NativeCutoffEnergyForm
