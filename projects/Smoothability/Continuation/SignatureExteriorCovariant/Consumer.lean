import Continuation.SignatureExteriorCovariant.All

/-! Consumers of the original exterior/covariant identities, including a nonzero model form. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

example (α : DifferentialForm I M 0) (x : M) :
    exteriorDerivative α x = TauCeti.mextDeriv (fun y => α y) x :=
  exteriorDerivative_eq_mextDeriv α x

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

variable [FiniteDimensional ℝ E] [T2Space M]

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M 3) (x : M) (ht : cov.torsion x = 0)
    (v : Fin 4 → TangentSpace I x) :
    exteriorDerivative α x v = ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
      totalNabla0SFun 3 cov (AlternatingSection.toMultilinearSection α) x
        (Fin.cons (v i) (i.removeNth v)) :=
  exteriorDerivative_apply_eq_totalNabla cov α x ht v

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (x : M) (X u v w : TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (exteriorDerivative α)) x
        ![X, u, v, w] =
      let A := metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α))
      A x ![X, u, v, w] - A x ![X, v, u, w] + A x ![X, w, u, v] :=
  metricNabla0S_exteriorDerivative_two g α x X u v w
end General

/-- Private test construction of an actual original section. The coefficient-to-section
proof follows the fixed original ModelForms.ofContDiff construction. -/
private def modelForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (A : E → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) : DifferentialForm 𝓘(ℝ, E) E k :=
  ⟨fun x => A x, by
    intro x
    apply (contMDiffAt_section (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E))
        ℝ (Bundle.Trivial E ℝ)) x).mpr
    convert hA.contMDiff x using 1
    funext y
    have h := continuousAlternatingMap_trivializationAt_apply
      (IM := 𝓘(ℝ, E)) (M := E) k x y
      (A y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℝ)
    exact h.trans (by
      rw [TangentBundle.symmL_model_space]
      ext v
      rfl)⟩

private local instance (x : Fin 2 → ℝ) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → ℝ))
private local instance (x : Fin 2 → ℝ) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → ℝ))

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)) :
    let b := Pi.basisFun ℝ (Fin 2)
    let area := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0, 1]
    let α := modelForm (fun x => area.curryLeft x) area.curryLeft.contDiff
    metricNabla0S g (AlternatingSection.toMultilinearSection α) 0 ![b 0, b 1] -
      metricNabla0S g (AlternatingSection.toMultilinearSection α) 0 ![b 1, b 0] = 2 := by
  let b := Pi.basisFun ℝ (Fin 2)
  let area := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0, 1]
  let α := modelForm (fun x => area.curryLeft x) area.curryLeft.contDiff
  change metricNabla0S g (AlternatingSection.toMultilinearSection α) 0 ![b 0, b 1] -
    metricNabla0S g (AlternatingSection.toMultilinearSection α) 0 ![b 1, b 0] = 2
  trans exteriorDerivative α 0 ![b 0, b 1]
  · exact (exteriorDerivative_one_eq_metricNabla g α 0 (b 0) (b 1)).symm
  rw [exteriorDerivative_eq_mextDeriv, TauCeti.mextDeriv_eq_extDeriv]
  change extDeriv (fun x => area.curryLeft x) 0 ![b 0, b 1] = 2
  rw [extDeriv, area.curryLeft.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
  have ha : area ![b 0, b 1] = 1 := by
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_two]
    simp
  simp [ContinuousAlternatingMap.smul_apply, ha]
