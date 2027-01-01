import IndexTheory.Geometry.PontryaginForm4
import IndexTheory.Analysis.DeRhamSignatureFormula
import IndexTheory.Integration.TopFormIntegral

/-! # The first Pontryagin form and the de Rham signature formula in dimension four

* `formOfEqSmulVolume`: a pointwise family of top covectors equal to a smooth function `f`
  times the oriented metric volume form is a smooth top form; its oriented integral is the
  Riemannian integral of `f` (`integralTopForm_formOfEqSmulVolume`).
* `pontryaginForm g o`: the Chern–Weil first Pontryagin form `-(1/8π²) tr(Ω ∧ Ω)` of the
  Levi-Civita connection as a smooth top form; its values do not depend on `o`.
* `deRham_signature_eq_third_integral_pontryaginForm`: on a closed oriented Riemannian
  four-manifold the signature of the de Rham wedge pairing is `(1/3) ∫ p₁`.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Integral.Measure
open MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.Analysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]

/-- A pointwise family of top covectors equal to a smooth function times the oriented metric
volume form, bundled as a smooth top form. -/
def formOfEqSmulVolume (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) :
    DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  ⟨P, by
    have h : P = fun x => f x • metricVolumeForm g o x := by
      funext x
      rw [hP x, metricVolumeForm_apply]
    rw [h]
    exact hf.smul_section (metricVolumeForm g o).contMDiff_toFun⟩

@[simp]
theorem formOfEqSmulVolume_apply (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) (x : M) :
    formOfEqSmulVolume g o P f hf hP x = P x :=
  rfl

/-- Such a family is a smooth top form. -/
theorem exists_differentialForm_eq_of_eq_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) :
    ∃ α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4, ∀ x, α x = P x :=
  ⟨formOfEqSmulVolume g o P f hf hP, fun _ => rfl⟩

/-- The scalar density of the bundled form is the given function. -/
theorem topFormDensity_formOfEqSmulVolume (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) :
    (topFormDensity g o (formOfEqSmulVolume g o P f hf hP) : M → ℝ) = f :=
  topFormDensity_unique g o _ f hP

section Pontryagin
variable [T2Space M]

/-- The first Pontryagin form `p₁(g) = −(1/8π²) tr(Ω ∧ Ω)` of the Levi–Civita connection, as a
smooth top form. Its values `pontryaginFormAt g x` do not depend on the orientation `o`; the
orientation only enters the proof of smoothness, through the identity
`pontryaginFormAt g x = (3 * metricSignatureDensity4 g o x) • metricVolumeFormAt g o x`. -/
def pontryaginForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  formOfEqSmulVolume g o (pontryaginFormAt g) (fun x => 3 * metricSignatureDensity4 g o x)
    (contMDiff_const.mul (metricSignatureDensity4_contMDiff g o))
    (pontryaginFormAt_eq_smul_metricVolumeFormAt g o)

@[simp]
theorem pontryaginForm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    pontryaginForm g o x = pontryaginFormAt g x :=
  rfl

/-- The Pontryagin form does not depend on the orientation used to prove its smoothness. -/
theorem pontryaginForm_eq_of_orientation (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o o' : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    pontryaginForm g o = pontryaginForm g o' :=
  ContMDiffSection.ext fun _ => rfl

end Pontryagin

section Integral
variable [T2Space M] [SigmaCompactSpace M]

private local instance pogMeasurable : MeasurableSpace M := borel M
private local instance pogBorel : BorelSpace M := ⟨rfl⟩

/-- The oriented integral of `f • dV_g` is the Riemannian integral of `f`. -/
theorem integralTopForm_formOfEqSmulVolume (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) :
    integralTopForm g o (formOfEqSmulVolume g o P f hf hP) =
      ∫ x, f x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  unfold integralTopForm
  rw [topFormDensity_formOfEqSmulVolume]

/-- Existential form of part 1: a smooth top form with the given values and the
corresponding integral. -/
theorem exists_differentialForm_integralTopForm_of_eq_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (hP : ∀ x, P x = f x • metricVolumeFormAt g o x) :
    ∃ α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4, (∀ x, α x = P x) ∧
      integralTopForm g o α =
        ∫ x, f x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
  ⟨formOfEqSmulVolume g o P f hf hP, fun _ => rfl,
    integralTopForm_formOfEqSmulVolume g o P f hf hP⟩

/-- The oriented integral of the Pontryagin form is three times the integral of the
signature curvature density. -/
theorem integralTopForm_pontryaginForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    integralTopForm g o (pontryaginForm g o) =
      3 * ∫ x, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  rw [pontryaginForm, integralTopForm_formOfEqSmulVolume, MeasureTheory.integral_const_mul]

end Integral

section Signature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable [T2Space M] [CompactSpace M]

private local instance pogSigMeasurable : MeasurableSpace M := borel M
private local instance pogSigBorel : BorelSpace M := ⟨rfl⟩

/-- **De Rham signature through any top form with density `c · L`.** If a pointwise family of
top covectors equals `(c * L(x)) • dV_g` with `L = metricSignatureDensity4 g o` and `c ≠ 0`,
then the signature is `c⁻¹` times the oriented integral of the corresponding smooth top
form. -/
theorem deRham_signature_eq_inv_mul_integralTopForm_of_eq_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (c : ℝ) (hc : c ≠ 0)
    (P : ∀ x : M, TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ)
    (hP : ∀ x, P x = (c * metricSignatureDensity4 g o x) • metricVolumeFormAt g o x) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      c⁻¹ * integralTopForm g o (formOfEqSmulVolume g o P
        (fun x => c * metricSignatureDensity4 g o x)
        (contMDiff_const.mul (metricSignatureDensity4_contMDiff g o)) hP) := by
  rw [integralTopForm_formOfEqSmulVolume, MeasureTheory.integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]
  exact deRham_signature_eq_integral_metricSignatureDensity4 g o

/-- **The Hirzebruch signature theorem in dimension four, de Rham form.** On a closed
oriented Riemannian four-manifold, the signature of the wedge pairing on de Rham two-forms
is one third of the integral of the first Pontryagin form `p₁ = -(1/8π²) tr(Ω ∧ Ω)`. -/
theorem deRham_signature_eq_third_integral_pontryaginForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) := by
  rw [integralTopForm_pontryaginForm, deRham_signature_eq_integral_metricSignatureDensity4 g o]
  ring

end Signature

end IndexTheory.Analysis
