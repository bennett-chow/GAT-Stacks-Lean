import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentCodifferentialH1
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentImaginaryH4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SmoothRealCovectorPoisson4
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Lean
-- Exact inherited dictionaries from the immutable FULL imaginary-H4 donor.
-- These private names must be retargeted if that donor is promoted under a new module name.
macro "coulombImaginaryDict%" n:ident : term => do
  let base := Lean.Name.num `_private.SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentImaginaryH4 0
  return Lean.mkIdent (base ++ `IndexTheory.Index.MetricCotangentImaginaryH4 ++ n.getId)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.ProCoulomb4
open MeasureTheory Filter
variable {A : Type*} [MeasurableSpace A] (μ : Measure A)

/-- Genuine imaginary scalar L2, by the pointwise bounded real-linear map r ↦ i*r. -/
def scalarImaginary : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (Complex.I • Complex.ofRealCLM).compLpL 2 μ

theorem scalarImaginary_ae (f : Lp ℝ 2 μ) :
    scalarImaginary μ f =ᵐ[μ] fun x => Complex.I * (f x : ℂ) :=
  (Complex.I • Complex.ofRealCLM).coeFn_compLpL f

/-- Taking imaginary parts recovers the SAME real L2 input. -/
theorem imaginaryPart_scalarImaginary (f : Lp ℝ 2 μ) :
    Complex.imCLM.compLpL 2 μ (scalarImaginary μ f) = f := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (scalarImaginary μ f), scalarImaginary_ae μ f] with x hx hy
  rw [hx,Complex.imCLM_apply,hy]
  simp

theorem scalarImaginary_injective : Function.Injective (scalarImaginary μ) := by
  intro f g h
  have he := congrArg (Complex.imCLM.compLpL 2 μ) h
  exact (imaginaryPart_scalarImaginary μ f).symm.trans (he.trans (imaginaryPart_scalarImaginary μ g))

theorem scalarImaginary_eq_zero (f : Lp ℝ 2 μ) : scalarImaginary μ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact scalarImaginary_injective μ (h.trans (map_zero (scalarImaginary μ)).symm)
  · intro h
    exact (congrArg (scalarImaginary μ) h).trans (map_zero (scalarImaginary μ))

theorem scalarImaginary_anti_real (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, star (scalarImaginary μ f x) = -scalarImaginary μ f x := by
  filter_upwards [scalarImaginary_ae μ f] with x hx
  rw [hx]
  simp
end IndexTheory.Index.ProCoulomb4

namespace IndexTheory.Index.ProCoulomb4
private def compose_inverse {X Y Z : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] Z) : Y →L[ℝ] Z :=
  T.comp e.symm.toLinearIsometry.toContinuousLinearMap

open MeasureTheory Filter in
private theorem scalarImaginary_transport_ae {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {f : Lp ℂ 2 μ} {r : Lp ℝ 2 μ} {h : A → ℝ}
    (he : f = scalarImaginary μ r) (hr : r =ᵐ[μ] h) :
    f =ᵐ[μ] fun x => Complex.I * (h x : ℂ) := by
  filter_upwards [scalarImaginary_ae μ r, hr] with x hx hy
  exact (congrArg (fun z : Lp ℂ 2 μ => z x) he).trans
    (hx.trans (congrArg (fun t : ℝ => Complex.I * (t : ℂ)) hy))

private theorem lift_poisson {A : Type*} {P Q R : A → Prop}
    (h : ∃! a, P a ∧ Q a) (t : ∀ a, Q a → R a) : ∃ a, P a ∧ R a := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨a,ha.1,t a ha.2⟩

private theorem inner_zero_of_isometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {a b : E} {z : F}
    (h : e a = z) (hz : inner ℝ a b = 0) : inner ℝ z (e b) = 0 :=
  (congrArg (fun w => inner ℝ w (e b)) h).symm.trans
    ((e.inner_map_map a b).trans hz)

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4
open MetricCotangentCodifferentialH1 SmoothRealCodifferential4 CodifferentialPairing
open MetricCotangentL2Real MetricCotangentImaginaryLow
open Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
variable    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance complexH4NG : NormedAddCommGroup (ComplexH4 Q ρ a b ha hb) :=
  (coulombImaginaryDict% complexH4NormedAddCommGroup) Q ρ a b ha hb
private local instance complexH4Module : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  (coulombImaginaryDict% complexH4RealModule) Q ρ a b ha hb
private local instance complexH4NS : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  (coulombImaginaryDict% complexH4RealNormedSpace) Q ρ a b ha hb
private local instance imaginaryH4NG : NormedAddCommGroup (imaginaryH4Subspace Q ρ a b ha hb) :=
  @Submodule.normedAddCommGroup ℝ (ComplexH4 Q ρ a b ha hb) _
    ((coulombImaginaryDict% complexH4NormedAddCommGroup) Q ρ a b ha hb)
    ((coulombImaginaryDict% complexH4RealModule) Q ρ a b ha hb)
    (imaginaryH4Subspace Q ρ a b ha hb)
private local instance imaginaryH4Module : Module ℝ (imaginaryH4Subspace Q ρ a b ha hb) :=
  Submodule.module' (imaginaryH4Subspace Q ρ a b ha hb)
private local instance imaginaryH4NS : NormedSpace ℝ (imaginaryH4Subspace Q ρ a b ha hb) :=
  (imaginaryH4InnerProductSpace Q ρ a b ha hb).toNormedSpace

/-- The exact original real H1 coordinate of an imaginary H4 covector. -/
def realCoordinateH1 :=
  @compose_inverse _ _ _ _ _ _ _ _ _ (realToImaginaryH4 Q ρ a b ha hb)
    (MetricCotangentH4Real.realToH1 Q ρ a b ha hb)

/-- Real-coordinate codifferential; its real target is deliberately explicit. -/
def realCoordinateDelta4 :=
  (delta1 Q ρ a b ha hb).comp (realCoordinateH1 Q ρ a b ha hb)

/-- Genuine imaginary-valued codifferential into ordinary complex scalar L2. -/
def imaginaryDelta4 :=
  (scalarImaginary (riemannianVolumeMeasure I M g)).comp (realCoordinateDelta4 Q ρ a b ha hb)

/-- The actual closed Coulomb kernel on the existing imaginary H4 carrier. -/
def K4 := (imaginaryDelta4 Q ρ a b ha hb).ker


/-- Exact original smooth real H1 coordinate; no density or map is assumed. -/
abbrev realCoordinateH1_smooth (γ : SmoothRealOneForm (I := I) (M := M)) :
    realCoordinateH1 Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb γ) =
      MetricCotangentH1Real.realSmoothH1 Q ρ a b ha hb γ :=
  (congrArg (MetricCotangentH4Real.realToH1 Q ρ a b ha hb)
    ((realToImaginaryH4 Q ρ a b ha hb).symm_apply_apply
      (realSmoothH4 Q ρ a b ha hb γ))).trans
    (MetricCotangentH4Real.realToH1_smooth Q ρ a b ha hb γ)

abbrev realCoordinateDelta4_smooth (γ : SmoothRealOneForm (I := I) (M := M)) :
    realCoordinateDelta4 Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb γ) =
      smoothDeltaL2 Q γ :=
  (congrArg (delta1 Q ρ a b ha hb) (realCoordinateH1_smooth Q ρ a b ha hb γ)).trans
    (delta1_smooth Q ρ a b ha hb γ)

/-- The genuine imaginary output is i times the real codifferential. -/
abbrev imaginaryDelta4_smooth (γ : SmoothRealOneForm (I := I) (M := M)) :
    imaginaryDelta4 Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb γ) =
      scalarImaginary (riemannianVolumeMeasure I M g) (smoothDeltaL2 Q γ) :=
  congrArg (scalarImaginary (riemannianVolumeMeasure I M g))
    (realCoordinateDelta4_smooth Q ρ a b ha hb γ)

abbrev imaginaryDelta4_smooth_ae (γ : SmoothRealOneForm (I := I) (M := M)) :
    imaginaryDelta4 Q ρ a b ha hb (imaginarySmoothH4 Q ρ a b ha hb γ) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => Complex.I * (delta0 Q γ x : ℂ) :=
  scalarImaginary_transport_ae (riemannianVolumeMeasure I M g)
    (imaginaryDelta4_smooth Q ρ a b ha hb γ) (smoothDeltaL2_ae Q γ)

/-- Every output has genuinely imaginary ordinary scalar L2 representatives. -/
abbrev imaginaryDelta4_anti_real (u : imaginaryH4Subspace Q ρ a b ha hb) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      star (imaginaryDelta4 Q ρ a b ha hb u x) = -imaginaryDelta4 Q ρ a b ha hb u x :=
  scalarImaginary_anti_real _ (realCoordinateDelta4 Q ρ a b ha hb u)

abbrev mem_K4_iff_real (u : imaginaryH4Subspace Q ρ a b ha hb) :
    u ∈ K4 Q ρ a b ha hb ↔ realCoordinateDelta4 Q ρ a b ha hb u = 0 :=
  scalarImaginary_eq_zero _ (realCoordinateDelta4 Q ρ a b ha hb u)

abbrev isClosed_K4 := (imaginaryDelta4 Q ρ a b ha hb).isClosed_ker

/-- Faithful inherited inclusion, not a replacement carrier or norm. -/
def K4Inclusion := (K4 Q ρ a b ha hb).subtypeL

abbrev K4Inclusion_injective : Function.Injective (K4Inclusion Q ρ a b ha hb) :=
  Subtype.val_injective

abbrev K4Inclusion_norm (u : K4 Q ρ a b ha hb) : ‖K4Inclusion Q ρ a b ha hb u‖ = ‖u‖ := rfl

/-- Compatibility with the SAME original imaginary cotangent L2 inclusion. -/
abbrev realCoordinateH1_lower (u : imaginaryH4Subspace Q ρ a b ha hb) :
    realToImaginaryL2 Q (MetricCotangentH1Real.realInclusion Q ρ a b ha hb
      (realCoordinateH1 Q ρ a b ha hb u)) = MetricCotangentImaginaryH4.imaginaryInclusion Q ρ a b ha hb u := by
  have hbase := MetricCotangentImaginaryH4.imaginaryInclusion_mulI Q ρ a b ha hb
    ((realToImaginaryH4 Q ρ a b ha hb).symm u)
  have hforward := congrArg (MetricCotangentImaginaryH4.imaginaryInclusion Q ρ a b ha hb)
    ((realToImaginaryH4 Q ρ a b ha hb).apply_symm_apply u)
  exact (congrArg (realToImaginaryL2 Q)
    (MetricCotangentH4Real.realInclusion_eq_realH1 Q ρ a b ha hb
      ((realToImaginaryH4 Q ρ a b ha hb).symm u)).symm).trans (hbase.symm.trans hforward)

private theorem smooth_delta_zero (γ : SmoothRealOneForm (I := I) (M := M))
    (hγ : ∀ x, DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g
      (SmoothRealCovectorSharp4.sharpSection Q γ) x = 0) : smoothDeltaL2 Q γ = 0 := by
  apply Lp.ext
  filter_upwards [smoothDeltaL2_ae Q γ, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  rw [hx,hz,delta0_eq_neg_divergence,hγ x]
  exact neg_zero

/-- Actual smooth div-free membership, with no membership premise. -/
abbrev divergence_free_mem_K4 (γ : SmoothRealOneForm (I := I) (M := M))
    (hγ : ∀ x, DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g
      (SmoothRealCovectorSharp4.sharpSection Q γ) x = 0) :
    imaginarySmoothH4 Q ρ a b ha hb γ ∈ K4 Q ρ a b ha hb :=
  (mem_K4_iff_real Q ρ a b ha hb _).mpr
    ((realCoordinateDelta4_smooth Q ρ a b ha hb γ).trans (smooth_delta_zero Q γ hγ))

/-- The genuine Poisson correction belongs to the actual original imaginary H4 kernel. -/
abbrev exists_smooth_poisson_K4 [ConnectedSpace M]
    (γ : SmoothRealOneForm (I := I) (M := M)) :=
  lift_poisson (SmoothRealCovectorPoisson4.exists_unique_meanZero_divergence_correction Q γ)
    (fun f : C^∞⟮I, M; ℝ⟯ => divergence_free_mem_K4 Q ρ a b ha hb
      (γ-cutoffDifferential f.contMDiff))

/-- Original real-coordinate weak-gradient orthogonality for every actual kernel element. -/
abbrev K4_weak_gradient (u : K4 Q ρ a b ha hb) (f : C^∞⟮I, M; ℝ⟯) :
    inner ℝ (MetricCotangentH1Real.realInclusion Q ρ a b ha hb
      (realCoordinateH1 Q ρ a b ha hb u.1))
      (realSmoothEmbedding Q (cutoffDifferential f.contMDiff)) = 0 := by
  have h := delta1_weak_adjoint Q ρ a b ha hb (realCoordinateH1 Q ρ a b ha hb u.1) f
  have hz := (mem_K4_iff_real Q ρ a b ha hb u.1).mp u.property
  exact h.symm.trans ((congrArg (fun z : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
    inner ℝ z (scalarTestL2 (g := g) f)) hz).trans (inner_zero_left _))

/-- The same orthogonality expressed in the genuine original imaginary L2 carrier. -/
abbrev K4_imaginary_weak_gradient (u : K4 Q ρ a b ha hb) (f : C^∞⟮I, M; ℝ⟯) :=
  inner_zero_of_isometry (realToImaginaryL2 Q)
    (realCoordinateH1_lower Q ρ a b ha hb u.1)
    (K4_weak_gradient Q ρ a b ha hb u f)

end IndexTheory.Index.ProCoulomb4

