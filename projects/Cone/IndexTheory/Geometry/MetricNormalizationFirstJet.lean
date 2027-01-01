import IndexTheory.Geometry.AngularBoundaryExpression4
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # First-jet dependence of metric normalization

The normalization and its first derivative are constructed directly from a
metric's bilinear coefficients and first derivative. This is the first-order
input needed by the finite angular expression; it does not postulate smooth
dependence of the normalized section.
-/

noncomputable section
open scoped Topology

namespace IndexTheory.AngularForm

open Bundle Manifold Module
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

local instance : NormedAddCommGroup (D →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := ℝ)

local instance : NormedSpace ℝ (D →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := ℝ)

local instance : NormedAddCommGroup (D →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E)

local instance : NormedSpace ℝ (D →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E)

local instance : NormedAddCommGroup (D →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E →L[ℝ] ℝ)

local instance : NormedSpace ℝ (D →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E →L[ℝ] ℝ)

local instance : NormedAddCommGroup (D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E →L[ℝ] E →L[ℝ] ℝ)

local instance : NormedSpace ℝ (D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := D) (F := E →L[ℝ] E →L[ℝ] ℝ)

/-- Derivative of `B(v,v)` from the actual first jets of `B` and `v`. -/
def metricNormSqFirstDerivative
    (B : E →L[ℝ] E →L[ℝ] ℝ) (dB : D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v : E) (dv : D →L[ℝ] E) : D →L[ℝ] ℝ :=
  (B v).comp dv + ((B.comp dv + dB.flip v).flip v)

/-- The normalization derivative, expressed entirely in finite first-jet data. -/
def metricNormalizeFirstDerivative
    (B : E →L[ℝ] E →L[ℝ] ℝ) (dB : D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v : E) (dv : D →L[ℝ] E) : D →L[ℝ] E :=
  (Real.sqrt (B v v))⁻¹ • dv +
    ((-((Real.sqrt (B v v)) ^ 2)⁻¹) •
      ((1 / (2 * Real.sqrt (B v v))) • metricNormSqFirstDerivative B dB v dv)).smulRight v

/-- The genuine normalization has the explicit first derivative above whenever
the metric norm of the supplied nonzero vector is positive. -/
theorem hasFDerivAt_metricNormalize
    {B : D → E →L[ℝ] E →L[ℝ] ℝ} {V : D → E} {x : D}
    {dB : D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {dV : D →L[ℝ] E}
    (hB : HasFDerivAt B dB x) (hV : HasFDerivAt V dV x)
    (hpos : 0 < B x (V x) (V x)) :
    HasFDerivAt (fun y => (Real.sqrt (B y (V y) (V y)))⁻¹ • V y)
      (metricNormalizeFirstDerivative (B x) dB (V x) dV) x := by
  have hnorm : HasFDerivAt (fun y => B y (V y) (V y))
      (metricNormSqFirstDerivative (B x) dB (V x) dV) x :=
    (hB.clm_apply hV).clm_apply hV
  have hroot := hnorm.sqrt (ne_of_gt hpos)
  have hinv := (hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.mpr hpos))).comp_hasFDerivAt x hroot
  exact hinv.smul hV

/-- The metric normalization itself depends continuously on its zero-jet. -/
theorem continuous_metricNormalize {T : Type*} [TopologicalSpace T]
    (B : T → E →L[ℝ] E →L[ℝ] ℝ) (V : T → E)
    (hB : Continuous B) (hV : Continuous V) (hpos : ∀ t, 0 < B t (V t) (V t)) :
    Continuous (fun t => (Real.sqrt (B t (V t) (V t)))⁻¹ • V t) := by
  exact (((hB.clm_apply hV).clm_apply hV).sqrt.inv₀
    (fun t => ne_of_gt (Real.sqrt_pos.mpr (hpos t)))).smul hV

/-- The first derivative of metric normalization varies continuously with the
actual first jets, on the natural positive-norm locus. -/
theorem continuous_metricNormalizeFirstDerivative {T : Type*} [TopologicalSpace T]
    (B : T → E →L[ℝ] E →L[ℝ] ℝ)
    (dB : T → D →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (V : T → E) (dV : T → D →L[ℝ] E)
    (hB : Continuous B) (hdB : Continuous dB) (hV : Continuous V) (hdV : Continuous dV)
    (hpos : ∀ t, 0 < B t (V t) (V t)) :
    Continuous (fun t => metricNormalizeFirstDerivative (B t) (dB t) (V t) (dV t)) := by
  have hroot : Continuous (fun t => Real.sqrt (B t (V t) (V t))) :=
    ((hB.clm_apply hV).clm_apply hV).sqrt
  have hne (t : T) : Real.sqrt (B t (V t) (V t)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hpos t))
  have hi := hroot.inv₀ hne
  have hi2 := (hroot.pow 2).inv₀ (fun t => pow_ne_zero 2 (hne t))
  have hnorm : Continuous (fun t => metricNormSqFirstDerivative (B t) (dB t) (V t) (dV t)) := by
    have hflip : Continuous (fun t => (dB t).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ D E (E →L[ℝ] ℝ)).continuous.comp hdB
    have hsum := (hB.clm_comp hdV).add (hflip.clm_apply hV)
    have hsumflip : Continuous (fun t => ((B t).comp (dV t) + (dB t).flip (V t)).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ D E ℝ).continuous.comp hsum
    exact ((hB.clm_apply hV).clm_comp hdV).add (hsumflip.clm_apply hV)
  have hfactor : Continuous (fun t =>
      (-((Real.sqrt (B t (V t) (V t))) ^ 2)⁻¹) •
        ((1 / (2 * Real.sqrt (B t (V t) (V t)))) •
          metricNormSqFirstDerivative (B t) (dB t) (V t) (dV t))) := by
    have hs : Continuous (fun t : T => (-((Real.sqrt (B t (V t) (V t))) ^ 2)⁻¹ : ℝ)) :=
      hi2.neg
    have ht : Continuous (fun t : T => (1 / (2 * Real.sqrt (B t (V t) (V t))) : ℝ)) := by
      exact continuous_const.div (continuous_const.mul hroot)
        (fun t => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hne t))
    exact Continuous.smul (M := ℝ) (X := D →L[ℝ] ℝ) hs
      (Continuous.smul (M := ℝ) (X := D →L[ℝ] ℝ) ht hnorm)
  exact (hi.smul hdV).add
    ((ContinuousLinearMap.smulRightL ℝ D E).continuous₂.comp (hfactor.prodMk hV))

section ActualSection

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The actual pulled-back tautological covariant derivative is the ordinary
derivative of the normalized coordinate vector plus the actual Levi-Civita
connection term. The metric-dependent sphere-bundle derivative has disappeared. -/
theorem tautologicalCovariantDerivative_normalizeAlong_coord
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮J, P; I, M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (p : P) (hp : q p ∈ e.baseSet) (X : TangentSpace J p) :
    let u := normalizeAlong g q V hV hne
    let Z := fun y => (Real.sqrt (g.inner (q y) (V y) (V y)))⁻¹ • V y
    tautologicalCovariantDerivative g (u p) (mfderiv J SModel u p X) =
      e.symmL ℝ (q p)
        (mvfderiv J (fun y => e.continuousLinearMapAt ℝ (q y) (Z y)) p X +
          (leviCivitaConnectionOfMetric g).connectionForm e (q p) (mfderiv J I q p X)
            (e.continuousLinearMapAt ℝ (q p) (Z p))) := by
  let u := normalizeAlong g q V hV hne
  dsimp only
  have hchain := mfderiv_comp_apply p
    ((inclusion g).contMDiff.mdifferentiable (by simp) (u p))
    (u.contMDiff.mdifferentiable (by simp) p) X
  change (leviCivitaConnectionOfMetric g).connector (inclusion g (u p))
    (mfderiv SModel I.tangent (inclusion g) (u p) (mfderiv J SModel u p X)) = _
  rw [← hchain]
  exact (leviCivitaConnectionOfMetric g).connector_mfderiv_eq e hp
    (((inclusion g).contMDiff.comp u.contMDiff).mdifferentiable (by simp) p) X

end ActualSection

end IndexTheory.AngularForm
