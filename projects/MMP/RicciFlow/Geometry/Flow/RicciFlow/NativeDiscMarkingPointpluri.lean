/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjacobian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Complex pluricanonical transport and fixed physical density -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- The local log weight on the regular carrier has smooth pullback on the
resolution. The canonical generator has coefficient σ in each preferred chart.
The last identity concerns complex top coefficients before taking norms. -/
def nativeDiscPointPluri {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (L : M.Opens) (f : M.functionField) (j : X)
      (G : Y → ℝ) (H : V → ℝ) (σ : V → ℂ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ hp : p ∈ Ω, let v := iV ⟨p, hp⟩
        (∀ᶠ y in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y) ∧
        ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] = 2 * localDdc H v u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ G y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, let x : Ω := ⟨y, hy'⟩
          H (iV x) = G y ∧
          D (iV x) = Real.exp (H (iV x)) * (‖σ (iV x)‖ ^ 2) ^ (1 / (ℓ : ℝ)) ∧
          ∀ a : M.presheaf.stalk (m y),
            algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
            let R := transitionJacobian (E := F) p y (chartAt F p y)
            let J₀ := (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x : F →L[ℂ] F).det
            σ (iV x) * (J₀ * R) ^ ℓ = ε y a * b y ^ ℓ

/-- The curvature is pulled back on the isomorphism locus. The coefficient
identity in the larger charts also holds for centers on exceptional primes. -/
def nativeDiscMarkingPointpluriContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (iV : Ω → V) (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ iV) (χ : Form F V 2) (D : V → ℝ),
    nativeDiscPointPluri p₀ F m ε z α Ω iV χ D →
    let L := fun x => |(mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) iV x : F →L[ℝ] F).det|
    (∀ x, L x = ‖(mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x : F →L[ℂ] F).det‖ ^ 2) ∧
    nativeDiscPointStatic p₀ F m ε z α Ω
      (DifferentialForm.pullback iV (SchwarzPotential.contMDiff_real_of_complex hi) χ)
      (fun x => L x * D (iV x))

open private root_split from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointvolume
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace F U]
  [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

omit [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V] in
private lemma pluri_det (j : U → V) (hj : ContMDiff IC IC ∞ j) (x : U) :
    |(mfderiv II II j x : F →L[ℝ] F).det| = ‖(mfderiv IC IC j x : F →L[ℂ] F).det‖ ^ 2 := by
  let K : F →L[ℂ] F := mfderiv IC IC j x
  have he : (mfderiv II II j x : F →L[ℝ] F) = K.restrictScalars ℝ := by
    ext v
    exact HolomorphicPullbackHarmonic.mfderiv_real_complex_apply j hj x v
  rw [he]
  exact (abs_det_restrictScalars K).trans (Complex.normSq_eq_norm_sq _)

private lemma pluri_norm (ℓ : ℕ) (hℓ : 0 < ℓ) (σ J₀ R v : ℂ) (a : ℝ)
    (h : σ * (J₀ * R) ^ ℓ = v) :
    ‖R‖ ^ 2 * (‖J₀‖ ^ 2 * (a * (‖σ‖ ^ 2) ^ (1 / (ℓ : ℝ)))) =
      a * (‖v‖ ^ 2 / 1) ^ (1 / (ℓ : ℝ)) := by
  rw [← h, root_split ℓ hℓ σ (J₀ * R) 1 one_pos, div_one, norm_mul]
  ring

omit [FiniteDimensional ℂ F] in
private lemma pluri_pair (j : U → V) (hj : ContMDiff II II ∞ j)
    (A : Form F V 2) (x : U) (u w : TangentSpace II x) :
    DifferentialForm.pullback j hj A x ![u, w] =
      A (j x) ![mfderiv II II j x u, mfderiv II II j x w] := by
  rw [DifferentialForm.pullback_apply, compContinuousLinearMap_apply]
  congr 1
  funext d
  fin_cases d <;> rfl

private lemma pluri_curvature [T2Space V] (j : U → V) (hj : ContMDiff IC IC ∞ j)
    (χ : Form F V 2) (x : U) (G : U → ℝ) (H : V → ℝ)
    (hH : ∀ᶠ y in 𝓝 (j x), ContMDiffAt II 𝓘(ℝ) ∞ H y)
    (hc : ∀ u w : TangentSpace II (j x), χ (j x) ![u, w] = 2 * localDdc H (j x) u w)
    (he : H ∘ j =ᶠ[𝓝 x] G) (u w : TangentSpace II x) :
    DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) χ x ![u, w] =
      2 * localDdc G x u w := by
  obtain ⟨O, hs, ho, hx⟩ := _root_.mem_nhds_iff.mp hH
  obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := j x)) ho
    (singleton_subset_iff.mpr hx) H (fun y hy => hs hy)
  have hl := hL (j x) rfl
  have hr := SchwarzPotential.contMDiff_real_of_complex hj
  have hd := pullback_manifoldDdc J J hr
    (fun y v => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) y) v) L.contMDiff
  rw [pluri_pair, hc, ← localDdc_congr hl, ← manifoldDdc_eq_localDdc L L.contMDiff,
    ← pluri_pair j hr, hd, manifoldDdc_eq_localDdc,
    localDdc_congr ((hl.comp_tendsto (hj.continuous.continuousAt)).trans he)]

/-- Take norms only after the top coefficient identity. At exceptional
centers the frame calculation applies on the nearby open, without evaluating
the regular-locus curvature at the center. -/
theorem native_disc_marking_pointpluri : nativeDiscMarkingPointpluriContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ m ε δ _ z α Ω V _ _ _ _ iV hi χ D hp L
  refine ⟨pluri_det iV hi, ?_⟩
  obtain ⟨ℓ, K, U, d, hℓ, hu, ht, h⟩ := hp
  refine ⟨ℓ, K, U, d, hℓ, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hframes⟩ := h e he
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨O, f, j, G, H, σ, b, ho, hj, hf, hk, hc, hw⟩ := hframes p
  refine ⟨O, f, j, Real.exp ∘ G, fun _ => 1, b, ho, hj, hf, hk, ?_, ?_⟩
  · intro hΩ x R P u w
    obtain ⟨hH, hχ⟩ := hc hΩ
    have hval : H ∘ iV =ᶠ[𝓝 x] G ∘ Subtype.val := by
      filter_upwards [(continuous_subtype_val.continuousAt (x := x)).eventually hw]
        with y hy
      exact (hy.2.2.2 y.property).1
    have eq : P = fun a => G (R a) := by
      funext a
      simp only [P, Function.comp_apply, Real.log_exp, Real.log_one, mul_zero, sub_zero]
    rw [eq]
    exact (pluri_curvature iV hi χ x _ H hH hχ hval u w).trans
      (congrArg (fun r => 2 * r) (localDdc_eq_modelDdc _ x u w))
  · filter_upwards [hw, (chartAt F p).open_source.mem_nhds (mem_chart_source F p)]
      with y h' hchart
    obtain ⟨hg, hb, hb', hv⟩ := h'
    refine ⟨Real.contDiff_exp.contDiffAt.contMDiffAt.comp y hg, Real.exp_pos _,
      contMDiffAt_const, one_pos, hb, hb', ?_⟩
    intro hy' a ha x
    obtain ⟨heq, hD, hcoef⟩ := hv hy'
    have hl : L x = ‖(mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x : F →L[ℂ] F).det‖ ^ 2 :=
      pluri_det iV hi x
    rw [abs_det_tangentCoordChange p y hchart (mem_chart_source F y),
      Complex.normSq_eq_norm_sq, hl, hD, heq]
    exact pluri_norm ℓ hℓ _ _ _ _ _ (hcoef a ha)

end DifferentialGeometry.PDE.RicciFlow
end
