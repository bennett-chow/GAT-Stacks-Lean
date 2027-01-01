/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcentereddensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The physical affine flow in a common complex frame -/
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

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open Classical in
/-- The scalar equation in the affine gauge, evaluated on the paired real
basis of the same complex frame as the adapted measure. The constant is
one fixed normalization of the adapted volume. -/
def nativeDiscPointAdaptedFlow {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (N : X → ℕ) (b : ∀ j, Fin (N j) → Γ(X, U j))
      (h : ∀ j, (Fin (N j) → ℂ) → ℝ),
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun j g (hg : x g ∈ U j) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
    let S := fun j g => if hg : x g ∈ U j then h j (q j g hg) else 1
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U j,
      ContDiffAt ℝ ∞ (h j) (q j g hg) ∧ 0 < h j (q j g hg)) ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
      ∃ a : X.presheaf.stalk (zV v), IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk (zV v)) X.functionField a * d (zV v) ∧
        S (zV v) (rV v) = ‖nativeDiscPointEvaluation (rV v) a‖ ^ 2 * S j (rV v)) ∧
    (∀ v, ∃ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
      let g := fun i => X.presheaf.germ W (zV v) hW (s i)
      IsLocalRing.maximalIdeal (X.presheaf.stalk (zV v)) = Ideal.span (Set.range g) ∧
      (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
        nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) ∧
      let A := (Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
      let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField (g i)
      ∃ u : X.presheaf.stalk (zV v), IsUnit u ∧
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d (zV v) ∧
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S (zV v) (rV v)) ^ (1 / (ℓ : ℝ))
        let eR := complexRealBasis E
        ∀ r ∈ Ioo 0 T,
          let f := fun y => (1 - r / T) * H v y + r / T * K v y + Φ r y
          let G := Matrix.of fun i j => localDdc f v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => Φ t v) w r ∧
            μ * Real.exp (w / 2) = ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
  ∀ p : Y, ∃ b : I → M.presheaf.stalk (m p),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (b i))
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range b) ∧
    R t ≠ 0 ∧ ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (Scheme.ord (X := M) (e (R t ^ ℓ / d (p₀ (m p)))) x : ℝ) =
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x

/-- Change from the physical complex frame to the chart normalization with a
single constant for all proper clocks and regular points. -/
def nativeDiscMarkingPointadaptedflowContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    ∀ A B : Form F V 2, nativeDiscPointModel H A → nativeDiscPointModel K B →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, F) x, u ≠ 0 →
      0 < localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x u)) →
    nativeDiscPointAdaptedFlow p₀ e F P z α sX rV χ T H K Φ →
    nativeDiscPointCenteredDensity p₀ e F P z α sX rV χ T
      (nativeDiscPointObservedDensity (F := F) T H K Φ)

open DifferentialGeometry.Tensor.Coordinates
open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
open private scalar_slices from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointscalar
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)

private lemma paired_frame (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ,
      Real.sqrt (Matrix.of fun i j => B (complexRealBasis E i) (complexRealBasis E j)).det =
        κ * Real.sqrt (Matrix.of fun i j => B (chartModelBasis F i) (chartModelBasis F j)).det := by
  let e := complexRealBasis E
  let b := chartModelBasis F
  let τ := finCongr ((Nat.mul_comm (Module.finrank ℂ F) 2).trans (finrank_real_of_complex F).symm)
  let c := e.reindex τ
  refine ⟨|b.det c|, abs_pos.mpr (b.isUnit_det c).ne_zero, ?_⟩
  intro B
  have hd : (Matrix.of fun i j => B (e i) (e j)).det =
      (Matrix.of fun i j => B (c i) (c j)).det := by
    rw [← Matrix.det_reindex_self τ]
    congr 1
    ext i j
    simp [c]
  rw [hd, det_gram_change b B c, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma point_bilin (T r : ℝ) (H K : V → V → ℝ) (A B : Form F V 2)
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    (f : C^∞⟮II, V; ℝ⟯)
    (hp : ∀ x : V, ∀ u : TangentSpace II x, u ≠ 0 →
      0 < localDdc (fun y => (1 - r / T) * H x y + r / T * K x y + f y) x u (J x u)) (x : V) :
    ∃ G : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, ∀ u w : F, G u w =
      localDdc (fun y => (1 - r / T) * H x y + r / T * K x y + f y) x u (J x w) := by
  let χ := T⁻¹ • (B - A)
  have hχ : IsClosedReal11 χ := by
    apply closed_smul
    rw [sub_eq_add_neg, ← neg_one_smul ℝ A]
    exact closed_add _ _ hb.1 (closed_smul _ _ ha.1)
  let L := A + r • χ + manifoldDdc J f f.contMDiff
  have hl : IsClosedReal11 L := closed_add _ _ (closed_add _ _ ha.1 (closed_smul r χ hχ))
    ⟨by rw [exteriorDerivative_manifoldDdc], isReal11_manifoldDdc f.contMDiff⟩
  have he (v) (u w : TangentSpace II v) : L v ![u, J v w] =
      localDdc (fun y => (1 - r / T) * H v y + r / T * K v y + f y) v u (J v w) := by
    change A v ![u, J v w] + r * χ v ![u, J v w] +
      manifoldDdc J f f.contMDiff v ![u, J v w] = _
    rw [manifoldDdc_eq_localDdc]
    exact (levi_pair T r H K A B ha hb f f.contMDiff v u (J v w)).symm
  have hpos : ∀ y, FCapacityCanonicalApproximation.PosAt L y := by
    intro y u hu
    rw [he]
    exact hp y u hu
  let G : F →L[ℝ] F →L[ℝ] ℝ := (formMetric L hl.2 hpos).inner x
  exact ⟨G.toBilinForm, fun u w => (formMetric_inner L hl.2 hpos x u w).trans (he x u w)⟩

private lemma real_density {κ v C t q b : ℝ} (hκ : 0 < κ)
    (h : C * t * Real.exp (v / 2) = q * (κ * b)) :
    q * b / Real.exp (v / 2) = C / κ * t := by
  apply (div_eq_iff (Real.exp_pos _).ne').mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hκ.ne', h]
  ring

/-- A single positive frame factor converts the scalar equation on the real
basis induced by E to the canonical density in each centered chart. -/
theorem native_disc_marking_pointadaptedflow :
    nativeDiscMarkingPointadaptedflowContract := by
  classical
  intro M _ _ X _ p₀ e F _ _ _ Y P δ _ z α sX V _ _ _ rV χ T H K Φ A B ha hb hΦ hp h
  obtain ⟨Q, E, ℓ, U, d, C, N, b, B', hc, hB, hℓ, hd, ht, hreg, hcenter, hloc⟩ := h
  obtain ⟨κ, hκ, hframe⟩ := paired_frame E
  refine ⟨Q, E, ℓ, U, d, C / κ, N, b, B', div_pos hc hκ, hB, hℓ, hd, ht, hreg, ?_, hloc⟩
  intro v
  obtain ⟨W, hW, s, ψ, hg, hψ, u, hu, he, hs⟩ := hcenter v
  refine ⟨W, hW, s, ψ, hg, hψ, u, hu, he, ?_⟩
  intro σ r hr
  obtain ⟨w, hw, hm⟩ := hs r hr
  obtain ⟨f, hf⟩ := scalar_slices Φ hΦ
  have hv := hp r hr
  rw [← hf r hr] at hv
  obtain ⟨G, hG⟩ := point_bilin T r H K A B ha hb (f r) hv v
  have hex := hframe G
  rw [hf r hr] at hG
  simp_rw [hG] at hex
  unfold nativeDiscPointObservedDensity
  dsimp only
  rw [hw.deriv]
  simp_rw [chartBasisVecFiber_self, centeredChartTangentBasis_apply,
    centeredChartTangentEquiv_symm_apply]
  apply real_density hκ
  rw [← hex]
  exact hm

end DifferentialGeometry.PDE.RicciFlow
end
