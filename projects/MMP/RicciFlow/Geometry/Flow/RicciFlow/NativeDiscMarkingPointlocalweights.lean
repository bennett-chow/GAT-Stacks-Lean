/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointadaptedflow
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Local smooth weights on the original projective charts -/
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

/-- A smooth Hermitian weight is specified only on the actual complex points.
Near each such point it is the restriction of a smooth ambient function in
standard projective coordinates. -/
def nativeDiscPointLocalWeights {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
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
  let zX := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let Y₀ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hY : ∀ k, Y₀ k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun a g l => nativeDiscPatchEval (gradeℂ n) i zX
    (fun g => nativeDiscPointEvaluation g) (Y₀ a)
    (Away.isLocalizationElem (hY a) (hY l)) g
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ),
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j, U j ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (Y₀ (a j)) ∧
      ∀ g, g ≫ sX = 𝟙 _ → zX g ∈ U j → 0 < S j g ∧
        ∃ h : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w → h w = S j g') ∧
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

/-- Glue the local ambient representatives and retain the actual gauge
and scalar equation on the regular locus. -/
def nativeDiscMarkingPointlocalweightsContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    (∀ v, rV v ≫ sX = 𝟙 _) → Continuous (fun v => rV v (IsLocalRing.closedPoint ℂ)) →
    nativeDiscPointLocalWeights n i p₀ e F P z α sX rV χ T H K Φ →
    nativeDiscPointAdaptedFlow p₀ e F P z α sX rV χ T H K Φ

private lemma ambient_extension {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : A → E) (s : A → ℝ)
    (hl : ∀ a, ∃ h : E → ℝ, ∀ᶠ w in 𝓝 (q a),
      ContDiffAt ℝ ∞ h w ∧ ∀ a', q a' = w → h w = s a') :
    ∃ h : E → ℝ, ∀ a, ContDiffAt ℝ ∞ h (q a) ∧ h (q a) = s a := by
  classical
  let t (x : E) : Set ℝ := {y | ∀ a, q a = x → y = s a}
  have ht (x) : Convex ℝ (t x) := by
    intro u hu v hv c d _ _ he a ha
    rw [hu a ha, hv a ha, ← add_smul, he, one_smul]
  let O : Set E := {x | ∃ h : E → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y ∧ h y ∈ t y}
  have ho : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨h, hh⟩
    exact hh.eventually_nhds.mono fun _ hy => ⟨h, hy⟩
  let U : TopologicalSpace.Opens E := ⟨O, ho⟩
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  have hloc (x : U) : ∃ W ∈ 𝓝 x, ∃ g : U → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ g W ∧ ∀ y ∈ W, g y ∈ t y.val := by
    obtain ⟨f, hf⟩ := (show x.val ∈ O from x.property)
    have h : ∀ᶠ y : U in 𝓝 x, ContDiffAt ℝ ∞ f y.val ∧ f y.val ∈ t y.val :=
      continuous_subtype_val.continuousAt.eventually hf
    refine ⟨_, h, fun y => f y.val, ?_, fun _ hy => hy.2⟩
    exact fun y hy => (contMDiffAt_subtype_iff.mpr hy.1.contMDiffAt).contMDiffWithinAt
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (t := fun x : U => t x.val) 𝓘(ℝ, E) (fun x => ht x.val) hloc
  let f := fun x : E => if hx : x ∈ U then g ⟨x, hx⟩ else 0
  have he : (fun x : U => f x.val) = ⇑g := funext fun x => dite_eq_left x.property
  refine ⟨f, fun a => ?_⟩
  have ha : q a ∈ U := hl a
  refine ⟨?_, (dite_eq_left ha).trans (hg ⟨q a, ha⟩ a rfl)⟩
  apply contMDiffAt_iff_contDiffAt.mp
  apply (contMDiffAt_subtype_iff (x := (⟨q a, ha⟩ : U))).mp
  rw [he]
  exact g.contMDiff _

/-- The extensions agree on every complex point of their original patches.
They induce the same germs of weights, without a closed-image assumption. -/
theorem native_disc_marking_pointlocalweights : nativeDiscMarkingPointlocalweightsContract := by
  classical
  intro M _ _ X _ n i p₀ e F _ _ _ Y P δ _ z α sX V _ _ _ rV χ T H K Φ hr hv h
  obtain ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hreg, hcenter, hloc⟩ := h
  let Z := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let L : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hL : ∀ k, L k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let O := fun j => Proj.basicOpen (gradeℂ n) (L (a j))
  let φ := fun j l => Away.isLocalizationElem (hL (a j)) (hL l)
  let b := fun j l => X.presheaf.map (homOfLE (hlocal j).1).op
    (i.app (O j) (Proj.awayToSection (gradeℂ n) (L (a j)) (φ j l)))
  let q := fun j g (hg : Z g ∈ U j) l =>
    nativeDiscPointEvaluation g (X.presheaf.germ (U j) (Z g) hg (b j l))
  let W := fun j g l => nativeDiscPatchEval (gradeℂ n) i Z
    (fun g => nativeDiscPointEvaluation g) (L (a j)) (φ j l) g
  have he (j g) (hg : Z g ∈ U j) : q j g hg = W j g := by
    funext l
    have hh : i (Z g) ∈ O j := (hlocal j).1 hg
    unfold q b W nativeDiscPatchEval
    rw [X.presheaf.germ_res_apply, dite_eq_left hh]
  have H' (j) : ∃ h : (Fin (n + 1) → ℂ) → ℝ, ∀ g, g ≫ sX = 𝟙 _ → ∀ hg : Z g ∈ U j,
      ContDiffAt ℝ ∞ h (q j g hg) ∧ h (q j g hg) = S j g := by
    let A := {g : Sℂ ⟶ X // g ≫ sX = 𝟙 _ ∧ Z g ∈ U j}
    obtain ⟨f, hf⟩ := ambient_extension (fun g : A => W j g.val) (fun g => S j g.val)
      (fun g => by
        obtain ⟨h, hh⟩ := ((hlocal j).2 g.val g.property.1 g.property.2).2
        exact ⟨h, hh.mono fun _ hy => ⟨hy.1, fun u => hy.2 u.val u.property.1 u.property.2⟩⟩)
    refine ⟨f, fun g hs hg => ?_⟩
    rw [he]
    exact hf ⟨g, hs, hg⟩
  choose B hB using H'
  let D := fun j g => if hg : Z g ∈ U j then B j (q j g hg) else 1
  have hw (j v) (h : Z (rV v) ∈ U j) : D j (rV v) = S j (rV v) :=
    (dite_eq_left h).trans (hB j _ (hr v) h).2
  refine ⟨Q, E, ℓ, U, d, C, fun _ => n + 1, b, B, hc, ?_, hℓ, hd, ht, ?_, ?_, hloc⟩
  · intro j g hs hg
    obtain ⟨h₁, h₂⟩ := hB j g hs hg
    exact ⟨h₁, h₂.symm ▸ ((hlocal j).2 g hs hg).1⟩
  · intro j v hj
    obtain ⟨hχ, u, hu, hd', hS⟩ := hreg j v hj
    refine ⟨?_, u, hu, hd', ?_⟩
    · intro u w
      have hlog : (fun y => Real.log (D j (rV y))) =ᶠ[𝓝 v] fun y => Real.log (S j (rV y)) :=
        (hv.continuousAt.eventually ((U j).isOpen.eventually_mem hj)).mono
          fun y hy => congrArg Real.log (hw j y hy)
      exact (hχ u w).trans (congrArg _ (localDdc_congr hlog.symm u w))
    · refine (hw _ _ (hd _).1).trans (hS.trans ?_)
      exact congrArg _ (hw _ _ hj).symm
  intro v
  obtain ⟨O', ho, s, ψ, hg, hψ, u, hu, he', hp⟩ := hcenter v
  refine ⟨O', ho, s, ψ, hg, hψ, u, hu, he', ?_⟩
  rw [show S (Z (rV v)) (rV v) = D (Z (rV v)) (rV v) from (hw _ _ (hd _).1).symm] at hp
  exact hp

end DifferentialGeometry.PDE.RicciFlow
end
