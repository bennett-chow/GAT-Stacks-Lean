/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Analytic density of the inverse images of Zariski opens -/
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

/-- Nonempty algebraic opens are dense on the given analytic carrier. -/
def nativeDiscPointDense {X : Scheme.{0}} {V : Type*} [TopologicalSpace V] (z : V → X) : Prop :=
  ∀ W : X.Opens, Nonempty W → Dense {v | z v ∈ W}

/-- Use regular parameters locally and the global transcendence degree bound.
The analytic carrier need not be connected or contain every complex point. -/
def nativeDiscMarkingPointdenseContract : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of ℂ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
    let z := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (r y)
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
    (∀ y, r y ≫ s = 𝟙 _) → Algebra.trdeg ℂ X.functionField ≤ ↑(Module.finrank ℂ F) →
    nativeDiscPointSections F z ε →
    (∀ y, nativeDiscPointParameters z ε (chartAt F y) (chartAt F y y)) →
    nativeDiscPointDense z

open private source_affine_dimension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormal
open private eval_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation

private lemma dense_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : ℕ} (f : F → Fin n → ℂ) (G : (Fin n → ℂ) → F) (x : F)
    (hf : ContDiffAt ℂ ∞ f x) (hG : DifferentiableAt ℂ G (f x))
    (he : G ∘ f =ᶠ[𝓝 x] id) : Function.Injective (fderiv ℂ f x) := by
  have hd : fderiv ℂ (G ∘ f) x = fderiv ℂ id x := he.fderiv_eq
  rw [fderiv_comp _ hG (hf.differentiableAt (by simp)), fderiv_id] at hd
  have hi : Function.LeftInverse (fderiv ℂ G (f x)) (fderiv ℂ f x) :=
    fun v => DFunLike.congr_fun hd v
  exact hi.injective

private lemma dense_basic {X : Scheme.{0}} [IsIntegral X] (U W : X.Opens)
    [Nonempty U] [Nonempty W] (hu : IsAffineOpen U) :
    ∃ a : Γ(X, U), a ≠ 0 ∧ X.basicOpen a ≤ W := by
  have hη (O : X.Opens) [Nonempty O] : genericPoint X ∈ O :=
    ((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by simpa using ‹Nonempty O›)
  obtain ⟨a, ha, h⟩ := hu.exists_basicOpen_le (⟨genericPoint X, hη W⟩ : W) (hη U)
  refine ⟨a, ?_, ha⟩
  intro hz
  rw [hz, X.mem_basicOpen _ _ (hη U), _root_.map_zero] at h
  exact not_isUnit_zero h

/-- A vanishing affine germ would contradict the dimension bound at a
point with a differentiable left inverse. Use the given point evaluations
throughout the affine neighborhood, with arbitrary values outside it. -/
theorem native_disc_marking_pointdense : nativeDiscMarkingPointdenseContract := by
  classical
  intro X _ s E _ _ _ Y _ _ _ r z ε hr hd hs hp W hW p
  let c := chartAt E p
  let x := c p
  have h₀ : c.symm x = p := c.left_inv (mem_chart_source E p)
  have hlim : Tendsto c.symm (𝓝 x) (𝓝 p) := by
    simpa only [ContinuousAt, x, c.left_inv (mem_chart_source E p)] using
      c.continuousAt_symm (c.map_source (mem_chart_source E p))
  obtain ⟨O, hO, n, u, G, hG, hg⟩ := hp p
  have ho : z (c.symm x) ∈ O := hO
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open ho O.isOpen
  have hu₀ : z p ∈ U := by rwa [h₀] at hx
  have : Nonempty U := ⟨⟨z p, hu₀⟩⟩
  have hn : ∀ᶠ y in 𝓝 p, z y ∈ U := hs.1.1.continuousAt.eventually (U.isOpen.eventually_mem hu₀)
  obtain ⟨_, hₐ, hdim⟩ := source_affine_dimension X (nativeDiscPointScalars s) U
    (Module.finrank ℂ E) hd
  let val (y : Y) (hy : z y ∈ U) : Γ(X, U) →ₐ[ℂ] ℂ :=
    { (ε y).comp (X.presheaf.germ U (z y) hy).hom with
      commutes' := by
        intro a
        rw [hₐ]
        change ε y (X.presheaf.germ U (z y) hy
          (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (nativeDiscPointScalars s a))) = _
        rw [X.presheaf.germ_res_apply]
        exact eval_scalar s (r y) (hr y) a }
  let e (y : Y) := if hy : z y ∈ U then val y hy else val p hu₀
  let t (i : Fin n) := X.presheaf.map (homOfLE (show U ≤ O from hsub)).op (u i)
  let F := fun (y : Y) i => e y (t i)
  have hf : ContDiffAt ℂ ∞ (F ∘ c.symm) x := by
    apply contDiffAt_pi.mpr
    intro i
    have hm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y => e y (t i)) p := by
      apply hs.2 U p hu₀ (t i)
      filter_upwards with y hy
      rw [show e y = val y hy from dite_eq_left hy]
      rfl
    have h := contMDiffAt_iff_source.mp hm
    simpa [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt, F, c, x] using! h
  have hval (y) (hy : z (c.symm y) ∈ U) : (F ∘ c.symm) y =
      fun i => ε (c.symm y) (X.presheaf.germ O _ (hsub hy) (u i)) := by
    funext i
    change e (c.symm y) (t i) = _
    rw [show e (c.symm y) = val _ hy from dite_eq_left hy]
    change ε _ (X.presheaf.germ U _ hy (t i)) = _
    unfold t
    rw [X.presheaf.germ_res_apply]
  have hG' : DifferentiableAt ℂ G ((F ∘ c.symm) x) := by
    rw [hval x hx]
    exact hG
  have he : G ∘ (F ∘ c.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [hg, hlim.eventually hn] with y hy hy'
    rw [Function.comp_apply, hval y hy']
    exact hy (hsub hy')
  obtain ⟨a, ha, hW'⟩ := dense_basic U W hu
  have hfreq := native_disc_germ_faithful (e ∘ c.symm) t x (F ∘ c.symm) hdim hf
    (dense_coord _ G x hf hG' he) (Eventually.of_forall fun _ _ => rfl) a ha
  apply mem_closure_iff_frequently.mpr
  intro hbad
  obtain ⟨y, hy, hy₀, hy₁⟩ := (hfreq.and_eventually (hlim.eventually (hn.and hbad))).exists
  apply hy₁
  apply hW'
  apply (X.mem_basicOpen a _ hy₀).mpr
  have hloc : IsLocalHom (ε (c.symm y)) := Scheme.isLocalHom_stalkClosedPointTo' (r _)
  rw [← isUnit_map_iff (ε (c.symm y)), isUnit_iff_ne_zero]
  change e (c.symm y) a ≠ 0 at hy
  rw [show e (c.symm y) = val _ hy₀ from dite_eq_left hy₀] at hy
  exact hy

end DifferentialGeometry.PDE.RicciFlow
end
