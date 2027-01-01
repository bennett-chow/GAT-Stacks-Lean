/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSteps
import SpatialFrame
import SpatialInterior
import SpatialSchemeInputs

/-! # A single compact family for the scalar and metric schemes -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open DifferentialGeometry.DifferentialForm (exteriorDerivative_add exteriorDerivative_smul)

omit [FiniteDimensional ℂ F] [T2Space B] [CompactSpace S] [T2Space S] [BorelSpace S] in
/-- Use the same scalar family for a fixed input and its step length.
The initial input needs no strict disk margin. -/
theorem spatial_scheme [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) :
    SpatialScheme p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T v₀ := by
  unfold SpatialScheme
  intro m ε μ R K f₀ stop cv₀ hj hi baseM baseX norm dim res hr sec hd kh pos axes ha dense hp hw
    hW slope hf inj mk volume agree slices steps V _ _ P₀ m₀ model
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; omega)
  have : ∀ w, IsLocalHom (ε w) := fun w =>
    (native_disc_marking_pointevaluation p base (pt w) (hr w)).1
  have nonneg (i : ι) (y : G) : 0 ≤ D i y := by
    obtain ⟨_, _, _, _, _, germs, _⟩ := axes y
    obtain ⟨_, _, positive, equality⟩ := germs.self_of_nhds i
    exact (mul_nonneg positive.le (sq_nonneg _)).trans_eq equality.symm
  have pw (x : Ω) : 0 < W x := by
    rw [hw]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp x i) _)
  have cw : Continuous W := by
    have eq : W = fun x => Real.exp (Real.log (W x)) := funext fun x => (Real.exp_log (pw x)).symm
    rw [eq]
    exact Real.continuous_exp.comp hW.continuous
  have frame (t) (ht : t ∈ Ioo 0 b) : (C.atTime H t).HasVolumeFrame σ μ R :=
    (spatial_frame Ω (C.atTime H t) e (A + t • χ) h W σ (slices t ht).1 (slices t ht).2.1
      pw cw mk volume).1
  have scalar (s t) (hst : s < t) (ht : t ∈ Ioo 0 b) (v : S → ℝ)
      (app : SpatialApproximants Ω (C.atTime H t) (L t) h k f P Y D a q s t v) :
      (C.atTime H t).HasInteriorApproximation (L t) σ μ (t - s) v := by
    obtain ⟨Z, δ, g, u, r, small, lim, old, conv, kg, form, mass, _, value, est⟩ := app
    obtain ⟨center, _, symm, amb, geom, c, hc, major⟩ := slices t ht
    have bd : ∃ B : ℝ, ∀ j x, |u j x| ≤ B := by
      let l := (2 * (t - s))⁻¹
      have hl : 0 < l := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hst))
      have patch : ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt (P + t • Y) x := by
        refine ⟨Ω, Ω.isOpen, dense.nonempty, ?_⟩
        intro y hy v hv
        refine lt_of_lt_of_le (mul_pos hc (k.pos _ _ ?_)) (major y v)
        let x : Ω := ⟨y, hy⟩
        intro he
        let w' : TangentSpace I x := v
        suffices w' = 0 from hv this
        apply inj x
        dsimp only [f₀]
        have realF := SchwarzPotential.contMDiff_real_of_complex hf
        rw [map_zero, mfderiv_comp x (realF.mdifferentiableAt
          (by simp)) (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)),
          ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
        exact he
      have sem := (native_disc_marking_pointpositive (gradeℂ b₁) (p ≫ i) MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading b₁).2.1 E m ε
        (P + t • Y) sec amb).1
      have closed : IsClosedReal11 (P + t • Y) := by
        refine ⟨?_, amb.1⟩
        have eq := (kg 0).2
        rw [form 0, exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_smul,
          kh.2, exteriorDerivative_manifoldDdc, smul_zero, add_zero, add_zero] at eq
        exact eq
      let ν := vol h
      have klt : HasKltSmoothing ((ν univ)⁻¹ • ν)
          (fun j => spatialDensity D a q (δ j)) (spatialDensity D a q 0) := by
        unfold spatialDensity
        simp only [add_zero]
        exact
          axis_smoothing h d (fun y i => D i y) a (fun y => Real.exp (q y)) δ hd axes ha
            (Real.continuous_exp.comp q.contMDiff.continuous) (fun _ => Real.exp_pos _)
            (fun j => Ioo_subset_Ioc_self (small j)) lim
      obtain ⟨B, _, bound⟩ := spatial_bound h (P + t • Y) D a δ g q u r l kh closed sem
        patch nonneg small lim klt hl old kg form mass
      exact ⟨B, bound⟩
    obtain ⟨maps, index, cover, mass', θ, K', U, lo, up, F', rest⟩ :=
      spatial_interior Ω (C.atTime H t) e (P + t • Y) (A + t • χ) h D a q δ g u r
        (t - s) v Z (L t) σ W center symm (agree t ⟨ht.1.le, ht.2⟩) kh.1 nonneg hp hw
        (frame t ht) geom (fun j => (small j).1) lim conv (fun j => (kg j).1) form mass
        value bd (est bd)
    exact ⟨maps, index, cover, mass', θ, Z, K', U, lo, up, F', rest⟩
  have inside (t) (ht : t ∈ Ioc 0 T) : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_lt stop⟩
  refine ⟨⟨model, frame, ?_⟩, ?_, ?_⟩
  · intro s t hs hst ht v cv strict smooth
    have h : t ∈ Ioo 0 b := ⟨hs.trans hst, ht⟩
    exact scalar s t hst h v (steps s t hst h v cv (Or.inr ⟨hs, strict, smooth⟩))
  · intro t ht
    have h := inside t ht
    simpa only [sub_zero] using scalar 0 t ht.1 h v₀
      (steps 0 t ht.1 h v₀ cv₀ (Or.inl ⟨rfl, ht.2, rfl⟩))
  refine spatial_steps p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ T
    (v₀ ∘ C.inclusion) hj hi baseM baseX norm dim res hr sec hd kh pos axes ha dense hp hw hW
    slope hf inj (fun t ht => agree t ⟨ht.1, ht.2.trans_lt stop⟩) ?_ ?_
  · intro t ht
    obtain ⟨center, _, _, amb, _, major⟩ := slices t (inside t ht)
    exact ⟨center, amb, major⟩
  intro s t hst ht w adm
  have iT := inside t ht
  have input : ∃ v : S → ℝ, Continuous v ∧ w = v ∘ C.inclusion ∧
      SpatialApproximants Ω (C.atTime H t) (L t) h k f P Y D a q s t v := by
    rcases adm with ⟨hs, eq⟩ | ⟨hs, smooth, _, v, cv, eq, strict⟩
    · exact ⟨v₀, cv₀, eq, steps s t hst iT v₀ cv₀ (Or.inl ⟨hs, ht.2, rfl⟩)⟩
    · rw [eq] at smooth
      exact ⟨v, cv, eq, steps s t hst iT v cv (Or.inr ⟨hs, strict, smooth⟩)⟩
  obtain ⟨v, cv, rep, Z, δ, g, u, r, small, lim, old, conv, kg, form, mass, prev, value, est⟩ :=
    input
  refine ⟨v, Z, δ, g, u, r, cv, rep, small, lim, old, kg, form, mass, prev, value, ?_⟩
  intro B _ bound
  obtain ⟨center, _, symm, _, geom, _⟩ := slices t iT
  exact spatial_interior Ω (C.atTime H t) e (P + t • Y) (A + t • χ) h D a q δ g u r
    (t - s) v Z (L t) σ W center symm (agree t ⟨iT.1.le, iT.2⟩) kh.1 nonneg hp hw
    (frame t iT) geom (fun j => (small j).1) lim conv (fun j => (kg j).1) form mass
    value ⟨B, bound⟩ (est ⟨B, bound⟩)


end MMPCheck.Projective
end
