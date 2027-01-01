/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStepsInputs

/-! # Spatial smoothing for the regular outputs of the implicit scheme -/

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

open DifferentialGeometry.DifferentialForm (exteriorDerivative_add exteriorDerivative_smul)

omit [FiniteDimensional ℂ F] [T2Space B] [T2Space S] [CompactSpace S] [BorelSpace S] in
/-- The estimates apply to the very same step as the scalar interior
sequence. Only its old datum needs a prior uniform bound. -/
theorem spatial_steps [ConnectedSpace G] [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (T : ℝ) (z₀ : Ω → ℝ) :
    SpatialSteps p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ T z₀ := by
  unfold SpatialSteps
  intro m ε μ R f₀ hj hi baseM baseX norm dim res hr sec hd kh pos axes ha dense hp hw hW
    slope hf inj agree slices steps
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; omega)
  have : ∀ w, IsLocalHom (ε w) := fun w =>
    (native_disc_marking_pointevaluation p base (pt w) (hr w)).1
  have nonneg (i : ι) (y : G) : 0 ≤ D i y := by
    obtain ⟨_, _, _, _, _, germs, _⟩ := axes y
    obtain ⟨_, _, positive, equality⟩ := germs.self_of_nhds i
    exact (mul_nonneg positive.le (sq_nonneg _)).trans_eq equality.symm
  intro s t hst ht w hw'
  have hs : s ∈ Icc 0 T := ⟨hw'.elim (fun hh => hh.1.ge) (fun hh => hh.1.le), hst.le.trans ht.2⟩
  obtain ⟨center, amb, c, hc, major⟩ := slices t ht
  obtain ⟨v, V, δ, g, u, r, cv, repr, small, lim, old, kg, form, mass, prev, value, localEst⟩ :=
    steps s t hst ht w hw'
  let l := (2 * (t - s))⁻¹
  have hl : 0 < l := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hst))
  have patch : ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt (R t) x := by
    refine ⟨Ω, Ω.isOpen, dense.nonempty, ?_⟩
    intro y hy v hv
    refine lt_of_lt_of_le (mul_pos hc (k.pos _ _ ?_)) (major y v)
    let x : Ω := ⟨y, hy⟩
    intro he
    let w' : TangentSpace I x := v
    suffices w' = 0 from hv this
    apply inj x
    dsimp only [f₀]
    rw [map_zero, mfderiv_comp x ((SchwarzPotential.contMDiff_real_of_complex hf).mdifferentiableAt
      (by simp)) (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)),
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
    exact he
  have sem := (native_disc_marking_pointpositive (gradeℂ b₁) (p ≫ i) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading b₁).2.1 E m ε
    (R t) sec amb).1
  have closed : IsClosedReal11 (R t) := by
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
  obtain ⟨B, hB, bound⟩ := spatial_bound h (R t) D a δ g q u r l kh closed sem patch nonneg
    small lim klt hl old kg form mass
  refine ⟨v, V, cv, repr, localEst B hB bound, ?_⟩
  have op : OpenStepVolume Ω W h (R t) (R s) D a q l := by
    refine ⟨dense, hp, hw, ?_⟩
    intro x v'
    rw [agree s hs x v', agree t (Ioc_subset_Icc_self ht) x v', ← slope,
      form_add_apply, form_add_apply, form_add_apply, form_smul_apply, form_smul_apply,
      form_smul_apply, manifoldDdc_eq_localDdc]
    dsimp only [l]
    field_simp [sub_ne_zero.mpr hst.ne']
    ring
  exact resolution_smoothing p base b₀ b₁ j i pt z d h (R t) (R s) D a δ g q u r l c k f
    Ω W (C.atTime H t) e (A + t • χ) V hj hi baseM baseX norm dim res hr sec hd kh amb pos axes
    patch small lim klt op hl old kg form mass hc major prev center
    (agree t (Ioc_subset_Icc_self ht)) value


end MMPCheck.Projective
end
