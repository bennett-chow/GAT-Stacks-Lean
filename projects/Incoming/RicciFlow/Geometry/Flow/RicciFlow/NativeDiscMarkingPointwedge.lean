/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Top form evaluations in regular and resolution charts -/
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

/-- Locally S is an element of the line spanned by diagonal evaluations of
tensor products of top forms. B is a resolution frame, holomorphic in the
fixed chart and nonzero at its center. The pullback law is on tangent tuples. -/
def nativeDiscPointWedge {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ) : Prop :=
  ∃ (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (ℓ : ℕ)
      (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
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
      (G : Y → ℝ) (H : V → ℝ) (S : V → (Fin (Module.finrank ℂ F) → F) → ℂ)
      (B : Y → F [⋀^Fin (Module.finrank ℂ F)]→ₗ[ℂ] ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ v, S v ∈ Submodule.span ℂ (Set.range
        (fun A : Fin ℓ → F [⋀^Fin (Module.finrank ℂ F)]→ₗ[ℂ] ℂ =>
          fun t : Fin (Module.finrank ℂ F) → F => ∏ l, A l t))) ∧
      B p ≠ 0 ∧
      (let c := chartAt F p
       let b := fun w => B (c.symm w) ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) c.symm w : F →L[ℂ] F) ∘ E)
       ∀ᶠ w in 𝓝 (c p), ContDiffAt ℂ ∞ b w) ∧
      (∀ hp : p ∈ Ω, let v := iV ⟨p, hp⟩
        (∀ᶠ y in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y) ∧
        ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] = 2 * localDdc H v u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ G y ∧
        ∀ hy' : y ∈ Ω, let x : Ω := ⟨y, hy'⟩
          H (iV x) = G y ∧
          D (iV x) = Real.exp (H (iV x)) * (‖S (iV x) E‖ ^ 2) ^ (1 / (ℓ : ℝ)) ∧
          ∀ a : M.presheaf.stalk (m y),
            algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
            ∀ t : Fin (Module.finrank ℂ F) → TangentSpace 𝓘(ℂ, F) x,
              S (iV x) ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x : F →L[ℂ] F) ∘ t) =
                ε y a * (B y t) ^ ℓ

/-- Recover both complex determinants and the neighboring nonzero frame
coefficient in the same chart, also at a center outside the regular open. -/
def nativeDiscMarkingPointwedgeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ),
    nativeDiscPointWedge p₀ F m ε z α Ω iV χ D →
    nativeDiscPointPluri p₀ F m ε z α Ω iV χ D

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

local notation "IC" => 𝓘(ℂ, F)

omit [FiniteDimensional ℂ F] in
private lemma frame_change {n ℓ : ℕ} (E : Module.Basis (Fin n) ℂ F)
    (S : (Fin n → F) → ℂ)
    (h : S ∈ Submodule.span ℂ (Set.range (fun A : Fin ℓ → F [⋀^Fin n]→ₗ[ℂ] ℂ =>
      fun t : Fin n → F => ∏ l, A l t)))
    (L R : F →L[ℂ] F) :
    S (L ∘ (R ∘ E)) = S E * (L.det * R.det) ^ ℓ := by
  have hA (A : F [⋀^Fin n]→ₗ[ℂ] ℂ) :
      A (L ∘ (R ∘ E)) = A E * (L.det * R.det) := by
    let T := L.toLinearMap.comp R.toLinearMap
    have h' : A (T ∘ E) = A E * E.det (T ∘ E) := by
      simpa only [AlternatingMap.smul_apply, smul_eq_mul] using
        DFunLike.congr_fun (A.eq_smul_basis_det E) (T ∘ E)
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_comp] at h'
    exact h'
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨A, rfl⟩ := ha
    simp only [hA, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  | zero => simp
  | add a b _ _ ha hb => rw [Pi.add_apply, ha, hb, Pi.add_apply, add_mul]
  | smul k a _ ha => rw [Pi.smul_apply, ha, Pi.smul_apply, smul_mul_assoc]

omit [FiniteDimensional ℂ F] in
private lemma frame_derivative (p y : Y) (hy : y ∈ (chartAt F p).source) :
    let c := chartAt F p
    (mfderiv IC IC c.symm (c y) : F →L[ℂ] F) =
      fderiv ℂ (chartAt F y ∘ c.symm) (c y) := by
  intro c
  have hd := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) y
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) p
  have h₁ := (contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt
    ((chartAt F y).open_source.mem_nhds (mem_chart_source F y))
  have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hy))
  have he := c.left_inv hy
  have h₃ : ContMDiffAt IC IC ∞ (chartAt F y) (c.symm (c y)) := by
    rw [he]
    exact h₁
  have hm := mfderiv_comp (c y) (h₃.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  have h₄ (z : Y) (v : F) : (mfderiv IC IC (chartAt F z) z : F →L[ℂ] F) v = v :=
    congrArg (fun L => L v) (mfderiv_extChartAt_self (I := IC) (x := z))
  ext v
  refine ((DFunLike.congr_fun hm v).trans ?_).symm
  change (mfderiv IC IC (chartAt F y) (c.symm (c y)) : F →L[ℂ] F)
    ((mfderiv IC IC c.symm (c y) : F →L[ℂ] F) v) = _
  rw [he]
  exact h₄ y _

omit [FiniteDimensional ℂ F] in
private lemma frame_center (p : Y) :
    let c := chartAt F p
    (mfderiv IC IC c.symm (c p) : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F := by
  have h := mfderivWithin_range_extChartAt_symm (I := IC) (x := p)
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  exact h

/-- The comparison takes place on the fixed chart frame. No branch of a
root of the regular pluricanonical generator is selected. -/
theorem native_disc_marking_pointwedge : nativeDiscMarkingPointwedgeContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ m ε δ _ z α Ω V _ _ _ iV χ D hp
  obtain ⟨E, ℓ, K, U, d, hℓ, hu, ht, h⟩ := hp
  refine ⟨ℓ, K, U, d, hℓ, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hframes⟩ := h e he
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨O, f, j, G, H, S, B, ho, hj, hf, hk, hs, hn, hb, hc, hw⟩ := hframes p
  let c := chartAt F p
  let R := fun w => (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) c.symm w : F →L[ℂ] F)
  let b := fun w => B (c.symm w) (R w ∘ E)
  have hpi := mem_chart_source F p
  have heq : b (c p) = B p E := by
    have hR : R (c p) = ContinuousLinearMap.id ℂ F := frame_center p
    unfold b
    rw [hR, c.left_inv hpi]
    rfl
  have hne : b (c p) ≠ 0 := heq ▸ (AlternatingMap.map_basis_ne_zero_iff E (B p)).mpr hn
  have h₀ : ∀ᶠ w in 𝓝 (c p), ContDiffAt ℂ ∞ b w := hb
  have h₁ : ∀ᶠ w in 𝓝 (c p), b w ≠ 0 := h₀.self_of_nhds.continuousAt.eventually_ne hne
  have h₂ := c.continuousAt hpi
  refine ⟨O, f, j, G, H, fun v => S v E, b ∘ c, ho, hj, hf, hk, hc, ?_⟩
  filter_upwards [hw, c.open_source.mem_nhds hpi, h₂.eventually h₀, h₂.eventually h₁]
    with y hy hyc hby hny
  have hchart := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) p
  refine ⟨hy.1, hby.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hchart hyc), hny, ?_⟩
  intro hy' x
  obtain ⟨hH, hD, hform⟩ := hy.2 hy'
  refine ⟨hH, hD, ?_⟩
  intro a ha J L
  have hr : (R (c y)).det = J :=
    congrArg ContinuousLinearMap.det (frame_derivative p y hyc)
  have ht : (b ∘ c) y = B y (R (c y) ∘ E) := by
    change B (c.symm (c y)) (R (c y) ∘ E) = _
    rw [c.left_inv hyc]
  rw [← hr, ht]
  exact (frame_change E (S (iV x)) (hs _) (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x)
    (R (c y))).symm.trans (hform a ha (R (c y) ∘ E))

end DifferentialGeometry.PDE.RicciFlow
end
