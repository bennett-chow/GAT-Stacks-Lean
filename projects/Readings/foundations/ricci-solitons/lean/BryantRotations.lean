/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.KillingFlow
import RicciFlow.Geometry.Metric.RicciSoliton.BryantHomothety
import RicciFlow.Geometry.Metric.RicciSoliton.CountingFields

/-! # Counting smooth infinitesimal isometries on the manifold

The trace estimates and their realization by global fields are hypotheses.
The kernel below is for the intrinsic Lie derivative of the given metric.
The first route uses only two fields. The second tests the corrected scaling
against the scalar maximum and yields three fields without a bracket.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety RicciFlow.Geometry.CountingFields

namespace RicciFlow.Geometry.BryantRotations

variable {S U B G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {T : ℕ → S →L[ℝ] S} {C : ℝ}

/-- Conditions on the vector Dirichlet transfers after fixing the initial level. -/
structure VectorData (C : ℝ) (T : ℕ → S →L[ℝ] S) (P : ℕ → S →L[ℝ] U)
    (J : ℕ → U →ₗ[ℝ] S) : Prop where
  pos : 0 < C
  step : Estimates C T P
  compact : ∀ i, IsCompactOperator (T i)
  right : ∀ i x, P i (J i x) = x
  size : ∀ i x, ‖J i x‖ ≤ 2 * C * ‖x‖
  seven : finrank ℝ U = 7

variable {P : ℕ → S →L[ℝ] U} {J : ℕ → U →ₗ[ℝ] S}

-- BEGIN READER seven_traces
theorem seven_traces (h : VectorData C T P J) :
    FiniteDimensional ℝ (traces T) ∧ finrank ℝ (traces T) = 7 := by
  let e := LinearEquiv.ofBijective (initial T P)
    (initial_bijective h.pos h.step h.compact J h.right h.size)
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans h.seven⟩
-- END READER seven_traces

private theorem independent {A Z X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup A] [Module ℝ A]
    [AddCommMonoid Z] [Module ℝ Z] {H : Submodule ℝ Z} {R : H →ₗ[ℝ] Y}
    {F : X →ₗ[ℝ] A} {V : A →ₗ[ℝ] Z}
    (v : FiniteDimensional ℝ X ∧ finrank ℝ X = 7)
    (bounds : FiniteDimensional ℝ (LinearMap.range R) ∧
      finrank ℝ (LinearMap.range R) ≤ 5)
    (detect : Function.Injective R) (inj : Function.Injective F) (into : ∀ u, V (F u) ∈ H)
    {n : ℕ} (count : n ≤ 2 ∨ (n ≤ 3 ∧ ∃ a ∈ H, ∀ u, a ≠ V (F u))) :
    ∃ K : Fin n → A, LinearIndependent ℝ K ∧
      ∀ i, K i ∈ LinearMap.range F ∧ V (K i) = 0 := by
  let L := R.comp ((V.comp F).codRestrict H into)
  obtain ⟨fv, dim⟩ := v
  obtain ⟨fy, size⟩ := bounds
  have le : LinearMap.range L ≤ LinearMap.range R := LinearMap.range_comp_le_range _ _
  have gap : n ≤ finrank ℝ (LinearMap.ker L) := by
    have eq := LinearMap.finrank_range_add_finrank_ker L
    rcases count with small | ⟨_, a, ha, missing⟩
    · have rank := Submodule.finrank_mono le
      omega
    · have lt : LinearMap.range L < LinearMap.range R := by
        refine ⟨le, fun back => ?_⟩
        obtain ⟨u, hu⟩ := back (show R ⟨a, ha⟩ ∈ LinearMap.range R from ⟨_, rfl⟩)
        have he : R ⟨a, ha⟩ = R ⟨V (F u), into u⟩ := hu.symm
        exact missing u (congrArg Subtype.val (detect he))
      have rank := Submodule.finrank_lt_finrank_of_lt lt
      omega
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank gap
  let incl := (LinearMap.ker L).subtype
  refine ⟨F ∘ incl ∘ u, (hu.map' incl (LinearMap.ker L).ker_subtype).map' F
    (LinearMap.ker_eq_bot.mpr inj), fun i => ⟨⟨incl (u i), rfl⟩, ?_⟩⟩
  have hz : R ⟨V (F (incl (u i))), into _⟩ = R 0 :=
    (show L (incl (u i)) = 0 from (u i).property).trans (map_zero R).symm
  exact congrArg Subtype.val (detect hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


/-- The restrictions of actual global tensors are bounded after weighting.
Only a priori estimates and detection by all levels are required. -/
structure TensorData (C : ℝ) (Q : ℕ → B →ₗ[ℝ] G) (Y : Submodule ℝ (pointwiseBilin (M := M) I))
    (R : Y →ₗ[ℝ] (ℕ → B)) : Prop where
  pos : 0 < C
  controlled : ∀ y, Controlled C Q (R y)
  detect : Function.Injective R
  five : finrank ℝ G = 5

variable {Q : ℕ → B →ₗ[ℝ] G} {Y : Submodule ℝ (pointwiseBilin (M := M) I)} {R : Y →ₗ[ℝ] (ℕ → B)}
  {D : ℝ} {g : SmoothRiemannianMetric I M}
  {F : traces T →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
-- BEGIN READER five_tensors
theorem five_tensors (h : TensorData (I := I) (M := M) D Q Y R) :
    FiniteDimensional ℝ (LinearMap.range R) ∧ finrank ℝ (LinearMap.range R) ≤ 5 := by
  obtain ⟨fin, bound⟩ := tensor_bound h.pos Q (LinearMap.range R) (by
    rintro _ ⟨y, rfl⟩
    exact h.controlled y)
  rw [h.five] at bound
  exact ⟨fin, bound⟩
-- END READER five_tensors

-- BEGIN READER two_fields
theorem two_fields (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y) :
    ∃ K : Fin 2 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, LinearIndependent ℝ K ∧
      ∀ i, K i ∈ LinearMap.range F ∧ lieDerivMetric g (K i) = 0 := by
  exact independent (V := variation g) (seven_traces v) (five_tensors t)
    t.detect inj into (.inl le_rfl)
-- END READER two_fields

/-- A smooth flow on the whole time axis, including its initial value. -/
structure Generates (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M) : Prop where
  ode : ∀ x, IsMIntegralCurve (fun s => Φ s x) V
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)
  initial : Φ 0 = Diffeomorph.refl I M ∞
  add : ∀ s t, Φ (s + t) = (Φ s).trans (Φ t)
  inverse : ∀ t, (Φ t).symm = Φ (-t)

variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] {o : M}

-- BEGIN READER generates_isometries
theorem generates_isometries (complete : RiemannianMetricComplete g)
    {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (kill : variation g V = 0) :
    ∃ Φ, Generates V Φ ∧ ∀ s, Diffeomorph.pullbackMetric g (Φ s) = g := by
  obtain ⟨Φ, ode, smooth, start, add, inv, iso, _⟩ :=
    KillingFlow.isometric_flow complete (K := V) kill
  exact ⟨Φ, ⟨ode, smooth, start, add, inv⟩, iso⟩
-- END READER generates_isometries

-- BEGIN READER missing_tensor_of_complete
theorem missing_tensor_of_complete (complete : RiemannianMetricComplete g)
    (hpos : 0 < metricScalarAt g o) (hmax : ∀ x, metricScalarAt g x ≤ metricScalarAt g o)
    {V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {A : pointwiseBilin (M := M) I}
    (corr : ∀ x u w, A x u w = lieDerivMetric g W x u w - g.inner x u w) :
    A ≠ variation g V := by
  intro eq
  have scale (x) (u w : TangentSpace I x) :
      lieDerivMetric g (W - V) x u w = 1 * g.inner x u w := by
    rw [variation_sub, one_mul]
    change lieDerivMetric g W x u w - variation g V x u w = _
    rw [← eq, corr, sub_sub_cancel]
  obtain ⟨Φ, ode, smooth, _⟩ := KillingFlow.global_flow complete scale
  exact one_ne_zero (no_dilation hpos hmax (V := W - V) (Φ := Φ) ode smooth scale)
-- END READER missing_tensor_of_complete

-- BEGIN READER three_fields
theorem three_fields (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (hpos : 0 < metricScalarAt g o) (hmax : ∀ x, metricScalarAt g x ≤ metricScalarAt g o)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {A : pointwiseBilin (M := M) I} (ha : A ∈ Y)
    (corr : ∀ x u w, A x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g) :
    ∃ K : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, LinearIndependent ℝ K ∧
      ∀ i, K i ∈ LinearMap.range F ∧ lieDerivMetric g (K i) = 0 := by
  apply independent (V := variation g) (seven_traces v) (five_tensors t)
    t.detect inj into
  refine .inr ⟨le_rfl, A, ha, fun u => ?_⟩
  exact missing_tensor_of_complete complete hpos hmax corr (V := F u)
-- END READER three_fields

-- BEGIN READER three_isometries
theorem three_isometries (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (hpos : 0 < metricScalarAt g o) (hmax : ∀ x, metricScalarAt g x ≤ metricScalarAt g o)
    (uniq : ∀ x, metricScalarAt g x = metricScalarAt g o → x = o)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {A : pointwiseBilin (M := M) I} (ha : A ∈ Y)
    (corr : ∀ x u w, A x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g) :
    ∃ K : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, LinearIndependent ℝ K ∧
      ∀ i, lieDerivMetric g (K i) = 0 ∧ K i o = 0 ∧
        ∃ Φ, Generates (K i) Φ ∧ ∀ s, Diffeomorph.pullbackMetric g (Φ s) = g ∧ Φ s o = o := by
  obtain ⟨K, independent, hk⟩ := three_fields v t inj into hpos hmax ha corr complete
  refine ⟨K, independent, fun i => ?_⟩
  have h := (hk i).2
  obtain ⟨Φ, gen, iso⟩ := generates_isometries complete (V := K i) h
  exact ⟨h, vanishes_at_tip uniq gen.ode gen.smooth gen.initial h,
    Φ, gen, fun s => ⟨iso s, fixes_tip uniq gen.ode gen.smooth gen.initial h s⟩⟩
-- END READER three_isometries

end RicciFlow.Geometry.BryantRotations
