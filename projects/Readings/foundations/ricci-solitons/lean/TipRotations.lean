/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import RicciFlow.Geometry.Metric.FixedPointFlow
import RicciFlow.Geometry.Metric.KillingGeodesic
import RicciFlow.Geometry.Metric.RicciSoliton.BryantRotations
import RicciFlow.Geometry.Metric.RicciSoliton.CountingFields
import Mathlib.Tactic.FinCases

/-! # Infinitesimal rotations at a fixed point

Encode a skew endomorphism by three entries of its lowered matrix in a
basis. With an oriented orthonormal basis these are its axial coordinates.
Recover the actual endomorphism using positivity of the metric.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety

namespace RicciFlow.Geometry.TipRotations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Infinitesimal isometries vanishing at the marked point. -/
def stationary (g : SmoothRiemannianMetric I M) (o : M) :
    Submodule ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  carrier := {V | variation g V = 0 ∧ V o = 0}
  zero_mem' := ⟨map_zero _, rfl⟩
  add_mem' := by
    rintro U V ⟨hu, eu⟩ ⟨hv, ev⟩
    exact ⟨by rw [map_add, hu, hv, add_zero],
      show U o + V o = 0 by rw [eu, ev, add_zero]⟩
  smul_mem' := by
    rintro c V ⟨hv, ev⟩
    exact ⟨by rw [map_smul, hv, smul_zero],
      show c • V o = 0 by rw [ev, smul_zero]⟩

/-- The true Levi-Civita derivative at the base point. -/
def jet (g : SmoothRiemannianMetric I M) (o : M) :
    stationary g o →ₗ[ℝ] Module.End ℝ (TangentSpace I o) where
  toFun K := ((LeviCivita g) K.val o).toLinearMap
  map_add' U V := by
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.add
      (U.val.mdifferentiable o) (V.val.mdifferentiable o) (Set.mem_univ o)
    exact congrArg ContinuousLinearMap.toLinearMap h
  map_smul' c V := by
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.smul_const c
      (V.val.mdifferentiable o) (Set.mem_univ o)
    exact congrArg ContinuousLinearMap.toLinearMap h

variable {g : SmoothRiemannianMetric I M} {o : M}

-- BEGIN READER jet_skew
theorem jet_skew [T2Space M] [BoundarylessManifold I M] (K : stationary g o)
    (x y : TangentSpace I o) :
    g.inner o (jet g o K x) y + g.inner o (jet g o K y) x = 0 := by
  have h : lieDerivMetric g K.val o x y = 0 := by
    change variation g K.val o x y = _
    rw [K.property.1]
    rfl
  rw [cartan_formula_for_lie_deriv_metric, g.symm o x] at h
  exact h
-- END READER jet_skew

-- BEGIN READER jet_injective
theorem jet_injective [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (o : M) : Function.Injective (jet g o) := by
  intro U V same
  apply Subtype.ext
  refine KillingGeodesic.determined (g := g) U.property.1 V.property.1
    (U.property.2.trans V.property.2.symm) ?_
  ext v
  exact DFunLike.congr_fun same v
-- END READER jet_injective

/-- Cyclic entries with both arguments lowered. -/
def entries (g : SmoothRiemannianMetric I M) {o : M} (b : Basis (Fin 3) ℝ (TangentSpace I o)) :
    Module.End ℝ (TangentSpace I o) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A i := g.inner o (A (b (i + 1))) (b (i + 2))
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp

private theorem cyclic_zero {f : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, f i j + f j i = 0)
    (z : ∀ i, f (i + 1) (i + 2) = 0) (i j : Fin 3) : f i j = 0 := by
  have a : f 1 2 = 0 := z 0
  have b : f 2 0 = 0 := z 1
  have c : f 0 1 = 0 := z 2
  have a' : f 2 1 = 0 := by linarith [h 1 2]
  have b' : f 0 2 = 0 := by linarith [h 2 0]
  have c' : f 1 0 = 0 := by linarith [h 0 1]
  have d (k : Fin 3) : f k k = 0 := by linarith [h k k]
  fin_cases i <;> fin_cases j <;> first | assumption | exact d _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
-- BEGIN READER entries_zero
theorem entries_zero (b : Basis (Fin 3) ℝ (TangentSpace I o))
    {A : Module.End ℝ (TangentSpace I o)}
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0)
    (hz : entries g b A = 0) : A = 0 := by
  have all := cyclic_zero (f := fun i j => g.inner o (A (b i)) (b j))
    (fun i j => skew _ _) (fun i => congrFun hz i)
  apply b.ext
  intro i
  have zero : (g.inner o (A (b i))).toLinearMap = 0 := b.ext (fun j => all i j)
  by_contra bad
  exact (g.pos o _ bad).ne' (DFunLike.congr_fun zero (A (b i)))
-- END READER entries_zero

variable [T2Space M] [BoundarylessManifold I M]

-- BEGIN READER prescribe_jet
theorem prescribe_jet (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (full : Function.Surjective ((entries g b).comp (jet g o)))
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) :
    ∃ K : stationary g o, jet g o K = A := by
  obtain ⟨K, hK⟩ := full (entries g b A)
  refine ⟨K, sub_eq_zero.mp (entries_zero (g := g) b ?_ ?_)⟩
  · intro x y
    simp only [LinearMap.sub_apply, map_sub, sub_apply]
    linarith [jet_skew K x y, skew x y]
  · rw [map_sub, sub_eq_zero]
    exact hK
-- END READER prescribe_jet

-- BEGIN READER every_rotation
theorem every_rotation [PreconnectedSpace M] (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (K : Fin 3 → stationary g o) (indep : LinearIndependent ℝ (fun i => (K i).val))
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) :
    ∃ V : stationary g o, jet g o V = A := by
  let f := (entries g b).comp (jet g o)
  have faithful : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun V hv =>
      jet_injective g o ((entries_zero b (jet_skew V) hv).trans (map_zero _).symm)
  have lin : LinearIndependent ℝ K :=
    LinearIndependent.of_comp (stationary g o).subtype indep
  have span := (lin.map' f faithful).span_eq_top_of_card_eq_finrank (by
    rw [finrank_pi])
  have cover : Function.Surjective f := by
    intro a
    have sub : Submodule.span ℝ (Set.range (f ∘ K)) ≤ LinearMap.range f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨K i, rfl⟩
    rw [span] at sub
    exact sub (Submodule.mem_top : a ∈ (⊤ : Submodule ℝ (Fin 3 → ℝ)))
  exact prescribe_jet b cover A skew
-- END READER every_rotation

open Matrix

-- BEGIN READER two_axes
theorem two_axes [PreconnectedSpace M] (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (bracket : ∀ U V : stationary g o, ∃ W : stationary g o,
      entries g b (jet g o W) = entries g b (jet g o V) ⨯₃ entries g b (jet g o U))
    {U V : stationary g o} (indep : LinearIndependent ℝ ![U, V])
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) :
    ∃ K : stationary g o, jet g o K = A := by
  let f := (entries g b).comp (jet g o)
  have faithful : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun W hw =>
      jet_injective g o ((entries_zero b (jet_skew W) hw).trans (map_zero _).symm)
  have pair : LinearIndependent ℝ ![f U, f V] := by
    have he : f ∘ ![U, V] = ![f U, f V] := by ext i; fin_cases i <;> rfl
    rw [← he]
    exact indep.map' f faithful
  apply prescribe_jet b _ A skew
  obtain ⟨W, hW⟩ := bracket U V
  have cover : Submodule.span ℝ (Set.range ![f V ⨯₃ f U, f V, f U]) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨W, hW⟩
    · exact ⟨V, rfl⟩
    · exact ⟨U, rfl⟩
  rw [RicciFlow.Geometry.CountingFields.all_axes pair] at cover
  exact fun _ => cover Submodule.mem_top
-- END READER two_axes

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.BryantRotations

variable [ConnectedSpace M] {f : C^∞⟮I, M; ℝ⟯}

omit [BoundarylessManifold I M] in
-- BEGIN READER tip_maximum
theorem tip_maximum (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o) :
    (∀ x, metricScalarAt g x ≤ metricScalarAt g o) ∧
      (∀ x, metricScalarAt g x = metricScalarAt g o → x = o) := by
  obtain ⟨c, identity⟩ := gradientRicciSoliton_hamilton_constant sol
  have atTip := identity o
  rw [crit, map_zero, add_zero, zero_mul, sub_zero] at atTip
  have drop (x : M) (hx : x ≠ o) : metricScalarAt g x < metricScalarAt g o := by
    have pos := g.pos x (gradFun g f x) (mt (only x) hx)
    have h := identity x
    rw [zero_mul, sub_zero] at h
    linarith
  exact ⟨fun x => (eq_or_ne x o).elim (fun h => by rw [h]) (fun h => (drop x h).le),
    fun x he => Classical.byContradiction fun hn => (drop x hn).ne he⟩
-- END READER tip_maximum

variable {S U B G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {T : ℕ → S →L[ℝ] S} {C D : ℝ} {P : ℕ → S →L[ℝ] U} {J : ℕ → U →ₗ[ℝ] S}
  {Q : ℕ → B →ₗ[ℝ] G} {Y : Submodule ℝ (pointwiseBilin (M := M) I)}
  {R : Y →ₗ[ℝ] (ℕ → B)}
  {F : RicciFlow.Geometry.CountingFields.traces T →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

/-- One field with the prescribed derivative and one isometric flow whose
differential at the fixed point is the exponential at every time. -/
def Realized (g : SmoothRiemannianMetric I M) (o : M)
    (A : Module.End ℝ (TangentSpace I o)) : Prop :=
  ∃ V : stationary g o, jet g o V = A ∧
    ∃ Φ, Generates V.val Φ ∧ ∀ s, Diffeomorph.pullbackMetric g (Φ s) = g ∧
      ∃ h : Φ s o = o, FixedPointFlow.differential (Φ s) h =
        NormedSpace.exp (s • LinearMap.toContinuousLinearMap A)

omit [ConnectedSpace M] [BoundarylessManifold I M] in
-- BEGIN READER time_one
theorem time_one {A : Module.End ℝ (TangentSpace I o)} (realized : Realized g o A) :
    ∃ f : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g f = g ∧
      ∃ h : f o = o, FixedPointFlow.differential f h =
        NormedSpace.exp (LinearMap.toContinuousLinearMap A) := by
  obtain ⟨_, _, Φ, _, action⟩ := realized
  obtain ⟨iso, h, eq⟩ := action 1
  rw [one_smul] at eq
  exact ⟨Φ 1, iso, h, eq⟩
-- END READER time_one

variable [SigmaCompactSpace M]

omit [ConnectedSpace M] in
-- BEGIN READER realize
theorem realize {A : Module.End ℝ (TangentSpace I o)} (complete : RiemannianMetricComplete g)
    (found : ∃ K : stationary g o, jet g o K = A) : Realized g o A := by
  obtain ⟨K, rfl⟩ := found
  obtain ⟨Φ, ode, smooth, start, add, inv, iso, action⟩ :=
    FixedPointFlow.isometries_at_zero complete (K := K.val) K.property.1 K.property.2
  exact ⟨K, rfl, Φ, ⟨ode, smooth, start, add, inv⟩, fun t => ⟨iso t, action t⟩⟩
-- END READER realize

-- BEGIN READER rotations_of_scale
theorem rotations_of_scale (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (pos : 0 < metricScalarAt g o) (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {H₀ : pointwiseBilin (M := M) I} (ha : H₀ ∈ Y)
    (corr : ∀ x u w, H₀ x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g)
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) : Realized g o A := by
  obtain ⟨maximum, uniq⟩ := tip_maximum sol crit only
  obtain ⟨K, lin, hk⟩ := three_isometries v t inj into pos maximum uniq ha corr complete
  let k (i : Fin 3) : stationary g o := ⟨K i, (hk i).1, (hk i).2.1⟩
  exact realize complete (every_rotation b k lin A skew)
-- END READER rotations_of_scale

-- BEGIN READER rotations_of_bracket
theorem rotations_of_bracket (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (b : Basis (Fin 3) ℝ (TangentSpace I o))
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D Q Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (complete : RiemannianMetricComplete g)
    (bracket : ∀ U V : stationary g o, ∃ W : stationary g o,
      entries g b (jet g o W) = entries g b (jet g o V) ⨯₃ entries g b (jet g o U))
    (A : Module.End ℝ (TangentSpace I o))
    (skew : ∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) : Realized g o A := by
  obtain ⟨_, uniq⟩ := tip_maximum sol crit only
  obtain ⟨K, lin, hk⟩ := two_fields v t inj into
  have van (i) : K i o = 0 := by
    obtain ⟨Φ, gen, _⟩ := generates_isometries complete (V := K i) (hk i).2
    exact vanishes_at_tip uniq gen.ode gen.smooth gen.initial (hk i).2
  let k (i : Fin 2) : stationary g o := ⟨K i, (hk i).2, van i⟩
  have pair : LinearIndependent ℝ ![k 0, k 1] := by
    apply LinearIndependent.of_comp (stationary g o).subtype
    have eq : (stationary g o).subtype ∘ ![k 0, k 1] = K := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
    exact lin
  exact realize complete (two_axes b bracket pair A skew)
-- END READER rotations_of_bracket

end RicciFlow.Geometry.TipRotations
